#!/usr/bin/env python3
# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

"""Measure the stack use of the functions of newlib-nano's allocator.

usage: stack_use.py [--objdump OBJDUMP] LIBNANO_SO

For each of sbrk_aligned, malloc and free in LIBNANO_SO, this follows every
path through the disassembly from the entry, keeping the offset of SP from
its value at the entry. It fails if two paths reach an instruction with
different offsets, if an instruction uses SP in a form other than those
below, if a load or store through SP is below SP or at or above the entry
SP, or if the function returns with SP not restored. It prints, in bytes:

 - frame: the largest distance below the entry SP of SP, or of a store
   through SP, in the function itself;
 - with callees: the same, including the functions of the image it calls;
 - each call of a function outside the image, through its PLT entry, with
   the offset of SP there, including the calls in the callees.

The forms are LDP, STP, LDR and STR with SP as the base, with or without
writeback, ADD and SUB of an immediate to SP, and MOV from SP.
"""

import re
import subprocess
import sys

FUNCTIONS = ["sbrk_aligned", "malloc", "free"]

LINE = re.compile(r"^\s*([0-9a-f]+):\s+[0-9a-f]{8}\s+(\S+)\s*(.*?)\s*(//.*)?$")
FUNC = re.compile(r"^([0-9a-f]+) <([^>]+)>:$")
SIZES = {"x": 8, "w": 4, "q": 16, "d": 8, "s": 4}


def fail(msg):
    print("stack_use.py: " + msg, file=sys.stderr)
    sys.exit(1)


def disassemble(objdump, path):
    out = subprocess.run([objdump, "-d", path], check=True,
                         capture_output=True, text=True).stdout
    insns, funcs = {}, {}
    for line in out.splitlines():
        m = FUNC.match(line)
        if m:
            funcs[m.group(2)] = int(m.group(1), 16)
            continue
        m = LINE.match(line)
        if m:
            insns[int(m.group(1), 16)] = (m.group(2), m.group(3))
    return insns, funcs


def target(ops):
    m = re.match(r"(?:.*,\s*)?([0-9a-f]+) <([^>]+)>$", ops)
    if not m:
        fail("cannot read the target of " + ops)
    return int(m.group(1), 16)


def step(pc, mnem, ops, off):
    """The offset of SP after the instruction, and the offset it writes."""
    if "sp" not in re.split(r"[^a-z0-9]+", ops):
        return off, None
    m = re.match(r"([xwqds])\d+, (?:[xwqds]\d+, )?"
                 r"\[sp(?:, #(-?\d+))?\](!|, #(-?\d+))?$", ops)
    if m and mnem in ("stp", "ldp", "str", "ldr"):
        size = SIZES[m.group(1)] * (2 if mnem.endswith("p") else 1)
        imm = int(m.group(2) or 0)
        if m.group(3) == "!":
            addr = new = off + imm
        elif m.group(3):
            addr, new = off, off + int(m.group(4))
        else:
            addr, new = off + imm, off
        if addr < min(off, new) or addr + size > 0:
            fail("access outside the frame at 0x%x" % pc)
        return new, addr if mnem.startswith("st") else None
    m = re.match(r"sp, sp, #(\d+)$", ops)
    if m and mnem in ("add", "sub"):
        d = int(m.group(1))
        return (off + d if mnem == "add" else off - d), None
    if mnem == "mov" and re.match(r"x\d+, sp$", ops):
        return off, None
    fail("unexpected use of SP at 0x%x: %s %s" % (pc, mnem, ops))


def analyse(name, insns, funcs, plt, results):
    if name in results:
        return results[name]
    seen = {}
    work = [(funcs[name], 0)]
    frame = deep = 0
    calls = []
    while work:
        pc, off = work.pop()
        if pc in seen:
            if seen[pc] != off:
                fail("%s: SP offsets %d and %d at 0x%x"
                     % (name, seen[pc], off, pc))
            continue
        seen[pc] = off
        if pc not in insns:
            fail("%s: no instruction at 0x%x" % (name, pc))
        mnem, ops = insns[pc]
        new, write = step(pc, mnem, ops, off)
        frame = max(frame, -new, -write if write is not None else 0)
        nexts = [pc + 4]
        if mnem == "ret":
            if off != 0:
                fail("%s: returns at 0x%x with SP offset %d" % (name, pc, off))
            nexts = []
        elif mnem == "bl":
            addr = target(ops)
            if addr in plt:
                calls.append((plt[addr], -off, name, pc))
            else:
                callee = [f for f in FUNCTIONS if funcs.get(f) == addr]
                if not callee:
                    fail("%s: call of 0x%x" % (name, addr))
                _, cdeep, ccalls = analyse(callee[0], insns, funcs, plt,
                                           results)
                deep = max(deep, cdeep - off)
                calls += [(f, d - off, via, at) for f, d, via, at in ccalls]
        elif mnem == "b":
            nexts = [target(ops)]
        elif mnem.startswith("b.") or mnem in ("cbz", "cbnz", "tbz", "tbnz"):
            nexts = [pc + 4, target(ops)]
        elif mnem in ("br", "blr", "eret"):
            fail("%s: indirect branch at 0x%x" % (name, pc))
        work += [(n, new) for n in nexts]
    results[name] = (frame, max(frame, deep), calls)
    return results[name]


def main(argv):
    objdump = "aarch64-linux-gnu-objdump"
    if len(argv) == 4 and argv[1] == "--objdump":
        objdump, argv = argv[2], [argv[0], argv[3]]
    if len(argv) != 2:
        fail("usage: stack_use.py [--objdump OBJDUMP] LIBNANO_SO")
    insns, funcs = disassemble(objdump, argv[1])
    plt = {funcs[f]: f[:-len("@plt")] for f in funcs if f.endswith("@plt")}
    results = {}
    for name in FUNCTIONS:
        frame, total, calls = analyse(name, insns, funcs, plt, results)
        print("%s: frame %d, with callees %d" % (name, frame, total))
        for f, depth, via, at in sorted(set(calls), key=lambda c: c[3]):
            where = "" if via == name else " in " + via
            print("  calls %s at 0x%x%s, SP = entry SP - %d"
                  % (f, at, where, depth))


if __name__ == "__main__":
    main(sys.argv)
