#!/usr/bin/env python3
# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

"""Write the transcription libnano.S of libnano.so.

usage: gen_libnano_s.py [--objdump OBJDUMP] [--as AS] LIBNANO_SO > libnano.S

This is ../mlkem_native/gen_libmlkem_s.py adapted to libnano.so, which has
no read-only data: the transcription is the start of the first segment of
LIBNANO_SO, from address 0 to the end of .text. The ELF header and dynamic
linking information before .plt are written as .quad directives, and the
PLT and the code as instructions. Every instruction is first written as
objdump shows it, with the branch targets in the code as labels named after
their addresses, then the file is assembled and any instruction that does
not assemble to the same word is written as .inst with the disassembly as a
comment. ADRP, whose result depends on the page of the instruction, is
always written as .inst. The functions also start with labels. The script
fails unless the assembled text is the image.
"""

import os
import re
import struct
import subprocess
import sys
import tempfile
import textwrap

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from elf64 import Elf, fail, PT_LOAD

BRANCH = re.compile(r"^(b|bl|b\.\w+|cbz|cbnz|tbz|tbnz)$")
TARGET = re.compile(r"\b([0-9a-f]+) <[^>]*>")
INSN = re.compile(r"^\s+([0-9a-f]+):\s+([0-9a-f]{8})\s+(\S+)\s*(.*)$")
FUNCTIONS = ["sbrk_aligned", "malloc", "free"]

HEADER = """\
This is a transcription of libnano.so, which compile.sh links from the
pinned newlib-nano object nano.o (see ../proofs/newlib_nano/README.md), as
loaded at an address that is a multiple of 4096: the start of its first
segment, from address 0 to the end of the code. The ELF header and dynamic
linking information at the start are given as data, and the procedure
linkage table and the code as instructions. The ADRP instructions, which
compute addresses of pages relative to that of the instruction, are given
as words. The labels are named after the addresses in the binary. It was
written by gen_libnano_s.py, and check.sh checks it against nano.o."""


def disassemble(objdump, path):
    """[(address, word, mnemonic, operands)] of the executable sections."""
    out = subprocess.run([objdump, "-d", path], check=True,
                         capture_output=True, text=True).stdout
    ins = []
    for line in out.splitlines():
        m = INSN.match(line)
        if m:
            ins.append((int(m.group(1), 16), int(m.group(2), 16),
                        m.group(3), m.group(4).split("//")[0].strip()))
    return ins


def generate(so, ins, force):
    plt, text = so.section(".plt"), so.section(".text")
    plt_lo, text_lo = plt["addr"], text["addr"]
    text_hi = text_lo + text["size"]
    loads = [p for p in so.segments if p["type"] == PT_LOAD]
    if loads[0]["offset"] != 0 or loads[0]["vaddr"] != 0 or \
       loads[0]["filesz"] < text_hi:
        fail("the first segment does not map the image at address 0")
    if plt_lo + plt["size"] != text_lo or plt_lo % 8:
        fail("unexpected layout of .plt and .text")
    image = so.data[:text_hi]
    if [a for a, _, _, _ in ins] != list(range(plt_lo, text_hi, 4)):
        fail("the disassembly does not cover the code word by word")
    for a, w, _, _ in ins:
        if struct.unpack_from("<I", image, a)[0] != w:
            fail("the disassembly differs from the image at 0x%x" % a)
    names = {}
    for name in FUNCTIONS:
        s = so.symbol(".symtab", name)
        names[s["value"]] = (name, s["size"])
    labels = set(names)
    for a, _, o, args in ins:
        m = TARGET.search(args)
        if BRANCH.match(o) and m and plt_lo <= int(m.group(1), 16) < text_hi:
            labels.add(int(m.group(1), 16))
    lab = lambda t: "L%04x" % t

    out = ["// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.",
           "// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0", "",
           "// " + "-" * 76,
           "// The code of newlib-nano's malloc and free (gcc 12, -O2)", "//"]
    out += ["// " + l for l in textwrap.wrap(" ".join(HEADER.split("\n")), 73)]
    out += ["// " + "-" * 76, "",
            "        .text",
            "        .balign 4", "",
            "// ELF header and dynamic linking information (0x0 to 0x%x)"
            % plt_lo, ""]
    for a in range(0, plt_lo, 8):
        out.append("        .quad   0x%016x" % struct.unpack_from("<Q", image, a))
    out += ["", "// The procedure linkage table and the code (0x%x to 0x%x)"
            % (plt_lo, text_hi), "", "// .plt"]
    lines, texts = {}, {}
    for a, w, o, args in ins:
        if a in names:
            out += ["", "// %s (0x%x bytes)" % names[a]]
        if a in labels:
            out.append(lab(a) + ":")
        dis = ("%-8s%s" % (o, args)).rstrip()
        if o == "adrp":
            r, t = [x.strip() for x in args.split(",")]
            dis = "adrp    %s, 0x%x" % (r, int(t.split()[0], 16))
        inst = "        .inst   0x%08x  // %s" % (w, dis)
        asm = None
        if o not in ("adrp", "adr") and a not in force:
            m = TARGET.search(args)
            if m is None:
                asm = "        " + dis
            elif BRANCH.match(o) and int(m.group(1), 16) in labels:
                asm = "        " + ("%-8s%s" % (
                    o, TARGET.sub(lab(int(m.group(1), 16)), args))).rstrip()
        lines[a] = len(out)
        out.append(asm if asm is not None else inst)
        texts[a] = inst
    return out, lines, texts, image


def assemble(asm, lines, workdir):
    s, o = os.path.join(workdir, "x.S"), os.path.join(workdir, "x.o")
    with open(s, "w") as f:
        f.write("\n".join(lines) + "\n")
    r = subprocess.run([asm, "-o", o, s], capture_output=True, text=True)
    if r.returncode != 0:
        fail("assembly failed:\n" + r.stderr[:4000])
    obj = Elf(o)
    return obj.contents(obj.section(".text"))


def main(argv):
    objdump, asm = "aarch64-linux-gnu-objdump", "aarch64-linux-gnu-as"
    args = argv[1:]
    while len(args) > 1 and args[0] in ("--objdump", "--as"):
        if args[0] == "--objdump":
            objdump = args[1]
        else:
            asm = args[1]
        args = args[2:]
    if len(args) != 1:
        fail("usage: gen_libnano_s.py [--objdump OBJDUMP] [--as AS] "
             "LIBNANO_SO > libnano.S")
    so = Elf(args[0])
    ins = disassemble(objdump, args[0])
    force = set()
    with tempfile.TemporaryDirectory() as work:
        for it in range(5):
            out, lines, texts, image = generate(so, ins, force)
            text = assemble(asm, out, work)
            if len(text) != len(image):
                fail("assembled %d bytes, not %d" % (len(text), len(image)))
            diffs = [a for a in lines if text[a:a + 4] != image[a:a + 4]]
            sys.stderr.write("iteration %d: %d differing instructions\n"
                             % (it, len(diffs)))
            for a in diffs:
                sys.stderr.write("  0x%x: %s\n" % (a, texts[a].strip()))
            if not diffs:
                break
            force |= set(diffs)
    if text != image:
        fail("the assembled text is not the image")
    ninst = sum(1 for a in lines if out[lines[a]].lstrip().startswith(".inst"))
    sys.stderr.write("%d instructions as .inst\n" % ninst)
    sys.stdout.write("\n".join(out) + "\n")


if __name__ == "__main__":
    main(sys.argv)
