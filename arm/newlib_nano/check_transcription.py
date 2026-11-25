#!/usr/bin/env python3
# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

"""Check the transcription of newlib-nano's allocator against the pinned object.

usage: check_transcription.py NANO_O LIBNANO_SO IMAGE_O LAYOUT_ML

NANO_O is the pinned relocatable object, LIBNANO_SO the shared object that
compile.sh links from it, IMAGE_O the object assembled from libnano.S, whose
.text HOL Light reads as newlib_nano_mc, and LAYOUT_ML the layout file of the
proofs. The script checks that:

 - IMAGE_O has no relocations, and its .text is the start of LIBNANO_SO, from
   address 0 to the end of the .text of LIBNANO_SO, as the first loadable
   segment maps it;
 - the .text of LIBNANO_SO is the .text of NANO_O with each relocation of
   NANO_O applied. The relocated words are computed here from the relocation
   entries of NANO_O, for the address that LIBNANO_SO gives to the .bss of
   NANO_O and the addresses of its PLT entries for the undefined functions.
   Every other byte is the same as in NANO_O;
 - the PLT header and each PLT entry have the standard form, and each entry
   jumps through the GOT slot that the dynamic relocations of LIBNANO_SO bind
   to its function;
 - the symbols of NANO_O have the expected addresses in LIBNANO_SO;
 - LAYOUT_ML gives each name the value found here and has no other names,
   except labels inside the functions, which are only checked to be on an
   instruction of their function.

It prints what it has checked and exits with status 1 on the first mismatch.
"""

import os
import re
import struct
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from elf64 import (Elf, fail, word, SHT_RELA, SHT_REL, SHN_UNDEF,
                   STT_SECTION, PT_LOAD, ET_REL, ET_DYN)

R_AARCH64_ADR_PREL_PG_HI21 = 275
R_AARCH64_ADD_ABS_LO12_NC = 277
R_AARCH64_CALL26 = 283
R_AARCH64_LDST64_ABS_LO12_NC = 286
R_AARCH64_JUMP_SLOT = 1026

NOP = 0xd503201f
BR_X17 = 0xd61f0220
STP_X16_X30_PRE = 0xa9bf7bf0  # stp x16, x30, [sp, #-16]!

# The functions of NANO_O and the undefined functions it calls.
FUNCTIONS = ["sbrk_aligned", "malloc", "free"]
EXTERNALS = ["_sbrk_r", "__errno_location"]
# The globals of NANO_O and their names in the layout.
GLOBALS = [("__malloc_sbrk_start", "sbrk_start"),
           ("__malloc_free_list", "free_list")]


def sext(x, bits):
    return x - (1 << bits) if x & (1 << (bits - 1)) else x


def page(x):
    return x & ~0xfff


# Decoders for the instructions of the PLT, returning None on no match.

def dec_adrp(w, pc, rd):
    if w & 0x9f00001f != 0x90000000 | rd:
        return None
    imm = ((w >> 5) & 0x7ffff) << 2 | (w >> 29) & 3
    return page(pc) + (sext(imm, 21) << 12)


def dec_ldr64(w, rt, rn):
    if w & 0xffc003ff != 0xf9400000 | rn << 5 | rt:
        return None
    return ((w >> 10) & 0xfff) << 3


def dec_add64(w, rd, rn):
    if w & 0xffc003ff != 0x91000000 | rd | rn << 5:
        return None
    return (w >> 10) & 0xfff


def plt_target(data, base, pc):
    """The GOT slot through which the 16 bytes at pc jump, or None."""
    w = [word(data, base + 4 * i) for i in range(4)]
    pg = dec_adrp(w[0], pc, 16)
    lo = dec_ldr64(w[1], 17, 16)
    lo2 = dec_add64(w[2], 16, 16)
    if pg is None or lo is None or lo2 is None or w[3] != BR_X17:
        return None
    slot = pg + lo
    if lo2 != slot & 0xfff:
        return None
    return slot


def apply_relocation(w, typ, x, pc):
    """The word w with the relocation typ applied for the value x at pc."""
    if typ == R_AARCH64_ADR_PREL_PG_HI21:
        if w & 0x9f000000 != 0x90000000 or w & 0x60ffffe0:
            fail("ADR_PREL_PG_HI21 at 0x%x is not ADRP with zero offset" % pc)
        imm = (page(x) - page(pc)) >> 12
        if not -(1 << 20) <= imm < 1 << 20:
            fail("ADR_PREL_PG_HI21 at 0x%x is out of range" % pc)
        imm &= 0x1fffff
        return w | (imm & 3) << 29 | (imm >> 2) << 5
    if typ == R_AARCH64_ADD_ABS_LO12_NC:
        if w & 0xffc00000 != 0x91000000 or w & 0x003ffc00:
            fail("ADD_ABS_LO12_NC at 0x%x is not ADD with zero immediate" % pc)
        return w | (x & 0xfff) << 10
    if typ == R_AARCH64_LDST64_ABS_LO12_NC:
        if w & 0xffc00000 not in (0xf9000000, 0xf9400000) or w & 0x003ffc00:
            fail("LDST64_ABS_LO12_NC at 0x%x is not a 64-bit LDR or STR "
                 "with zero offset" % pc)
        if x & 7:
            fail("LDST64_ABS_LO12_NC at 0x%x: address not 8-aligned" % pc)
        return w | ((x & 0xfff) >> 3) << 10
    if typ == R_AARCH64_CALL26:
        if w != 0x94000000:
            fail("CALL26 at 0x%x is not BL with zero offset" % pc)
        off = x - pc
        if off & 3 or not -(1 << 27) <= off < 1 << 27:
            fail("CALL26 at 0x%x: target out of range" % pc)
        return w | (off >> 2) & 0x3ffffff
    fail("unexpected relocation type %d at 0x%x" % (typ, pc))


def check_plt(so):
    """The PLT entry of each undefined function, and its GOT slot."""
    plt = so.section(".plt")
    gotplt = so.section(".got.plt")
    data = so.contents(plt)
    if plt["size"] < 32 or (plt["size"] - 32) % 16:
        fail("unexpected size of .plt")
    # The header pushes X16 and X30 and jumps through the third GOT entry.
    w = [word(data, 4 * i) for i in range(8)]
    if w[0] != STP_X16_X30_PRE or w[5:] != [NOP, NOP, NOP]:
        fail("unexpected PLT header")
    if plt_target(data, 4, plt["addr"] + 4) != gotplt["addr"] + 16:
        fail("the PLT header does not jump through .got.plt + 16")
    dynsym = so.symbols(so.section(".dynsym"))
    bound = {}
    for off, typ, sym, addend in so.relocations(so.section(".rela.plt")):
        if typ != R_AARCH64_JUMP_SLOT or addend != 0:
            fail("unexpected relocation in .rela.plt")
        if off in bound:
            fail("two relocations for the GOT slot 0x%x" % off)
        bound[off] = dynsym[sym]["name"]
    entries = {}
    for k in range((plt["size"] - 32) // 16):
        pc = plt["addr"] + 32 + 16 * k
        slot = plt_target(data, 32 + 16 * k, pc)
        if slot is None:
            fail("unexpected PLT entry at 0x%x" % pc)
        if slot not in bound:
            fail("the PLT entry at 0x%x jumps through an unbound slot" % pc)
        name = bound.pop(slot)
        if name in entries:
            fail("two PLT entries for " + name)
        entries[name] = (pc, slot)
    if bound or sorted(entries) != sorted(EXTERNALS):
        fail("the PLT entries are not those of " + ", ".join(EXTERNALS))
    for name in EXTERNALS:
        pc, slot = entries[name]
        print("  PLT entry of %s at 0x%x, GOT slot 0x%x" % (name, pc, slot))
    return entries


def check_text(nano, so, plt_entries):
    """Check the .text of so against nano; return the layout values."""
    text = nano.section(".text")
    code = bytearray(nano.contents(text))
    sotext = so.section(".text")
    if sotext["size"] != text["size"]:
        fail("the .text of the shared object is not that of the object")
    base = sotext["addr"]
    # The .bss of nano is where the shared object puts its globals.
    bss = nano.section(".bss")
    bss_base = None
    for name, _ in GLOBALS:
        x = nano.symbol(".symtab", name)
        y = so.symbol(".symtab", name)
        if x["shndx"] != bss["index"] or x["size"] != 8 or y["size"] != 8:
            fail("unexpected symbol " + name)
        if bss_base is None:
            bss_base = y["value"] - x["value"]
        elif y["value"] - x["value"] != bss_base:
            fail("the .bss of the object is not contiguous")
    if so.section(".bss")["addr"] != bss_base or \
       so.section(".bss")["size"] != bss["size"]:
        fail("the .bss of the shared object is not that of the object")
    symbols = nano.symbols(nano.section(".symtab"))
    rela = nano.section(".rela.text")
    if rela["info"] != text["index"]:
        fail("unexpected relocation section")
    if any(s["type"] == SHT_RELA and s["info"] == text["index"] and
           s["index"] != rela["index"] for s in nano.sections):
        fail("more than one relocation section for .text")
    done = set()
    for off, typ, sym, addend in nano.relocations(rela):
        s = symbols[sym]
        if s["type"] == STT_SECTION and s["shndx"] == bss["index"]:
            x = bss_base + addend
        elif s["shndx"] == SHN_UNDEF and s["name"] in plt_entries:
            x = plt_entries[s["name"]][0] + addend
        else:
            fail("unexpected relocation against %s" % s["name"])
        if off % 4 or off in done or off + 4 > len(code):
            fail("unexpected relocation offset 0x%x" % off)
        done.add(off)
        struct.pack_into("<I", code, off,
                         apply_relocation(word(code, off), typ, x, base + off))
    if bytes(code) != so.contents(sotext):
        diffs = [i for i in range(len(code))
                 if code[i] != so.contents(sotext)[i]]
        fail("the .text of the shared object differs from the relocated "
             ".text of the object at offset 0x%x" % diffs[0])
    print("  .text at 0x%x: %d bytes, %d relocations applied"
          % (base, len(code), len(done)))
    values = {}
    for name in FUNCTIONS:
        x = nano.symbol(".symtab", name)
        y = so.symbol(".symtab", name)
        if x["shndx"] != text["index"] or y["value"] != base + x["value"] or \
           y["size"] != x["size"]:
            fail("unexpected address or size of " + name)
        values["nano_fn_" + name] = y["value"]
        values["nano_fn_" + name + "_size"] = y["size"]
        print("  %s at 0x%x, %d bytes" % (name, y["value"], y["size"]))
    for name, short in GLOBALS:
        values["nano_" + short] = so.symbol(".symtab", name)["value"]
        print("  %s at 0x%x" % (name, values["nano_" + short]))
    for name in EXTERNALS:
        values["nano_plt_" + name.lstrip("_")] = plt_entries[name][0]
        values["nano_plt_" + name.lstrip("_") + "_size"] = 16
        values["nano_got_" + name.lstrip("_")] = plt_entries[name][1]
    return values


def check_image(so, image):
    """Check that image is the start of so; return its size."""
    if image.type != ET_REL:
        fail(image.path + ": not a relocatable object")
    text = image.section(".text")
    if any(s["type"] in (SHT_RELA, SHT_REL) for s in image.sections):
        fail(image.path + ": has relocations")
    code = image.contents(text)
    sotext = so.section(".text")
    size = sotext["addr"] + sotext["size"]
    loads = [p for p in so.segments if p["type"] == PT_LOAD]
    if not loads or loads[0]["offset"] != 0 or loads[0]["vaddr"] != 0 or \
       loads[0]["filesz"] < size:
        fail("the first segment does not map the image at address 0")
    if len(code) != size:
        fail("the image has %d bytes, not %d" % (len(code), size))
    if code != so.data[:size]:
        diffs = [i for i in range(size) if code[i] != so.data[i]]
        fail("the image differs from the shared object at 0x%x" % diffs[0])
    print("  image: %d bytes from address 0, as in the shared object" % size)
    return size


def check_layout(path, values):
    """Check the names that path installs against values. The names of
    labels inside functions, from layout_labels, are only checked to be on an
    instruction of their function."""
    with open(path) as f:
        text = re.sub(r"\(\*.*?\*\)", "", f.read(), flags=re.S)
    found = {}
    nlabels = 0
    for phrase in text.split(";;"):
        if "install_layout" not in phrase:
            continue
        if "layout_labels" in phrase:
            for f, body in re.findall(r'"(\w+)"\s*,\s*\[([^]]*)\]', phrase):
                for label, ofs in re.findall(r'"(\w+)"\s*,\s*(0x[0-9a-f]+)',
                                             body):
                    ofs = int(ofs, 16)
                    if f + "_size" not in values or ofs % 4 or \
                       ofs >= values[f + "_size"]:
                        fail("%s: label %s_%s is not in a function"
                             % (path, f, label))
                    nlabels += 1
            continue
        for name, addr, size in re.findall(
                r'"(\w+)"\s*,\s*(0x[0-9a-f]+)(?:\s*,\s*(0x[0-9a-f]+))?',
                phrase):
            entries = [(name, addr)] + ([(name + "_size", size)] if size else [])
            for n, v in entries:
                if n in found:
                    fail(path + ": two values for " + n)
                found[n] = int(v, 16)
    for name in sorted(set(found) | set(values)):
        if found.get(name) != values.get(name):
            fail("%s: %s is %s, expected %s"
                 % (path, name, hex(found[name]) if name in found else "absent",
                    hex(values[name]) if name in values else "absent"))
    print("  layout: the %d names found here, and %d labels"
          % (len(found), nlabels))


def main(argv):
    if len(argv) != 5:
        fail("usage: check_transcription.py NANO_O LIBNANO_SO IMAGE_O "
             "LAYOUT_ML")
    nano, so, image = Elf(argv[1]), Elf(argv[2]), Elf(argv[3])
    if nano.type != ET_REL or so.type != ET_DYN:
        fail("expected a relocatable object and a shared object")
    print("Checking %s against %s and %s:" % (argv[3], argv[1], argv[2]))
    entries = check_plt(so)
    values = check_text(nano, so, entries)
    values["nano_size"] = check_image(so, image)
    check_layout(argv[4], values)
    print("The transcription matches the pinned object.")


if __name__ == "__main__":
    main(sys.argv)
