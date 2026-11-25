# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

"""Read the parts of little-endian ELF64 AArch64 files that the scripts here
use: section and program headers, symbols and RELA relocations."""

import os
import struct
import sys

SHT_RELA, SHT_NOBITS, SHT_REL = 4, 8, 9
SHN_UNDEF = 0
STT_SECTION = 3
PT_LOAD = 1
ET_REL, ET_DYN = 1, 3


def fail(msg):
    print(os.path.basename(sys.argv[0]) + ": " + msg, file=sys.stderr)
    sys.exit(1)


def cstr(data, off):
    end = data.index(b"\0", off)
    return data[off:end].decode("ascii")


def word(data, off):
    return struct.unpack_from("<I", data, off)[0]


class Elf:
    def __init__(self, path):
        self.path = path
        with open(path, "rb") as f:
            self.data = d = f.read()
        if d[:4] != b"\x7fELF" or d[4] != 2 or d[5] != 1:
            fail(path + ": not a little-endian ELF64 file")
        self.type, machine = struct.unpack_from("<HH", d, 0x10)
        if machine != 183:
            fail(path + ": not an AArch64 file")
        phoff, shoff = struct.unpack_from("<QQ", d, 0x20)
        phentsize, phnum, shentsize, shnum, shstrndx = \
            struct.unpack_from("<HHHHH", d, 0x36)
        self.sections = []
        for i in range(shnum):
            (name, typ, flags, addr, off, size, link, info, _, _) = \
                struct.unpack_from("<IIQQQQIIQQ", d, shoff + i * shentsize)
            self.sections.append(dict(index=i, name_off=name, type=typ,
                                      flags=flags, addr=addr, offset=off,
                                      size=size, link=link, info=info))
        names = self.sections[shstrndx]["offset"]
        for s in self.sections:
            s["name"] = cstr(d, names + s["name_off"])
        self.segments = []
        for i in range(phnum):
            (typ, _, off, vaddr, _, filesz, memsz, _) = \
                struct.unpack_from("<IIQQQQQQ", d, phoff + i * phentsize)
            self.segments.append(dict(type=typ, offset=off, vaddr=vaddr,
                                      filesz=filesz, memsz=memsz))

    def section(self, name):
        found = [s for s in self.sections if s["name"] == name]
        if len(found) != 1:
            fail("%s: expected one section %s, found %d"
                 % (self.path, name, len(found)))
        return found[0]

    def contents(self, s):
        if s["type"] == SHT_NOBITS:
            return bytes(s["size"])
        return self.data[s["offset"]:s["offset"] + s["size"]]

    def symbols(self, s):
        strings = self.sections[s["link"]]["offset"]
        result = []
        for i in range(s["size"] // 24):
            name, info, _, shndx, value, size = \
                struct.unpack_from("<IBBHQQ", self.data, s["offset"] + 24 * i)
            result.append(dict(name=cstr(self.data, strings + name),
                               type=info & 0xf, shndx=shndx, value=value,
                               size=size))
        return result

    def relocations(self, s):
        result = []
        for i in range(s["size"] // 24):
            off, info, addend = \
                struct.unpack_from("<QQq", self.data, s["offset"] + 24 * i)
            result.append((off, info & 0xffffffff, info >> 32, addend))
        return result

    def symbol(self, symtab, name):
        found = [x for x in self.symbols(self.section(symtab))
                 if x["name"] == name]
        if len(found) != 1:
            fail("%s: expected one symbol %s in %s, found %d"
                 % (self.path, name, symtab, len(found)))
        return found[0]
