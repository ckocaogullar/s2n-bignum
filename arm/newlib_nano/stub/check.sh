#!/bin/bash
# Exit 0 if and only if the transcription sbrk_stub.S is faithful: the
# object file sbrk_stub.o that build.sh assembles from it has the same
# sections, code, data, relocations and global symbols as sbrk_stub.elf,
# which compile.sh compiled from sbrk_stub.c.

set -euo pipefail
cd "$(dirname "$0")"

bash build.sh

summary() {
  aarch64-linux-gnu-readelf -SW "$1" | sed -n 's/^ *\[ *[0-9]*\] //p' |
    awk '$1 ~ /^\.(text|data|bss)$/ {print $1, $2, $5, $7, $10}'
  aarch64-linux-gnu-objdump -s -j .text -j .data "$1" | grep -v 'file format'
  aarch64-linux-gnu-objdump -r "$1" | grep -v 'file format'
  aarch64-linux-gnu-objdump -t "$1" | grep -E ' g |\*UND\*'
}

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
summary sbrk_stub.elf > "$tmp/compiled"
summary sbrk_stub.o > "$tmp/transcribed"
diff "$tmp/compiled" "$tmp/transcribed"
