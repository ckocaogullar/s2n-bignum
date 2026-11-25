#!/usr/bin/env bash
#############################################################################
# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
#############################################################################

# Check that the transcription of alloc_example.so is faithful. Run from the
# root of s2n-bignum. It exits with 0 only if all of these hold:
#
#  1. alloc_example.S and ../proofs/alloc_example/layout.ml are what
#     transcribe.sh writes from the committed binary;
#  2. the object file alloc_example.o, as build.sh assembles it, has a .text
#     section without relocations that is byte for byte the image of the
#     binary, from address 0 (../mlkem_native/check_transcription.py);
#  3. the only dynamic relocations of the binary are the GOT slots of malloc
#     and free for the PLT, and malloc and free are its only undefined
#     symbols.

set -euo pipefail
test -f arm/proofs/base.ml || { echo "check.sh: run from the root of s2n-bignum" >&2; exit 2; }
d=arm/alloc_example
so=$d/alloc_example.so
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

bash $d/transcribe.sh "$tmp" 2> "$tmp/transcribe.log" ||
  { cat "$tmp/transcribe.log" >&2; exit 1; }
diff -u $d/alloc_example.S "$tmp/alloc_example.S"
diff -u arm/proofs/alloc_example/layout.ml "$tmp/layout.ml"
echo "OK: alloc_example.S and layout.ml are generated from the binary"

bash $d/build.sh
python3 arm/mlkem_native/check_transcription.py $d/alloc_example.o - $so 0x0

relocs=$(aarch64-linux-gnu-readelf -rW $so | awk '/^[0-9a-f]+ / {print $3, $5}' | sort | xargs)
if [ "$relocs" != "R_AARCH64_JUMP_SLOT free R_AARCH64_JUMP_SLOT malloc" ]; then
  echo "DIFFERENT: the dynamic relocations are: $relocs"; exit 1
fi
undef=$(aarch64-linux-gnu-nm -D --undefined-only $so | awk '{print $2}' | sort | xargs)
if [ "$undef" != "free malloc" ]; then
  echo "DIFFERENT: the undefined symbols are: $undef"; exit 1
fi
echo "OK: the binary calls only malloc and free, through the PLT"
