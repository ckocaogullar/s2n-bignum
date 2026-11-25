#!/usr/bin/env bash
#############################################################################
# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
#############################################################################

# Assemble the committed transcription alloc_example.S into alloc_example.o,
# the object file that ../proofs/alloc_example/client_image.ml reads, in the
# same way as ../Makefile assembles the transcriptions in ../mlkem_native.
# Run from the root of s2n-bignum. It reads only committed files and does not
# compile the C code (see compile.sh), and running it again gives the same
# object file.

set -euo pipefail
test -f arm/proofs/base.ml || { echo "build.sh: run from the root of s2n-bignum" >&2; exit 2; }
d=arm/alloc_example
aarch64-linux-gnu-gcc-12 -E -Iinclude -xassembler-with-cpp - < $d/alloc_example.S |
  tr ';' '\n' |
  aarch64-linux-gnu-as -march=armv8.2-a+sha3 -march=armv8-a+crypto -o $d/alloc_example.o.tmp -
mv $d/alloc_example.o.tmp $d/alloc_example.o
