#!/usr/bin/env bash
#############################################################################
# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
#############################################################################

# Compile the two clients into one AArch64 shared object, alloc_example.so,
# which is committed (see README.md). Nothing else runs this: build.sh and
# check.sh only read the committed binary. After recompiling, run
# transcribe.sh to regenerate alloc_example.S and
# ../proofs/alloc_example/layout.ml, and commit all three.
#
#  -fno-builtin         Without it gcc removes the first malloc and the free
#                       of alloc_free_alloc, as a pair that does nothing, and
#                       turns the copy loop of copy_sum into a call of
#                       memcpy.
#  -fno-tree-vectorize  Keeps the loops scalar.
#  -fPIC -shared        A shared object, which calls malloc and free through
#                       its PLT and GOT.
#  -nostdlib            No start files or libraries, so malloc and free are
#                       left for the dynamic linker.
#
# The compiler runs in this directory, with relative paths, so that the
# binary does not depend on where the checkout is.

set -euo pipefail
cd "$(dirname "$0")"
aarch64-linux-gnu-gcc-12 -O2 -fno-builtin -fno-tree-vectorize -fPIC -shared \
  -nostdlib copy_sum.c alloc_free_alloc.c -o alloc_example.so
