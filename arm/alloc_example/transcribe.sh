#!/usr/bin/env bash
#############################################################################
# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
#############################################################################

# Write the transcription alloc_example.S and the layout file
# ../proofs/alloc_example/layout.ml from the committed alloc_example.so, or
# write both into the directory DIR if it is given (check.sh compares them
# with the committed files that way). Run from the root of s2n-bignum after
# compile.sh has changed the binary; both outputs are committed.
#
# Usage: arm/alloc_example/transcribe.sh [DIR]

set -euo pipefail
test -f arm/proofs/base.ml || { echo "transcribe.sh: run from the root of s2n-bignum" >&2; exit 2; }
d=arm/alloc_example
s=$d/alloc_example.S; l=arm/proofs/alloc_example/layout.ml
if [ $# -gt 0 ]; then s=$1/alloc_example.S; l=$1/layout.ml; fi

python3 $d/gen_image_s.py $d/alloc_example.so alloc_example \
  "The code of alloc_example.so, two clients of malloc and free" \
  "the shared object alloc_example.so, compiled by compile.sh (see README.md)" \
  include > $s.tmp
mv $s.tmp $s
python3 $d/gen_layout.py --readme alloc_example/README.md $d/alloc_example.so > $l.tmp
mv $l.tmp $l
