#!/usr/bin/env bash
# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

# Check that the transcription matches the pinned object nano.o. Run from
# the repository root, after build.sh. It exits with 0 only if
#
#  - nano.o is the pinned object, by its SHA-256;
#  - libnano.o, which HOL Light reads, is the assembly of libnano.S;
#  - the .text of libnano.o is the start of libnano.so, up to the end of its
#    code (../mlkem_native/check_transcription.py);
#  - the code of libnano.so is that of nano.o with its relocations applied
#    for the layout of libnano.so, the PLT entries jump through the GOT slots
#    of _sbrk_r and __errno_location, and the layout file of the proofs has
#    the addresses of libnano.so (check_transcription.py).

set -euo pipefail
case $(uname -m) in
  aarch64|arm64) AS=${AS:-as} ;;
  *) AS=${AS:-aarch64-linux-gnu-as} ;;
esac
d=arm/newlib_nano
pinned=7748ef0f302dbe0a86d9ee9ea92acb6dee22141ca9a968d4fe1978bdf07bc3c0

if [ "$(sha256sum < $d/nano.o | cut -d' ' -f1)" != $pinned ]; then
  echo "check.sh: $d/nano.o is not the pinned object" >&2
  exit 1
fi

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"$AS" -o "$tmp/libnano.o" $d/libnano.S
if ! cmp -s "$tmp/libnano.o" $d/libnano.o; then
  echo "check.sh: $d/libnano.o is not the assembly of libnano.S;" \
       "run $d/build.sh" >&2
  exit 1
fi

python3 -I arm/mlkem_native/check_transcription.py \
  $d/libnano.o - $d/libnano.so 0x0
python3 -I $d/check_transcription.py \
  $d/nano.o $d/libnano.so $d/libnano.o arm/proofs/newlib_nano/layout.ml
