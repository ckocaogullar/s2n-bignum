#!/usr/bin/env bash
# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

# Link the pinned object nano.o into the shared object libnano.so, which is
# committed. Run from the repository root. nano.o is not compiled here: it
# is the pinned newlib-nano object, copied unchanged (see
# arm/proofs/newlib_nano/README.md). In the shared object, the calls of
# _sbrk_r and __errno_location go through the PLT and the GOT, and the two
# globals in .bss have addresses. The options spell out the defaults of GNU
# ld 2.42 for AArch64 Linux, with which libnano.so was linked.

set -euo pipefail
LD=${LD:-aarch64-linux-gnu-ld}
d=arm/newlib_nano

"$LD" -shared -z max-page-size=0x10000 -z noseparate-code -z relro \
  --hash-style=both --build-id=none -o $d/libnano.so $d/nano.o
