#!/bin/bash
# Compile sbrk_stub.c with gcc 12 into the object file sbrk_stub.elf, which
# is committed and of which sbrk_stub.S is the transcription.
#
# The code model is tiny, so the code computes the addresses of the
# variables and of __heap_limit with ADR. The ELF loader of the proofs
# handles its relocation, R_AARCH64_ADR_PREL_LO21; with the default small
# model the loads and stores would need R_AARCH64_LDST64_ABS_LO12_NC, which
# it does not handle. Without section anchors the relocations name the
# variables, not the start of .data or .bss.

set -euo pipefail
cd "$(dirname "$0")"

aarch64-linux-gnu-gcc-12 -O2 -ffreestanding -fno-pic -mcmodel=tiny \
  -fno-section-anchors -fno-asynchronous-unwind-tables -fno-unwind-tables \
  -c sbrk_stub.c -o sbrk_stub.elf
