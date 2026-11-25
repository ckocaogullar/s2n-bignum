#!/bin/bash
# Assemble the transcription sbrk_stub.S into sbrk_stub.o, the object file
# that arm/proofs/newlib_nano/sbrk_stub.ml reads.

set -euo pipefail
cd "$(dirname "$0")"

aarch64-linux-gnu-as -o sbrk_stub.o sbrk_stub.S
