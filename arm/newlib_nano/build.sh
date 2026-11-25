#!/usr/bin/env bash
# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

# Assemble the transcription libnano.S into libnano.o, whose .text
# arm/proofs/newlib_nano/nano_image.ml reads as newlib_nano_mc. Run from the
# repository root. This only assembles the committed libnano.S; nothing is
# compiled or linked (compile.sh links libnano.so, and check.sh checks the
# transcription against it and against nano.o).

set -euo pipefail
case $(uname -m) in
  aarch64|arm64) AS=${AS:-as} ;;
  *) AS=${AS:-aarch64-linux-gnu-as} ;;
esac
d=arm/newlib_nano

"$AS" -o $d/libnano.o.tmp $d/libnano.S
mv $d/libnano.o.tmp $d/libnano.o
