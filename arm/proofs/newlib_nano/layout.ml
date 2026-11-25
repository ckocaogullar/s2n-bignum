(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The layout of newlib_nano/libnano.so, the shared object that              *)
(* newlib_nano/compile.sh links from the pinned newlib-nano object nano.o    *)
(* (see README.md): names for the addresses in it, as offsets from the start *)
(* of the image, and the sizes of its functions, for common/layout.ml. The   *)
(* proofs use these names, not the addresses themselves.                     *)
(*                                                                           *)
(* The values come from the ELF file, and newlib_nano/check.sh checks each   *)
(* of them against it: the functions and globals from the symbol table, the  *)
(* size of the image from the section headers, and the PLT entries and GOT   *)
(* slots from the code of the PLT and the dynamic relocations.               *)
(*                                                                           *)
(* The image is the start of the first loadable segment, up to the end of    *)
(* the code. The global offset table (GOT) and .bss, which holds the two     *)
(* globals of the allocator, are in the second segment and are not part of  *)
(* the image:                                                                *)
(*                                                                           *)
(*   0                         nano_size      0x20000        0x20020         *)
(*   | ELF headers | .plt | .text |    ...    | .got.plt | .bss |            *)
(*   +---------- the image -------+           nano_got_g  nano_free_list     *)
(*                                                        nano_sbrk_start    *)
(*                                                                           *)
(* All the names start with nano_, so that they cannot capture identifiers   *)
(* such as malloc or free in the terms of other files. A function f has the  *)
(* names nano_fn_f for its address and nano_fn_f_size for its size, which    *)
(* also keeps them apart from the constants of the allocator model in        *)
(* nano_model.ml, such as nano_free. The external function g has nano_plt_g  *)
(* for its PLT entry and nano_got_g for its GOT slot, with the leading       *)
(* underscores of its name dropped.                                          *)
(* ========================================================================= *)

needs "common/layout.ml";;

(* ------------------------------------------------------------------------- *)
(* The size of the image.                                                    *)
(* ------------------------------------------------------------------------- *)

install_layout ["nano_size",0x6bc];;

(* ------------------------------------------------------------------------- *)
(* The functions, as (name, address, size). sbrk_aligned is static.          *)
(* ------------------------------------------------------------------------- *)

install_layout (layout_objects [
  "nano_fn_sbrk_aligned", 0x330, 0x07c;
  "nano_fn_malloc",       0x3b0, 0x200;
  "nano_fn_free",         0x5b0, 0x10c]);;

(* ------------------------------------------------------------------------- *)
(* The entries of the procedure linkage table.                               *)
(* ------------------------------------------------------------------------- *)

install_layout (layout_objects [
  "nano_plt_sbrk_r",         0x310, 0x010;
  "nano_plt_errno_location", 0x320, 0x010]);;

(* ------------------------------------------------------------------------- *)
(* The slots of the global offset table.                                     *)
(* ------------------------------------------------------------------------- *)

install_layout [
  "nano_got_sbrk_r",0x20000;
  "nano_got_errno_location",0x20008];;

(* ------------------------------------------------------------------------- *)
(* The globals __malloc_sbrk_start and __malloc_free_list, 8 bytes each.     *)
(* ------------------------------------------------------------------------- *)

install_layout [
  "nano_sbrk_start",0x20010;
  "nano_free_list",0x20018];;

(* ------------------------------------------------------------------------- *)
(* Labels inside the functions, as offsets from their starts. In free, loop  *)
(* is the head of the loop that walks the free list, and loop_test is where  *)
(* it tests the next pointer it has just loaded.                             *)
(* ------------------------------------------------------------------------- *)

install_layout (layout_labels [
  "nano_fn_free", ["loop", 0x30; "loop_test", 0x38]]);;
