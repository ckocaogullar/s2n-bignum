(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The code of alloc_example.so, the shared object with the two clients of   *)
(* malloc and free, copy_sum and alloc_free_alloc, compiled by gcc 12 with   *)
(* -O2 (see alloc_example/README.md), as one image, with the decoding        *)
(* theorems for simulating each client. The theorems about the image will    *)
(* assume that it is loaded at an address pc that is a multiple of 4096, as  *)
(* the dynamic loader does, and that it does not wrap around the end of the  *)
(* address space, i.e. pc + alloc_example_size <= 2 EXP 64. A client f is    *)
(* then at pc + f, the PLT entry of g (malloc or free) at pc + plt_g, and    *)
(* the GOT slot from which that entry loads the address of g at pc + got_g,  *)
(* outside the image, with the names for the addresses and sizes in the      *)
(* binary that are listed in layout.ml.                                      *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "arm/proofs/alloc_example/layout.ml";;
needs "arm/proofs/utils/mlkem_native_image.ml";;

let alloc_example_mc = define_from_elf
  "alloc_example_mc" "arm/alloc_example/alloc_example.o";;

let LENGTH_ALLOC_EXAMPLE_MC =
  CONV_RULE(RAND_CONV LENGTH_CONV)
   (AP_TERM `LENGTH:byte list->num` alloc_example_mc);;

(* The image has the size given in the layout file.                          *)

let () =
  if dest_small_numeral(rhs(concl LENGTH_ALLOC_EXAMPLE_MC)) <>
     layout "alloc_example_size"
  then failwith "The size of the image is not alloc_example_size";;

(* ------------------------------------------------------------------------- *)
(* The decoding theorems for the code of each client and the PLT entries of  *)
(* malloc and free, in the form that ARM_MK_EXEC_RULE gives for a whole      *)
(* program, made by ARM_MK_EXEC_RANGES_RULE (utils/mlkem_native_image.ml)    *)
(* for those ranges of the image only. A call of g branches to plt_g, whose  *)
(* four instructions jump to the address in the GOT slot got_g.              *)
(* ------------------------------------------------------------------------- *)

let ALLOC_EXAMPLE_COPY_SUM_EXEC =
  ARM_MK_EXEC_RANGES_RULE alloc_example_mc
   [layout_range "copy_sum"; layout_range "plt_malloc";
    layout_range "plt_free"];;

let ALLOC_EXAMPLE_ALLOC_FREE_ALLOC_EXEC =
  ARM_MK_EXEC_RANGES_RULE alloc_example_mc
   [layout_range "alloc_free_alloc"; layout_range "plt_malloc";
    layout_range "plt_free"];;
