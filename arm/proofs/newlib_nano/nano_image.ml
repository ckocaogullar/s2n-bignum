(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The code of newlib-nano's malloc and free, as the image of                *)
(* newlib_nano/libnano.so (see README.md), the decoding theorems for         *)
(* simulating it, and the PLT entries of the two functions that it calls.    *)
(* All the theorems about the image assume that it is loaded at an address   *)
(* pc that is a multiple of 4096, as the dynamic loader does, so that the    *)
(* ADRP instructions give the page of the GOT and of .bss at pc + 0x20000.   *)
(* A function f is then at pc + nano_fn_f, with the names in layout.ml.     *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "arm/proofs/newlib_nano/layout.ml";;
needs "arm/proofs/utils/mlkem_native_image.ml";;

let newlib_nano_mc = define_from_elf
  "newlib_nano_mc" "arm/newlib_nano/libnano.o";;

let LENGTH_NEWLIB_NANO_MC =
  CONV_RULE(RAND_CONV LENGTH_CONV)
   (AP_TERM `LENGTH:byte list->num` newlib_nano_mc);;

(* The image has the size given in the layout file.                          *)

let () =
  if dest_small_numeral(rhs(concl LENGTH_NEWLIB_NANO_MC)) <> layout "nano_size"
  then failwith "The size of the image is not nano_size";;

(* ------------------------------------------------------------------------- *)
(* The decoding theorems for the two PLT entries and the three functions,    *)
(* for ARM_STEPS_TAC and the other tactics that take an execution theorem.   *)
(* The rest of the image (the ELF header, the dynamic linking information,   *)
(* the PLT header and the padding after sbrk_aligned) is not decoded, so a   *)
(* simulation that reaches it fails.                                         *)
(* ------------------------------------------------------------------------- *)

let NEWLIB_NANO_EXEC = ARM_MK_EXEC_RANGES_RULE newlib_nano_mc
  (map layout_range
    ["nano_plt_sbrk_r"; "nano_plt_errno_location";
     "nano_fn_sbrk_aligned"; "nano_fn_malloc"; "nano_fn_free"]);;

(* ------------------------------------------------------------------------- *)
(* Each PLT entry jumps to the address in its GOT slot, changing only X16    *)
(* and X17, which the ABI allows. A call through the PLT can also be         *)
(* simulated step by step with LIBC_PLT_TAC (utils/mlkem_native_libc.ml).    *)
(* ------------------------------------------------------------------------- *)

let NEWLIB_NANO_PLT_TAC got =
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SPECL [`pc:num`; got] WORD_ADD] THEN
  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC NEWLIB_NANO_EXEC [1] THEN MLKEM_NATIVE_ADRP_TAC THEN
  ARM_STEPS_TAC NEWLIB_NANO_EXEC (2--4) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

let NEWLIB_NANO_PLT_SBRK_R = prove
 (`!pc f.
      aligned 4096 (word pc:int64)
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) newlib_nano_mc /\
                read PC s = word(pc + nano_plt_sbrk_r) /\
                read (memory :> bytes64(word(pc + nano_got_sbrk_r))) s = f)
           (\s. read PC s = f /\
                read X16 s = word(pc + nano_got_sbrk_r) /\
                read X17 s = f)
           (MAYCHANGE [PC; X16; X17] ,, MAYCHANGE [events])`,
  NEWLIB_NANO_PLT_TAC `nano_got_sbrk_r:num`);;

let NEWLIB_NANO_PLT_ERRNO_LOCATION = prove
 (`!pc f.
      aligned 4096 (word pc:int64)
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) newlib_nano_mc /\
                read PC s = word(pc + nano_plt_errno_location) /\
                read (memory :> bytes64(word(pc + nano_got_errno_location)))
                     s = f)
           (\s. read PC s = f /\
                read X16 s = word(pc + nano_got_errno_location) /\
                read X17 s = f)
           (MAYCHANGE [PC; X16; X17] ,, MAYCHANGE [events])`,
  NEWLIB_NANO_PLT_TAC `nano_got_errno_location:num`);;
