(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Lemmas for linking the theorem of a caller with the theorems of the code  *)
(* it calls.                                                                 *)
(*                                                                           *)
(* A contract in the style of utils/mlkem_native_libc.ml or                  *)
(* utils/alloc_contract.ml fixes the code and constant data of the callee as *)
(* the contents ev of a region (ea,el) of memory: its precondition has       *)
(* read (memory :> bytes(ea,el)) s = ev, and so does the theorem of a caller *)
(* that assumes the contract. A theorem about the callee's code says instead *)
(* which images are loaded in that region, with aligned_bytes_loaded, and    *)
(* what its GOT slots hold, and a linked theorem should say that too rather  *)
(* than mention ev. ENSURES_REGION_CONTENTS splits an ensures goal on the    *)
(* contents of a region, giving for each value a state with those contents.  *)
(* Facts about the images in the region carry over from that state to every  *)
(* state with the same contents, by ALIGNED_BYTES_LOADED_CONTAINED and       *)
(* READ_BYTES64_CONTAINED. CONTAINED_WORD_NUM proves the containments for    *)
(* addresses given as numbers.                                               *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;

let CONTAINED_WORD_NUM = prove
 (`!a m b n.
        b <= a /\ a + m <= b + n ==> contained (word a:int64,m) (word b,n)`,
  REWRITE_TAC[CONTAINED] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `(a + i) - b:num` THEN CONJ_TAC THENL
   [ASM_ARITH_TAC;
    REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC]);;

let ALIGNED_BYTES_LOADED_CONTAINED = prove
 (`!(s:armstate) s' pc l a n.
        contained (pc,LENGTH l) (a,n) /\
        read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s /\
        aligned_bytes_loaded s pc l
        ==> aligned_bytes_loaded s' pc l`,
  REWRITE_TAC[aligned_bytes_loaded; bytes_loaded; READ_BYTELIST_EQ_BYTES] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 MP_TAC
    STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_EQ; CONTAINED] THEN
  MESON_TAC[]);;

let READ_BYTES64_CONTAINED = prove
 (`!(s:armstate) s' x a n.
        contained (x,8) (a,n) /\
        read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s
        ==> read (memory :> bytes64 x) s' = read (memory :> bytes64 x) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[bytes64; READ_COMPONENT_COMPOSE] THEN
  STRIP_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC
   `read (bytes(a,n)) (read memory (s':armstate)) =
    read (bytes(a,n)) (read memory s)` THEN
  UNDISCH_TAC `contained (x:int64,8) (a,n)` THEN
  REWRITE_TAC[READ_BYTES_EQ; CONTAINED] THEN MESON_TAC[]);;

let ENSURES_REGION_CONTENTS = prove
 (`!a n (P:armstate->bool) Q C.
        (!v. (?s. P s /\ read (memory :> bytes(a,n)) s = v)
             ==> ensures arm (\s. P s /\ read (memory :> bytes(a,n)) s = v)
                             Q C)
        ==> ensures arm P Q C`,
  REWRITE_TAC[ensures] THEN MESON_TAC[]);;
