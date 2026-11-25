(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* ADR instructions whose offset comes from a relocation.                    *)
(*                                                                           *)
(* Code compiled for the tiny code model computes the address of a symbol x  *)
(* with ADR and an R_AARCH64_ADR_PREL_LO21 relocation, which                 *)
(* define_assert_relocs_from_elf in decode.ml turns into the low 21 bits of  *)
(* word_sub x pc, for the ADR at address pc. ADR adds that offset, sign      *)
(* extended, to pc, so it gives x back if word_sub x pc is in [-2^20,2^20)   *)
(* as a signed number. adr_within_bounds x pc says so, as the counterpart of *)
(* adrp_within_bounds in arm.ml for ADRP. ADR_FOLD turns the value of a      *)
(* simulated ADR back into x, as ADRP_ADD_FOLD does for ADRP and ADD, and    *)
(* ADR_WITHIN_BOUNDS_NUM gives the bound from the addresses as numbers.      *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;

let adr_within_bounds = new_definition
 `adr_within_bounds (x:int64) (pc:int64) <=>
    // -2^20 <= x - pc < 2^20, modulo 2^64
    val(word_add (word_sub x pc) (word(2 EXP 20))) < 2 EXP 21`;;

let ADR_FOLD = prove
 (`!pc x:int64.
        adr_within_bounds x pc
        ==> word_add pc
             (word_sx
               (word_join (word_subword (word_sub x pc) (2,19):19 word)
                          (word_subword (word_sub x pc) (0,2):2 word)
                :21 word)) = x`,
  REWRITE_TAC[adr_within_bounds] THEN CONV_TAC NUM_REDUCE_CONV THEN
  BITBLAST_TAC);;

let ADR_WITHIN_BOUNDS_NUM = prove
 (`!x pc. pc <= x + 2 EXP 20 /\ x < pc + 2 EXP 20
          ==> adr_within_bounds (word x) (word pc)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[adr_within_bounds] THEN
  SUBGOAL_THEN
   `word_add (word_sub (word x) (word pc)) (word(2 EXP 20)):int64 =
    word((x + 2 EXP 20) - pc)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[WORD_SUB] THEN CONV_TAC WORD_RULE;
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `(x + 2 EXP 20) - pc` THEN
    REWRITE_TAC[MOD_LE] THEN ASM_ARITH_TAC]);;
