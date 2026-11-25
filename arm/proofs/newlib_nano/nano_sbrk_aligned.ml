(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* sbrk_aligned, the static function of newlib-nano's nano-mallocr.c that    *)
(* gets more memory for malloc from _sbrk_r:                                 *)
(*                                                                           *)
(*   static void* sbrk_aligned(RARG malloc_size_t s)                         *)
(*   {                                                                       *)
(*       char *p, *align_p;                                                  *)
(*                                                                           *)
(*       if (sbrk_start == NULL) sbrk_start = _SBRK_R(RCALL 0);              *)
(*                                                                           *)
(*       p = _SBRK_R(RCALL s);                                               *)
(*                                                                           *)
(*       if (p == (void * )-1)                                               *)
(*           return p;                                                       *)
(*                                                                           *)
(*       align_p = (char * )ALIGN_PTR((uintptr_t)p, CHUNK_ALIGN);            *)
(*       if (align_p != p)                                                   *)
(*       {                                                                   *)
(*           p = _SBRK_R(RCALL align_p - p);                                 *)
(*           if (p == (void * )-1)                                           *)
(*               return p;                                                   *)
(*       }                                                                   *)
(*       return align_p;                                                     *)
(*   }                                                                       *)
(*                                                                           *)
(* It is proved in the image of nano_image.ml, at pc + nano_fn_sbrk_aligned, *)
(* with its calls of _sbrk_r going through the PLT to the address sf in the  *)
(* GOT, which is assumed to meet sbrk_contract, for a break described by     *)
(* sbrk_model, both from utils/alloc_contract.ml. The result is a lemma for  *)
(* the proof of malloc, which calls sbrk_aligned twice, and is stated in     *)
(* terms of the abstract break b of sbrk_contract, independently of any      *)
(* model of the heap.                                                        *)
(*                                                                           *)
(* With p = 8 * (val b + 7) DIV 8, b rounded up to a multiple of 8 as        *)
(* ALIGN_PTR does, a call for n bytes (val n < 2^63, as sbrk_contract needs) *)
(* returns p and moves the break to p + n if p + n is at most the limit. If  *)
(* b is not a multiple of 8, that takes a second call of _sbrk_r for the     *)
(* p - b bytes of padding. Otherwise it returns -1, and the break is b if    *)
(* the first call failed, but b + n if only the second one did. In that case *)
(* the n bytes from b are lost to the heap. That needs an unaligned b and    *)
(* b + n <= limit < p + n, so it cannot happen if n and the limit are        *)
(* multiples of 8, and malloc only asks for multiples of 8. Before all this, *)
(* if sbrk_start is 0, it calls _sbrk_r(0) and records the break there.      *)
(*                                                                           *)
(* sbrk_aligned is static, so gcc's interprocedural register allocation may  *)
(* let malloc keep values in registers that the ABI does not preserve, if    *)
(* sbrk_aligned does not change them. The frame of the theorem is therefore  *)
(* what sbrk_aligned changes, whatever the ABI allows. Its registers are the *)
(* ones sbrk_contract lets _sbrk_r change, apart from X30, which             *)
(* sbrk_aligned saves and restores: X0-X18, the flags, Q0-Q7, Q16-Q31 and    *)
(* the top halves of Q8-Q15. Its memory is its own 32-byte frame, the sk     *)
(* bytes below it that _sbrk_r may use, sbrk_start and the regions of        *)
(* _sbrk_r. Everything else is preserved, including X19-X30, SP and the      *)
(* bottom halves of Q8-Q15.                                                  *)
(* ========================================================================= *)

needs "arm/proofs/newlib_nano/nano_image.ml";;
needs "arm/proofs/utils/mlkem_native_libc.ml";;
needs "arm/proofs/utils/regions_call.ml";;

(* ------------------------------------------------------------------------- *)
(* Rounding up to a multiple of 8, as ALIGN_PTR(p, CHUNK_ALIGN) does.        *)
(* ------------------------------------------------------------------------- *)

let NANO_ALIGN8_BOUNDS = prove
 (`!x. x <= 8 * (x + 7) DIV 8 /\ 8 * (x + 7) DIV 8 < x + 8`,
  GEN_TAC THEN MP_TAC(SPECL [`x + 7`; `8`] DIVISION) THEN ARITH_TAC);;

let NANO_ALIGN8_WORD = prove
 (`!b:int64.
        word_and (word_add b (word 7)) (word 18446744073709551608) =
        word(8 * (val b + 7) DIV 8)`,
  GEN_TAC THEN
  SUBST1_TAC(SYM((NUM_REDUCE_CONV THENC WORD_REDUCE_CONV)
    `word_not(word(2 EXP 3 - 1)):int64`)) THEN
  REWRITE_TAC[WORD_AND_NOT_MASK_WORD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ARITH_RULE `18446744073709551616 = 8 * 2305843009213693952`;
              GSYM DIV_MOD] THEN
  REWRITE_TAC[GSYM MOD_MULT2] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(INST_TYPE [`:64`,`:N`]
    (SPEC `8 * (val(b:int64) + 7) DIV 8` WORD_MOD_SIZE)) THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let NANO_ALIGN8_EQ = prove
 (`!b:int64.
        b = word(8 * (val b + 7) DIV 8) ==> 8 * (val b + 7) DIV 8 = val b`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  MP_TAC(SPEC `val(b:int64)` NANO_ALIGN8_BOUNDS) THEN
  MP_TAC(ISPEC `b:int64` VAL_BOUND_64) THEN
  SPEC_TAC(`8 * (val(b:int64) + 7) DIV 8`,`p:num`) THEN
  SPEC_TAC(`val(b:int64)`,`x:num`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  ASM_CASES_TAC `p < 2 EXP 64` THENL [ASM_MESON_TAC[MOD_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `p MOD 2 EXP 64 = p - 2 EXP 64` MP_TAC THENL
   [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN ASM_ARITH_TAC;
    ASM_ARITH_TAC]);;

let NANO_ALIGN8_SUB = prove
 (`!b:int64.
        ~(b = word(8 * (val b + 7) DIV 8))
        ==> val b < 8 * (val b + 7) DIV 8 /\
            val(word_sub (word(8 * (val b + 7) DIV 8)) b) =
            8 * (val b + 7) DIV 8 - val b`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `val(b:int64)` NANO_ALIGN8_BOUNDS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(b:int64) < 8 * (val b + 7) DIV 8` ASSUME_TAC THENL
   [REWRITE_TAC[LT_LE] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM `word:num->int64`) THEN
    ASM_REWRITE_TAC[WORD_VAL] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `word_sub (word(8 * (val(b:int64) + 7) DIV 8)) b =
    word(8 * (val b + 7) DIV 8 - val b):int64`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM WORD_VAL] THEN
    ASM_SIMP_TAC[WORD_SUB; LT_IMP_LE];
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC]);;

let NANO_SLOP_COND = prove
 (`!x m l p. x < p ==> ((x + m) + p - x <= l <=> p + m <= l)`,
  ARITH_TAC);;

let NANO_SLOP_RESULT = prove
 (`!(b:int64) (n:int64) (limit:int64).
     val b < 8 * (val b + 7) DIV 8 /\
     8 * (val b + 7) DIV 8 + val n <= val limit
     ==> ~(val(word_add (word_add b n) (word 1)) = 0)`,
  REPEAT GEN_TAC THEN MP_TAC(ISPEC `limit:int64` VAL_BOUND_64) THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_1; DIMINDEX_64] THEN
  SPEC_TAC(`8 * (val(b:int64) + 7) DIV 8`,`p:num`) THEN
  SPEC_TAC(`val(b:int64)`,`x:num`) THEN SPEC_TAC(`val(n:int64)`,`y:num`) THEN
  SPEC_TAC(`val(limit:int64)`,`l:num`) THEN REPEAT GEN_TAC THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(x + y) MOD 2 EXP 64 = x + y /\ (x + y + 1) MOD 2 EXP 64 = x + y + 1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `((x + y) MOD 2 EXP 64 + 1) MOD 2 EXP 64 = 0` THEN
  ASM_REWRITE_TAC[GSYM ADD_ASSOC] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The stack window of sbrk_aligned is its own frame of 32 bytes and, below  *)
(* it, the window of _sbrk_r.                                                *)
(* ------------------------------------------------------------------------- *)

let NANO_SBRK_ALIGNED_WINDOW = prove
 (`!(stackpointer:int64) sk (a:int64).
     MAYCHANGE [memory :> bytes(stackpointer,32);
                memory :> bytes(word_sub stackpointer (word sk),sk);
                memory :> bytes(a,8)] subsumed
     MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk + 32);
                memory :> bytes(a,8)]`,
  let cth = prove
   (`!(stackpointer:int64) sk.
       contained (stackpointer,32)
                 (word_sub stackpointer (word sk),sk + 32) /\
       contained (word_sub stackpointer (word sk),sk)
                 (word_sub stackpointer (word sk),sk + 32)`,
    REPEAT GEN_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[CONTAINED] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      EXISTS_TAC `sk + i:num` THEN CONJ_TAC THENL
       [ASM_ARITH_TAC; REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE];
      REWRITE_TAC[contained; CONTAINED_MODULO_REFL] THEN ARITH_TAC]) in
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE; SEQ_ID] THEN
  MATCH_MP_TAC(MESON[SUBSUMED_FOR_SEQ]
   `D ,, D = D /\ (A1:A->A->bool) subsumed D /\ A2 subsumed D /\
    A3 subsumed D ==> (A1 ,, A2 ,, A3) subsumed D`) THEN
  REPEAT CONJ_TAC THENL
   [MAYCHANGE_IDEMPOT_TAC; MATCH_MP_TAC SUBSUMED_SEQ_LEFT;
    MATCH_MP_TAC SUBSUMED_SEQ_LEFT; MATCH_MP_TAC SUBSUMED_SEQ_RIGHT] THEN
  CONJ_TAC THEN TRY SUBSUMED_ID_MAYCHANGE_TAC THEN
  TRY(MATCH_ACCEPT_TAC SUBSUMED_REFL) THEN
  MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
  MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
  REWRITE_TAC[GSYM contained; cth]);;

(* ------------------------------------------------------------------------- *)
(* The correctness theorem. The precondition has the break b of              *)
(* sbrk_contract, and st in sbrk_start. The hypotheses keep the 32 + sk      *)
(* bytes below the stack pointer, which sbrk_aligned and _sbrk_r use, apart  *)
(* from the image, the GOT slot of _sbrk_r, sbrk_start and the code and data *)
(* (ea,el) of _sbrk_r, sbrk_start apart from (ea,el), and all of these apart *)
(* from the regions of _sbrk_r. The result and the break in the              *)
(* postcondition are as described at the top of this file.                  *)
(* ------------------------------------------------------------------------- *)

let NANO_SBRK_ALIGNED_CORRECT_STMT =
 `!sf ea el ev sk regions start limit brk_repr pc n b st
   stackpointer returnaddress.
      sbrk_model regions start limit brk_repr /\
      sbrk_contract sf ea el ev sk regions limit brk_repr /\
      aligned 4096 (word pc:int64) /\
      val n < 2 EXP 63 /\
      aligned 16 stackpointer /\
      ALLPAIRS nonoverlapping
       [word_sub stackpointer (word(sk + 32)),sk + 32]
       [word pc,nano_size; word(pc + nano_got_sbrk_r),8;
        word(pc + nano_sbrk_start),8; ea,el] /\
      nonoverlapping (word(pc + nano_sbrk_start),8) (ea,el) /\
      ALLPAIRS nonoverlapping
       [word_sub stackpointer (word(sk + 32)),sk + 32;
        word(pc + nano_sbrk_start),8; word pc,nano_size;
        word(pc + nano_got_sbrk_r),8; ea,el]
       regions
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) newlib_nano_mc /\
                read PC s = word(pc + nano_fn_sbrk_aligned) /\
                read SP s = stackpointer /\
                read X30 s = returnaddress /\
                C_ARGUMENTS [n] s /\
                read (memory :> bytes64(word(pc + nano_got_sbrk_r))) s = sf /\
                read (memory :> bytes64(word(pc + nano_sbrk_start))) s = st /\
                read (memory :> bytes(ea,el)) s = ev /\
                brk_repr b s)
           (\s. read PC s = returnaddress /\
                read (memory :> bytes64(word(pc + nano_sbrk_start))) s =
                (if st = word 0 then b else st) /\
                (if 8 * (val b + 7) DIV 8 + val n <= val limit
                 then C_RETURN s = word(8 * (val b + 7) DIV 8) /\
                      brk_repr (word_add (word(8 * (val b + 7) DIV 8)) n) s
                 else C_RETURN s = word_neg(word 1) /\
                      brk_repr (if val b + val n <= val limit
                                then word_add b n else b) s))
           (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
            MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 32)),
                                       sk + 32);
                       memory :> bytes(word(pc + nano_sbrk_start),8)] ,,
            MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

(*** The code after the call of _sbrk_r for the n bytes, which reaches the
 *** state sk. b is the break before it, and p in the comments below is
 *** 8 * (val b + 7) DIV 8. call_tac b k simulates a call of _sbrk_r with
 *** break b reaching state sk, and transfer_tac carries brk_repr to the
 *** final state.
 ***)

let NANO_SBRK_ALIGNED_TAIL_TAC call_tac transfer_tac k =
  let minus1_tac =
    SUBGOAL_THEN `b:int64 = word_neg(word 1)` ASSUME_TAC THENL
     [UNDISCH_TAC `val(word_add (b:int64) (word 1)) = 0` THEN
      REWRITE_TAC[VAL_EQ_0; WORD_RULE
       `word_add b (word 1):int64 = word 0 <=> b = word_neg(word 1)`];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(8 * (val(b:int64) + 7) DIV 8 + val(n:int64) <=
                    val(limit:int64))`
     (fun th -> REWRITE_TAC[th]) THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      MP_TAC(ISPEC `limit:int64` VAL_BOUND_64) THEN ARITH_TAC;
      ALL_TAC] THEN
    CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THEN REWRITE_TAC[] THEN
    transfer_tac
  and fail_tac =
    SUBGOAL_THEN `~(8 * (val(b:int64) + 7) DIV 8 + val(n:int64) <=
                    val(limit:int64))`
     (fun th -> REWRITE_TAC[th]) THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        concl th = `~(val(b:int64) + val(n:int64) <= val(limit:int64))`)) THEN
      MP_TAC(SPEC `val(b:int64)` NANO_ALIGN8_BOUNDS) THEN ARITH_TAC;
      ALL_TAC] THEN
    CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THEN REWRITE_TAC[] THEN
    transfer_tac in
  CALL_COND_TAC k THENL
   [ARM_STEPS_TAC NEWLIB_NANO_EXEC ((k+1)--(k+2)) THEN PC_CASES_TAC THENL
     [(*** The break was -1, so the first call returns -1 ***)

      ARM_STEPS_TAC NEWLIB_NANO_EXEC ((k+3)--(k+7)) THEN
      REGIONS_FINAL_STATE_TAC THEN minus1_tac;

      ARM_STEPS_TAC NEWLIB_NANO_EXEC ((k+3)--(k+4)) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[NANO_ALIGN8_WORD]) THEN
      ARM_STEPS_TAC NEWLIB_NANO_EXEC ((k+5)--(k+6)) THEN PC_CASES_TAC THENL
       [(*** The break b was aligned: p = val b ***)

        SUBGOAL_THEN `word(8 * (val(b:int64) + 7) DIV 8) = b` ASSUME_TAC THENL
         [FIRST_X_ASSUM(MP_TAC o check (can
           (term_match [] `val(word_sub (b:int64) x) = 0`) o concl)) THEN
          REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN MESON_TAC[];
          ALL_TAC] THEN
        ARM_STEPS_TAC NEWLIB_NANO_EXEC ((k+7)--(k+10)) THEN
        REGIONS_FINAL_STATE_TAC THEN
        SUBGOAL_THEN `8 * (val(b:int64) + 7) DIV 8 = val b` ASSUME_TAC THENL
         [MATCH_MP_TAC NANO_ALIGN8_EQ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN transfer_tac;

        (*** It was not: the second call asks for p - val b more bytes ***)

        SUBGOAL_THEN `~(b = word(8 * (val(b:int64) + 7) DIV 8))`
         (STRIP_ASSUME_TAC o MATCH_MP NANO_ALIGN8_SUB) THENL
         [FIRST_X_ASSUM(MP_TAC o check (can
           (term_match [] `~(val(word_sub (b:int64) x) = 0)`) o concl)) THEN
          REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0];
          ALL_TAC] THEN
        SUBGOAL_THEN `val(word_add (b:int64) n) = val b + val n`
        ASSUME_TAC THENL
         [REWRITE_TAC[VAL_WORD_ADD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
          MP_TAC(ISPEC `limit:int64` VAL_BOUND_64) THEN
          FIRST_X_ASSUM(MP_TAC o check (fun th ->
            concl th = `val(b:int64) + val(n:int64) <= val(limit:int64)`)) THEN
          ARITH_TAC;
          ALL_TAC] THEN
        SUBGOAL_THEN `8 * (val(b:int64) + 7) DIV 8 - val b < 2 EXP 63`
        ASSUME_TAC THENL
         [MP_TAC(SPEC `val(b:int64)` NANO_ALIGN8_BOUNDS) THEN ARITH_TAC;
          ALL_TAC] THEN
        ARM_STEPS_TAC NEWLIB_NANO_EXEC ((k+7)--(k+8)) THEN
        LIBC_PLT_TAC NEWLIB_NANO_EXEC (k+8) THEN
        call_tac `word_add (b:int64) n` (k+13) THEN
        FIRST_ASSUM(fun th ->
          let c = concl th in
          if can (term_match [] `val(b:int64) < 8 * (val b + 7) DIV 8`) c
          then RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP NANO_SLOP_COND th])
          else NO_TAC) THEN
        CALL_COND_TAC (k+13) THENL
         [ARM_STEPS_TAC NEWLIB_NANO_EXEC ((k+14)--(k+15)) THEN
          SUBGOAL_THEN `~(val(word_add (word_add (b:int64) n) (word 1)) = 0)`
           (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
           [MATCH_MP_TAC NANO_SLOP_RESULT THEN EXISTS_TAC `limit:int64` THEN
            ASM_REWRITE_TAC[];
            ALL_TAC] THEN
          ARM_STEPS_TAC NEWLIB_NANO_EXEC ((k+16)--(k+19)) THEN
          REGIONS_FINAL_STATE_TAC THEN
          SUBST1_TAC(WORD_RULE
           `word_add (word(8 * (val(b:int64) + 7) DIV 8)) n =
            word_add (word_add b n)
                     (word_sub (word(8 * (val b + 7) DIV 8)) b)`) THEN
          transfer_tac;

          ARM_STEPS_TAC NEWLIB_NANO_EXEC ((k+14)--(k+20)) THEN
          REGIONS_FINAL_STATE_TAC THEN
          CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THEN REWRITE_TAC[] THEN
          transfer_tac]]];

    (*** The first call fails ***)

    ARM_STEPS_TAC NEWLIB_NANO_EXEC ((k+1)--(k+7)) THEN
    REGIONS_FINAL_STATE_TAC THEN fail_tac];;

let NANO_SBRK_ALIGNED_CORRECT = prove
 (NANO_SBRK_ALIGNED_CORRECT_STMT,
  MAP_EVERY X_GEN_TAC
   [`sf:int64`; `ea:int64`; `el:num`; `ev:num`; `sk:num`;
    `regions:(int64#num)list`; `start:int64`; `limit:int64`;
    `brk_repr:int64->armstate->bool`; `pc:num`; `n:int64`; `b:int64`;
    `st:int64`] THEN
  WORD_FORALL_OFFSET_TAC 32 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[WORD_RULE
   `word_sub (word_add x (word 32)) (word (sk + 32)):int64 =
    word_sub x (word sk)`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES; C_ARGUMENTS; C_RETURN] THEN
  REWRITE_TAC[SPECL [`pc:num`; `nano_got_sbrk_r:num`] WORD_ADD;
              SPECL [`pc:num`; `nano_sbrk_start:num`] WORD_ADD] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o REWRITE_RULE[sbrk_model])
   (CONJUNCTS_THEN2 (LABEL_TAC "H_SBRK" o REWRITE_RULE[sbrk_contract])
     (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "H_BRK_BOUND") (LABEL_TAC "H_BRK_FRAME")))) THEN

  (*** The stack window in two parts: the frame and the window of _sbrk_r ***)

  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (can (term_match []
      `aligned 16 (word_add x (word 32):int64)`) o concl)) THEN
    MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
    MATCH_MP_TAC(CONJUNCT2 ALIGNED_WORD_ADD_EQ) THEN
    REWRITE_TAC[aligned; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC DIVIDES_CONV)) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sk + 32 <= 2 EXP 64` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o
      MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] NONOVERLAPPING_IMP_SMALL_2) o
      check (can (term_match []
       `nonoverlapping_modulo (2 EXP 64)
         (val(word_sub (stackpointer:int64) (word sk)),sk + 32) (pc,1724)`) o
       concl)) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ALL (nonoverlapping (stackpointer:int64,32)) regions /\
    ALL (nonoverlapping (word_sub stackpointer (word sk):int64,sk)) regions`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN ALL_NONOVERLAPPING_SUB_TAC; ALL_TAC] THEN
  MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
  EXISTS_TAC
   `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
    MAYCHANGE [memory :> bytes(stackpointer:int64,32);
               memory :> bytes(word_sub stackpointer (word sk),sk);
               memory :> bytes(word_add (word pc) (word nano_sbrk_start),8)] ,,
    MAYCHANGE (MAP (\r. memory :> bytes r) (regions:(int64#num)list))` THEN
  CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC) THEN
    (MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
     MATCH_ACCEPT_TAC NANO_SBRK_ALIGNED_WINDOW);
    ALL_TAC] THEN

  (*** The callee-saved registers, and the frame as F0 ,, regions ***)

  REGIONS_EXISTING_PRESERVED_TAC `SP` THEN
  REGIONS_EXISTING_PRESERVED_TAC `X30` THEN
  REGIONS_PRESERVED_TAC "x19_init" `X19` THEN
  REGIONS_PRESERVED_TAC "x20_init" `X20` THEN
  REGIONS_PRESERVED_TAC "x29_init" `X29` THEN
  CONV_TAC(RAND_CONV
   (REWRITE_CONV[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THENC
    REGIONS_FRAME_NORM_CONV)) THEN

  W(fun (_,w) ->
    let fidem = REGIONS_FRAME_IDEMPOT_RULE (rand w) in
    let call_tac b n =
      USE_THEN "H_BRK_FRAME" (fun fth ->
        REGIONS_CALL_TAC "H_SBRK" NEWLIB_NANO_EXEC [fth] fidem
         [b; `read X0 s`; `read SP s`; `read X30 s`] n)
    and transfer_tac =
      USE_THEN "H_BRK_FRAME" (fun fth -> ABSTRACT_TRANSFER_TAC [fth]) in

    ENSURES_INIT_TAC "s0" THEN
    USE_THEN "H_BRK_BOUND" (fun th ->
      FIRST_ASSUM(MP_TAC o MATCH_MP th o check (fun th ->
        can (term_match [] `brk_repr (b:int64) (s0:armstate)`)
            (concl th)))) THEN
    STRIP_TAC THEN
    ARM_STEPS_TAC NEWLIB_NANO_EXEC (1--4) THEN MLKEM_NATIVE_ADRP_TAC THEN
    ARM_STEPS_TAC NEWLIB_NANO_EXEC (5--7) THEN
    CASE_SPLIT_TAC `val(st:int64) = 0` THENL
     [(*** sbrk_start is 0: record the break, by _sbrk_r(0), first ***)

      ARM_STEPS_TAC NEWLIB_NANO_EXEC [8] THEN
      LIBC_PLT_TAC NEWLIB_NANO_EXEC 8 THEN
      call_tac `b:int64` 13 THEN
      SUBGOAL_THEN `st:int64 = word 0` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[GSYM VAL_EQ_0]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
      ASM_REWRITE_TAC[ADD_CLAUSES; WORD_ADD_0] THEN STRIP_TAC THEN
      ARM_STEPS_TAC NEWLIB_NANO_EXEC (14--17) THEN
      LIBC_PLT_TAC NEWLIB_NANO_EXEC 17 THEN
      call_tac `b:int64` 22 THEN
      NANO_SBRK_ALIGNED_TAIL_TAC call_tac transfer_tac 22;

      (*** sbrk_start was already set ***)

      SUBGOAL_THEN `~(st:int64 = word 0)` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[GSYM VAL_EQ_0]; ALL_TAC] THEN
      ARM_STEPS_TAC NEWLIB_NANO_EXEC (8--9) THEN
      LIBC_PLT_TAC NEWLIB_NANO_EXEC 9 THEN
      call_tac `b:int64` 14 THEN
      NANO_SBRK_ALIGNED_TAIL_TAC call_tac transfer_tac 14]));;
