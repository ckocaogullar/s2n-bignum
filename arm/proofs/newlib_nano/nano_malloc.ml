(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* newlib-nano's malloc meets malloc_contract.                               *)
(*                                                                           *)
(* nano_malloc in nano-mallocr.c rounds the request s up to a chunk size     *)
(* alloc_size: s rounded up to a multiple of 8, plus the 8-byte header, and  *)
(* at least MALLOC_MINCHUNK (16). A chunk size of MAX_ALLOC_SIZE (2^31) or   *)
(* more sets errno to ENOMEM. Otherwise it walks the free list for the first *)
(* chunk r with                                                              *)
(*                                                                           *)
(*   int rem = r->size - alloc_size;                                         *)
(*                                                                           *)
(* at least 0. It splits r if rem >= MALLOC_MINCHUNK, giving the remainder   *)
(* back to the list in r's place, and otherwise unlinks r, from free_list or *)
(* from its predecessor p. If no chunk fits it asks sbrk_aligned for         *)
(* alloc_size bytes. If that fails it walks to the last free chunk p, and if *)
(* p ends at the break, _sbrk_r(0), it asks sbrk_aligned for the             *)
(* alloc_size - p->size bytes missing from p, grows p to alloc_size and      *)
(* unlinks it. Each failure sets errno to ENOMEM and returns NULL; otherwise *)
(* malloc returns r plus the header, which is 8-aligned, so the padding code *)
(* after the alignment check never runs.                                     *)
(*                                                                           *)
(* NANO_MALLOC_CORRECT proves malloc_contract for the image of nano_image.ml *)
(* at pc + nano_fn_malloc, with the model of nano_model.ml. The calls of     *)
(* _sbrk_r and __errno_location go through the PLT to the addresses in the   *)
(* GOT, assumed to meet sbrk_contract and errno_location_contract. The calls *)
(* of sbrk_aligned use NANO_SBRK_ALIGNED_CORRECT. The proof follows each     *)
(* path of the code, with lemmas for the loops and for the code that writes  *)
(* the heap, and in the end shows the result and new state of nano_alloc.   *)
(*                                                                           *)
(* rem is a 32-bit difference. It is the exact r->size - alloc_size only if  *)
(* r->size < alloc_size + 2^31 (NANO_REM32), so the theorem assumes that the *)
(* sbrk region, which holds every chunk, is smaller than 2^31 + 16 bytes,    *)
(* the weakest bound that works for every request. The README, under int     *)
(* rem, shows what goes wrong without it.                                    *)
(* ========================================================================= *)

needs "arm/proofs/newlib_nano/nano_sbrk_aligned.ml";;
needs "arm/proofs/newlib_nano/nano_model.ml";;

(* ------------------------------------------------------------------------- *)
(* A loop run a given number of times, with its invariant at one point of    *)
(* the code. Unlike ENSURES_WHILE_UP_TAC, it allows no iterations at all.    *)
(* ------------------------------------------------------------------------- *)

let ENSURES_COUNTED_LOOP = prove
 (`!k (p:num->A->bool) P Q C (step:A->A->bool).
        C ,, C = C /\
        ensures step P (p 0) C /\
        (!i. i < k ==> ensures step (p i) (p (i + 1)) C) /\
        ensures step (p k) Q C
        ==> ensures step P Q C`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. i <= k ==> ensures step P ((p:num->A->bool) i) C`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN
    EXISTS_TAC `(p:num->A->bool) i` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN REWRITE_TAC[ADD1] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_ARITH_TAC;
    MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN
    EXISTS_TAC `(p:num->A->bool) k` THEN ASM_SIMP_TAC[LE_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* int rem. malloc compares a free chunk of m bytes with the k it needs by   *)
(* the 32-bit difference of their low halves. For k < 2^31 that is m - k     *)
(* exactly when m < k + 2^31.                                                *)
(* ------------------------------------------------------------------------- *)

let NANO_REM32 = prove
 (`!m k. k < 2 EXP 31 /\ m < k + 2 EXP 31
         ==> ival(word_sub (word_zx (word m:int64))
                           (word_zx (word k:int64)):int32) = &m - &k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IVAL_IWORD_GALOIS; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC; ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[IWORD_INT_SUB; WORD_ZX_WORD; DIMINDEX_64; GSYM WORD_IWORD] THEN
  BINOP_TAC THEN ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_32; MOD_MOD_EXP_MIN] THEN CONV_TAC NUM_REDUCE_CONV);;

let NANO_REM32_WORD = prove
 (`!m k. k < 2 EXP 31 /\ k <= m /\ m < k + 2 EXP 31
         ==> word_zx (word_sub (word_zx (word m:int64))
                               (word_zx (word k:int64)):int32):int64 =
             word(m - k)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32;
              DIMINDEX_64] THEN
  REWRITE_TAC[VAL_WORD_SUB_CASES] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
  SUBGOAL_THEN
   `(m MOD 2 EXP 64) MOD 2 EXP 32 = m /\ (k MOD 2 EXP 64) MOD 2 EXP 32 = k`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN REWRITE_TAC[MOD_MOD_EXP_MIN] THEN
    CONV_TAC NUM_REDUCE_CONV THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[]]);;

(*** cmp w0, #15 then b.le: the remainder r is at most 15 ***)

let NANO_LE15 = prove
 (`!r. r < 2 EXP 31
       ==> (~(~(val (word_sub (word_zx (word r:int64)) (word 15):int32) = 0) /\
              (ival (word_sub (word_zx (word r:int64)) (word 15):int32) < &0 <=>
               ~(ival (word_zx (word r:int64):int32) - &15 =
                 ival (word_sub (word_zx (word r:int64)) (word 15):int32)))) <=>
            r < 16)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word_zx (word r:int64):int32 = word r` SUBST1_TAC THENL
   [REWRITE_TAC[WORD_ZX_WORD; DIMINDEX_64] THEN
    ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
    REWRITE_TAC[DIMINDEX_32; MOD_MOD_EXP_MIN] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word r:int32) = r` ASSUME_TAC THENL
   [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_32] THEN
    UNDISCH_TAC `r < 2 EXP 31` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ival(word r:int32) = &r` SUBST1_TAC THENL
   [MP_TAC(ISPEC `word r:int32` IVAL_EQ_VAL) THEN
    ASM_REWRITE_TAC[DIMINDEX_32] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `r < 2 EXP 31` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ival(word_sub (word r) (word 15):int32) = &r - &15`
  SUBST1_TAC THENL
   [REWRITE_TAC[IVAL_IWORD_GALOIS; DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[IWORD_INT_SUB; GSYM WORD_IWORD] THEN
    UNDISCH_TAC `r < 2 EXP 31` THEN REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_POW] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  REWRITE_TAC[GSYM VAL_EQ] THEN ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[INT_ARITH `x - &15:int < &0 <=> x < &15`; INT_OF_NUM_LT] THEN
  ARITH_TAC);;

(*** mov w1, w20 for a chunk size k below 2^32 ***)

let NANO_ZX32 = prove
 (`!k. k < 2 EXP 32 ==> word_zx (word_zx (word k:int64):int32):int64 = word k`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32;
              DIMINDEX_64] THEN
  SUBGOAL_THEN `k < 2 EXP 64` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `k < 2 EXP 32 ==> k < 2 EXP 64`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[MOD_LT]);;

(* ------------------------------------------------------------------------- *)
(* The request size. malloc computes the chunk size k for n bytes as        *)
(* nano_alloc does, MAX (8 * ((n + 7) DIV 8) + 8) 16, but in 64 bits, and    *)
(* fails at once if the sum wraps or k is 2^31 or more. The branch it takes  *)
(* is the one nano_alloc takes, and when it goes on X20 holds k.            *)
(* ------------------------------------------------------------------------- *)

let NANO_MALLOC_SIZE_COND = prove
 (`!n:int64.
     ((if ~(val (if 16 <= val (word_add (word (8 * (val n + 7) DIV 8))
                                        (word 8):int64)
                 then word_add (word (8 * (val n + 7) DIV 8)) (word 8):int64
                 else word 16) <= val n /\
            ~(val (word_sub n
                    (if 16 <= val (word_add (word (8 * (val n + 7) DIV 8))
                                            (word 8):int64)
                     then word_add (word (8 * (val n + 7) DIV 8)) (word 8)
                     else word 16)) = 0))
       then (&(val (word_add (word (8 * (val n + 7) DIV 8))
                             (word 8):int64)):int) - &2147483647 =
            &(val (word_add (word (8 * (val n + 7) DIV 8))
                            (word 18446744071562067977):int64))
       else true) /\
      ~(if ~(val (if 16 <= val (word_add (word (8 * (val n + 7) DIV 8))
                                         (word 8):int64)
                  then word_add (word (8 * (val n + 7) DIV 8)) (word 8):int64
                  else word 16) <= val n /\
             ~(val (word_sub n
                     (if 16 <= val (word_add (word (8 * (val n + 7) DIV 8))
                                             (word 8):int64)
                      then word_add (word (8 * (val n + 7) DIV 8)) (word 8)
                      else word 16)) = 0))
        then val (word_add (word (8 * (val n + 7) DIV 8))
                           (word 18446744071562067977):int64) = 0
        else false)) <=>
     2 EXP 31 <= MAX (8 * (val n + 7) DIV 8 + 8) 16`,
  GEN_TAC THEN
  MP_TAC(SPEC `val(n:int64)` NANO_ALIGN8_BOUNDS) THEN
  MP_TAC(ISPEC `n:int64` VAL_BOUND_64) THEN
  ABBREV_TAC `a = 8 * (val(n:int64) + 7) DIV 8` THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM WORD_ADD; VAL_WORD; DIMINDEX_64; VAL_EQ_0;
              WORD_SUB_EQ_0] THEN
  ASM_CASES_TAC `a + 8 < 2 EXP 64` THENL
   [ASM_SIMP_TAC[MOD_LT] THEN ASM_CASES_TAC `16 <= a + 8` THEN
    ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    ASM_SIMP_TAC[MOD_LT; ARITH_RULE `16 < 2 EXP 64`] THENL
     [SUBGOAL_THEN `~(a + 8 <= val(n:int64))` (fun th -> REWRITE_TAC[th]) THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_64] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      ASM_SIMP_TAC[ARITH_RULE `16 <= x ==> MAX x 16 = x`] THEN
      ASM_CASES_TAC `2147483639 <= a` THENL
       [SUBGOAL_THEN
         `(a + 18446744071562067977) MOD 18446744073709551616 =
          a - 2147483639`
        SUBST1_TAC THENL
         [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN ASM_ARITH_TAC;
          ALL_TAC] THEN
        ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB] THEN
        REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN ASM_ARITH_TAC;
        SUBGOAL_THEN
         `(a + 18446744071562067977) MOD 18446744073709551616 =
          a + 18446744071562067977`
        SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
        REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN ASM_ARITH_TAC];
      SUBGOAL_THEN `~(16 <= val(n:int64))` (fun th -> REWRITE_TAC[th]) THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `(a + 18446744071562067977) MOD 2 EXP 64 = a + 18446744071562067977`
      SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
      SUBGOAL_THEN `MAX (a + 8) 16 = 16` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC];
    SUBGOAL_THEN `(a + 8) MOD 2 EXP 64 = (a + 8) - 2 EXP 64` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(16 <= (a + 8) - 2 EXP 64)` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `16 <= val(n:int64) /\ ~(n = word 16)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN
      REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_ARITH_TAC;
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]]);;

let NANO_MALLOC_SIZE_K = prove
 (`!n:int64.
     ~(2 EXP 31 <= MAX (8 * (val n + 7) DIV 8 + 8) 16)
     ==> (if 16 <= val (word_add (word (8 * (val n + 7) DIV 8)) (word 8):int64)
          then word_add (word (8 * (val n + 7) DIV 8)) (word 8)
          else word 16):int64 =
         word (MAX (8 * (val n + 7) DIV 8 + 8) 16)`,
  GEN_TAC THEN ABBREV_TAC `a = 8 * (val(n:int64) + 7) DIV 8` THEN
  DISCH_TAC THEN REWRITE_TAC[GSYM WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(a + 8) MOD 2 EXP 64 = a + 8` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[MAX] THEN
  ASM_CASES_TAC `16 <= a + 8` THEN ASM_REWRITE_TAC[] THEN
  AP_TERM_TAC THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The first-fit loop skips N chunks that are too small. The postconditions  *)
(* of the loops leave out aligned_bytes_loaded, which ARM_BIGSTEP_TAC        *)
(* carries over from the state before the loop.                              *)
(* ------------------------------------------------------------------------- *)

let NANO_MALLOC_WALK = prove
 (`!pc hd fl k N.
      N < LENGTH fl /\ (!i. i < N ==> SND(EL i fl) < k) /\ k < 2 EXP 31
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) newlib_nano_mc /\
                read PC s = word(pc + 0x414) /\
                read X19 s = hd /\ read X2 s = hd /\
                read X1 s = word k /\
                listseg (read memory s) hd (word 0) fl)
           (\s. read PC s = word(pc + 0x414) /\
                read X19 s = listseg_ptr fl (word 0) N /\
                read X2 s = listseg_ptr fl (word 0) (N - 1) /\
                read X1 s = word k /\
                listseg (read memory s) hd (word 0) fl)
           (MAYCHANGE [PC; X0; X2; X19] ,, MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  MATCH_MP_TAC ENSURES_COUNTED_LOOP THEN EXISTS_TAC `N:num` THEN
  EXISTS_TAC
   `\i s. aligned_bytes_loaded s (word pc) newlib_nano_mc /\
          read PC s = word(pc + 0x414) /\
          read X19 s = listseg_ptr fl (word 0) i /\
          read X2 s = listseg_ptr fl (word 0) (i - 1) /\
          read X1 s = word k /\
          listseg (read memory s) hd (word 0) fl` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MAYCHANGE_IDEMPOT_TAC;
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM(ASSUME_TAC o SYM o MATCH_MP LISTSEG_HEAD) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[SUB_0];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN ENSURES_INIT_TAC "s0" THEN
    LISTSEG_STEP_TAC `i:num` THEN
    ARM_STEPS_TAC NEWLIB_NANO_EXEC (1--3) THEN
    SUBGOAL_THEN
     `ival(word_sub (word_zx (word (SND (EL i (fl:(int64#num)list))):int64))
                    (word_zx (word k:int64)):int32) < &0`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [MP_TAC(SPECL [`SND(EL i (fl:(int64#num)list))`; `k:num`] NANO_REM32) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (is_forall o concl)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[INT_ARITH `!m k:int. m - k < &0 <=> m < k`;
                      INT_OF_NUM_LT];
      ALL_TAC] THEN
    ARM_STEPS_TAC NEWLIB_NANO_EXEC (4--7) THEN
    SUBGOAL_THEN `~(val(listseg_ptr fl (word 0) (i + 1)) = 0)`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [REWRITE_TAC[VAL_EQ_0] THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP LISTSEG_PTR_EQ_NULL th]) THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ADD_SUB];
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* When sbrk_aligned fails, malloc walks to the last free chunk.             *)
(* ------------------------------------------------------------------------- *)

let NANO_MALLOC_LAST = prove
 (`!pc hd fl.
      ~(fl = [])
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) newlib_nano_mc /\
                read PC s = word(pc + 0x520) /\
                read X0 s = hd /\
                listseg (read memory s) hd (word 0) fl)
           (\s. read PC s = word(pc + 0x52c) /\
                read X0 s = word 0 /\
                read X19 s = FST(LAST fl) /\
                listseg (read memory s) hd (word 0) fl)
           (MAYCHANGE [PC; X0; X19] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `LENGTH(fl:(int64#num)list) - 1 < LENGTH fl /\
    LENGTH(fl:(int64#num)list) - 1 + 1 = LENGTH fl`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(fl:(int64#num)list = [])` THEN
    REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC ENSURES_COUNTED_LOOP THEN
  EXISTS_TAC `LENGTH(fl:(int64#num)list) - 1` THEN
  EXISTS_TAC
   `\i s. aligned_bytes_loaded s (word pc) newlib_nano_mc /\
          read PC s = word(pc + 0x520) /\
          read X0 s = listseg_ptr fl (word 0) i /\
          listseg (read memory s) hd (word 0) fl` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MAYCHANGE_IDEMPOT_TAC;
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM(ASSUME_TAC o SYM o MATCH_MP LISTSEG_HEAD) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN ENSURES_INIT_TAC "s0" THEN
    LISTSEG_STEP_TAC `i:num` THEN
    ARM_STEPS_TAC NEWLIB_NANO_EXEC (1--3) THEN
    SUBGOAL_THEN `~(val(listseg_ptr fl (word 0) (i + 1)) = 0)`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [REWRITE_TAC[VAL_EQ_0] THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP LISTSEG_PTR_EQ_NULL th]) THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ENSURES_INIT_TAC "s0" THEN
    LISTSEG_STEP_TAC `LENGTH(fl:(int64#num)list) - 1` THEN
    ARM_STEPS_TAC NEWLIB_NANO_EXEC (1--3) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[listseg_ptr; LT_REFL; VAL_WORD_0]) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[LAST_EL]]);;

(* ------------------------------------------------------------------------- *)
(* The stack window of malloc: its own frame of 48 bytes, the window of      *)
(* sbrk_aligned below it and, inside that, the window of _sbrk_r for the     *)
(* call that malloc makes directly.                                          *)
(* ------------------------------------------------------------------------- *)

let NANO_MALLOC_WINDOW = prove
 (`!(stackpointer:int64) sk.
     MAYCHANGE [memory :> bytes(stackpointer,48);
                memory :> bytes(word_sub stackpointer (word(sk + 32)),sk + 32);
                memory :> bytes(word_sub stackpointer (word sk),sk)] subsumed
     MAYCHANGE
      [memory :> bytes(word_sub stackpointer (word(sk + 32)),sk + 80)]`,
  let cth = prove
   (`!(stackpointer:int64) sk.
       contained (stackpointer,48)
                 (word_sub stackpointer (word(sk + 32)),sk + 80) /\
       contained (word_sub stackpointer (word(sk + 32)),sk + 32)
                 (word_sub stackpointer (word(sk + 32)),sk + 80) /\
       contained (word_sub stackpointer (word sk),sk)
                 (word_sub stackpointer (word(sk + 32)),sk + 80)`,
    REPEAT GEN_TAC THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[CONTAINED] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      EXISTS_TAC `sk + 32 + i:num` THEN CONJ_TAC THENL
       [ASM_ARITH_TAC; REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE];
      REWRITE_TAC[contained; CONTAINED_MODULO_REFL] THEN ARITH_TAC;
      REWRITE_TAC[CONTAINED] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      EXISTS_TAC `32 + i:num` THEN CONJ_TAC THENL
       [ASM_ARITH_TAC; REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE]]) in
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE; SEQ_ID] THEN
  MATCH_MP_TAC(MESON[SUBSUMED_FOR_SEQ]
   `D ,, D = D /\ (A1:A->A->bool) subsumed D /\ A2 subsumed D /\
    A3 subsumed D ==> (A1 ,, A2 ,, A3) subsumed D`) THEN
  REPEAT CONJ_TAC THEN
  TRY(CONV_TAC(LAND_CONV ASSIGNS_IDEMPOT_CONV) THEN REFL_TAC) THEN
  MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
  MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
  REWRITE_TAC[GSYM contained; cth]);;

(* ------------------------------------------------------------------------- *)
(* The heap ghost. The parts of nano_repr in memory, the free list and the   *)
(* headers of the allocated chunks, and the contents of the live blocks all  *)
(* lie in the sbrk region, so they hold in any state that agrees with the    *)
(* current one on that region.                                               *)
(* ------------------------------------------------------------------------- *)

let NANO_HEAP_FRAME = prove
 (`!start (limit:int64) fl al ss b hd cont s s'.
        nano_inv start (fl,al,ss,b) /\
        val start <= val b /\ val b <= val limit /\
        listseg (read memory s) hd (word 0) fl /\
        ALL (\(a,k,n). read (memory :> bytes64 a) s = word k) al /\
        ALL (\x. read (memory :> bytes x) s = cont x)
            (nano_live (fl,al,ss,b)) /\
        read (memory :> bytes(start,val limit - val start)) s' =
        read (memory :> bytes(start,val limit - val start)) s
        ==> listseg (read memory s') hd (word 0) fl /\
            ALL (\(a,k,n). read (memory :> bytes64 a) s' = word k) al /\
            ALL (\x. read (memory :> bytes x) s' = cont x)
                (nano_live (fl,al,ss,b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NANO_INV_MEM) THEN
  MP_TAC(ISPEC `limit:int64` VAL_BOUND_64) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x n. val(start:int64) <= val x /\ val x + n <= val(limit:int64)
          ==> read (memory :> bytes(x,n)) s' = read (memory :> bytes(x,n)) s`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC READ_BYTES_CONTAINED_EQ THEN
    MAP_EVERY EXISTS_TAC
     [`start:int64`; `val(limit:int64) - val(start:int64)`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTAINED_CHUNKS THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `listseg (read memory s) hd (word 0) fl` THEN
    MATCH_MP_TAC(TAUT `(q <=> p) ==> p ==> q`) THEN
    MATCH_MP_TAC LISTSEG_FRAME_COMPONENT THEN
    MAP_EVERY X_GEN_TAC [`a:int64`; `m:num`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`a:int64`; `m:num`] o
      check (fun th -> is_forall(concl th) &&
                       length(fst(strip_forall(concl th))) = 2)) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    UNDISCH_TAC `ALL (\(a,k,n). read (memory :> bytes64 a) s = word k)
                     (al:(int64#num#num)list)` THEN
    REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`a:int64`; `k:num`; `n:num`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`a:int64`; `k:num`; `n:num`] o
      check (fun th -> is_forall(concl th) &&
                       length(fst(strip_forall(concl th))) = 3 &&
                       can (find_term ((=) `s:armstate`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC READ_MEMORY_BYTES64_EQ THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`a:int64`; `k:num`; `n:num`] o
      check (fun th -> is_forall(concl th) &&
                       length(fst(strip_forall(concl th))) = 3)) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    UNDISCH_TAC `ALL (\x. read (memory :> bytes x) s = cont x)
                     (nano_live (fl,al,ss,b))` THEN
    REWRITE_TAC[nano_live; ALL_MAP] THEN
    REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM; o_THM] THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`a:int64`; `k:num`; `n:num`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`a:int64`; `k:num`; `n:num`] o
      check (fun th -> is_forall(concl th) &&
                       length(fst(strip_forall(concl th))) = 3 &&
                       can (find_term ((=) `s:armstate`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`a:int64`; `k:num`; `n:num`] o
      check (fun th -> is_forall(concl th) &&
                       length(fst(strip_forall(concl th))) = 3)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `val(word_add a (word 8):int64) = val a + 8`
     SUBST1_TAC THENL
     [MATCH_MP_TAC VAL_WORD_ADD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]]);;

(*** The headers of the allocated chunks and the contents of the live
 *** blocks hold in any state that agrees on the bytes outside some regions
 *** W, if W misses every allocated chunk.
 ***)

let NANO_ALLOC_OUTSIDE = prove
 (`!al W (s:armstate) s' cont.
        ALL (\(a,k,n). n + 8 <= k /\ val a + k < 2 EXP 64) al /\
        (!a k n. MEM (a,k,n) al ==> ALL (nonoverlapping (a,k)) W) /\
        (!x. ALL (nonoverlapping (x,1)) W
             ==> read (memory :> bytes8 x) s' = read (memory :> bytes8 x) s) /\
        ALL (\(a,k,n). read (memory :> bytes64 a) s = word k) al /\
        ALL (\x. read (memory :> bytes x) s = cont x)
            (MAP (\(a,k,n). word_add a (word 8),n) al)
        ==> ALL (\(a,k,n). read (memory :> bytes64 a) s' = word k) al /\
            ALL (\x. read (memory :> bytes x) s' = cont x)
                (MAP (\(a,k,n). word_add a (word 8),n) al)`,
  let tail_tac =
    SUBGOAL_THEN `n + 8 <= k /\ val(a:int64) + k < 2 EXP 64`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "B" (MP_TAC o SPEC `(a:int64,k:num,n:num)` o
        REWRITE_RULE[GSYM ALL_MEM]) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ALL (nonoverlapping (a:int64,k)) W` ASSUME_TAC THENL
     [USE_THEN "D" MATCH_MP_TAC THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    (MATCH_MP_TAC BYTES64_OUTSIDE_EQ ORELSE MATCH_MP_TAC BYTES_OUTSIDE_EQ) THEN
    EXISTS_TAC `W:(int64#num)list` THEN
    USE_THEN "F" (fun th -> REWRITE_TAC[th]) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (term_match [] `ALL (nonoverlapping (a:int64,k:num)) W`)
          (concl th))) THEN
    MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`r1:int64`; `r2:num`] THEN DISCH_TAC THEN
    MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
    MAP_EVERY EXISTS_TAC [`a:int64`; `k:num`; `r1:int64`; `r2:num`] THEN
    ASM_REWRITE_TAC[contained; CONTAINED_MODULO_REFL; LE_REFL] THEN
    FIRST
     [DISJ1_TAC THEN ASM_ARITH_TAC;
      REWRITE_TAC[GSYM contained] THEN MATCH_MP_TAC CONTAINED_CHUNKS THEN
      SUBGOAL_THEN `val(word_add a (word 8):int64) = val a + 8`
      SUBST1_TAC THENL
       [MATCH_MP_TAC VAL_WORD_ADD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]] in
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL_MAP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "B") (CONJUNCTS_THEN2 (LABEL_TAC "D")
   (CONJUNCTS_THEN2 (LABEL_TAC "F")
     (CONJUNCTS_THEN2 (LABEL_TAC "H") (LABEL_TAC "L"))))) THEN
  CONJ_TAC THENL [REMOVE_THEN "H" MP_TAC; REMOVE_THEN "L" MP_TAC] THEN
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM; o_THM] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `a:int64` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `k:num` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN tail_tac);;

(* ------------------------------------------------------------------------- *)
(* sxtw of a remainder below 2^31.                                           *)
(* ------------------------------------------------------------------------- *)

let NANO_SXTW = prove
 (`!x. x < 2 EXP 31
       ==> word_sxfrom 31 (word_subword (word x:int64) (0,32)):int64 = word x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(word x:int64) = x` ASSUME_TAC THENL
   [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `word_subword (word x:int64) (0,32):int64 = word x`
  SUBST1_TAC THENL
   [SIMP_TAC[WORD_SUBWORD_WORD; DIMINDEX_64; ARITH_RULE `0 + 32 <= 64`] THEN
    REWRITE_TAC[EXP; DIV_1] THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM IVAL_EQ] THEN
  SUBGOAL_THEN `ival(word x:int64) = &x` ASSUME_TAC THENL
   [MP_TAC(ISPEC `word x:int64` IVAL_EQ_VAL) THEN
    ASM_REWRITE_TAC[DIMINDEX_64] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[IVAL_WORD_SXFROM_UNIQUE; DIMINDEX_64; ARITH_RULE `31 < 64`] THEN
  REWRITE_TAC[INTEGER_RULE `(x:int == x) (mod n)`] THEN
  UNDISCH_TAC `x < 2 EXP 31` THEN REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_POW] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The stores that unlink, split and resize chunks, as separate theorems     *)
(* from a point where malloc has decided what to do to the point where it    *)
(* computes the pointer it returns. Each carries an arbitrary predicate J of *)
(* the state that depends only on the bytes outside the words it writes,     *)
(* such as the parts of the free list that it does not change, the headers   *)
(* of the allocated chunks and the contents of the live blocks. The words    *)
(* written to the heap are in the frame as the whole sbrk region, which is   *)
(* how the contract's frame has them. The tactics below prove that the       *)
(* words written are disjoint from each other and from the code, widen the  *)
(* frame to the sbrk region and carry J with ENSURES_FRAME_INVARIANT.        *)
(* ------------------------------------------------------------------------- *)

let NANO_DISJ_TAC =
  FIRST [MATCH_MP_TAC NONOVERLAPPING_CHUNKS THEN ASM_REWRITE_TAC[] THEN
         ASM_ARITH_TAC;
         W(fun (_,w) ->
           let a,n = dest_pair(rand(rator w)) in
           MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
           MAP_EVERY EXISTS_TAC
            [a; n; `start:int64`; `val(limit:int64) - val(start:int64)`] THEN
           REPEAT CONJ_TAC THENL
            [ASM_REWRITE_TAC[];
             REWRITE_TAC[contained; CONTAINED_MODULO_REFL; LE_REFL];
             MATCH_MP_TAC CONTAINED_CHUNKS THEN ASM_ARITH_TAC])];;

let NANO_TAIL_SETUP_TAC (pairs:term) =
  SUBGOAL_THEN pairs MP_TAC THENL
   [REWRITE_TAC[PAIRWISE; ALL] THEN REPEAT CONJ_TAC THEN NANO_DISJ_TAC;
    REWRITE_TAC[PAIRWISE; ALL] THEN STRIP_TAC];;

let BYTES64_SUBSUMED_TAC =
  MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
  GEN_REWRITE_TAC (LAND_CONV o TRY_CONV) [ASSIGNS_BYTES64] THEN
  MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN REWRITE_TAC[GSYM contained] THEN
  MATCH_MP_TAC CONTAINED_CHUNKS THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;;

let NANO_TAIL_WIDEN_TAC fine =
  MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC fine THEN
  CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC) THEN
    TRY(MATCH_ACCEPT_TAC SUBSUMED_REFL) THEN
    MATCH_MP_TAC MAYCHANGE_SUBSUMED_ALL THEN REPEAT CONJ_TAC THENL
     [MAYCHANGE_IDEMPOT_TAC;
      SUBSUMED_ID_MAYCHANGE_TAC;
      REWRITE_TAC[ALL; MAYCHANGE_SING] THEN REPEAT CONJ_TAC THEN
      BYTES64_SUBSUMED_TAC];
    ALL_TAC];;

let NANO_TAIL_FRAME_TAC =
  MATCH_MP_TAC ENSURES_FRAME_INVARIANT THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN STRIP_TAC THEN
    USE_THEN "J" MATCH_MP_TAC THEN EXISTS_TAC `s:armstate` THEN
    ASM_REWRITE_TAC[ALL] THEN X_GEN_TAC `x:int64` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_comb(concl th) && rand(concl th) = `s':armstate`)) THEN
    SPEC_TAC(`s':armstate`,`s':armstate`) THEN
    SPEC_TAC(`s:armstate`,`s:armstate`) THEN
    REWRITE_TAC[SOME_FLAGS] THEN FRAME_PRESERVES_TAC;
    ALL_TAC];;

(*** Splitting the chunk (c,j) after the chunk (p,mp): c gets the header k,
 *** p points to c + k, and c + k gets the header j - k and the old next
 *** pointer of c.
 ***)

let NANO_MALLOC_SPLIT_MID = prove
 (`!pc start (limit:int64) c j k p mp cnext J.
      val start <= val p /\ val p + mp <= val c /\ 16 <= mp /\
      val c + j <= val limit /\ 16 <= k /\ k + 16 <= j /\ j - k < 2 EXP 31 /\
      nonoverlapping (word pc,1724) (start,val limit - val start) /\
      (!s s'. J s /\
              (!x. ALL (nonoverlapping (x,1))
                       [c,8; word_add p (word 8),8; word_add c (word k),8;
                        word_add c (word(k + 8)),8]
                   ==> read (memory :> bytes8 x) s' =
                       read (memory :> bytes8 x) s)
              ==> J s')
      ==> ensures arm
           (\s. (aligned_bytes_loaded s (word pc) newlib_nano_mc /\
                 read PC s = word(pc + 0x428) /\
                 read X19 s = c /\ read X2 s = p /\ read X20 s = word k /\
                 read X0 s = word(j - k) /\
                 read (memory :> bytes64(word_add c (word 8))) s = cnext) /\
                J s)
           (\s. (read PC s = word(pc + 0x44c) /\
                 read X19 s = c /\ read X2 s = p /\ read X20 s = word k /\
                 read (memory :> bytes64 c) s = word k /\
                 read (memory :> bytes64(word_add p (word 8))) s =
                 word_add c (word k) /\
                 read (memory :> bytes64(word_add c (word k))) s =
                 word(j - k) /\
                 read (memory :> bytes64(word_add c (word(k + 8)))) s =
                 cnext) /\
                J s)
           (MAYCHANGE [PC; X0; X1] ,, MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [events] ,,
            MAYCHANGE [memory :> bytes(start,val limit - val start)])`,
  REPEAT GEN_TAC THEN REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(LABEL_TAC "J") THEN
  MP_TAC(ISPEC `limit:int64` VAL_BOUND_64) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `val(word_add c (word k):int64) = val c + k /\
    val(word_add c (word(k + 8)):int64) = val c + k + 8 /\
    val(word_add c (word 8):int64) = val c + 8 /\
    val(word_add p (word 8):int64) = val p + 8`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC VAL_WORD_ADD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  NANO_TAIL_SETUP_TAC
   `PAIRWISE nonoverlapping
     [c:int64,8; word_add c (word 8),8; word_add p (word 8),8;
      word_add c (word k),8; word_add c (word(k + 8)),8] /\
    ALL (nonoverlapping (word pc:int64,1724))
     [c,8; word_add c (word 8),8; word_add p (word 8),8;
      word_add c (word k),8; word_add c (word(k + 8)),8]` THEN
  NANO_TAIL_WIDEN_TAC
   `MAYCHANGE [PC; X0; X1] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 c; memory :> bytes64 (word_add p (word 8));
               memory :> bytes64 (word_add c (word k));
               memory :> bytes64 (word_add c (word(k + 8)))]` THEN
  NANO_TAIL_FRAME_TAC THEN
  REWRITE_TAC[SOME_FLAGS] THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC NEWLIB_NANO_EXEC (1--4) THEN
  SUBGOAL_THEN `~(val(word_sub (p:int64) c) = 0)`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
    DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [MATCH_MP NANO_SXTW (ASSUME `j - k < 2 EXP 31`)]) THEN
  ARM_STEPS_TAC NEWLIB_NANO_EXEC (5--9) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

(*** Splitting the first chunk (c,j): c gets the header k, free_list points
 *** to c + k, and c + k gets the header j - k and the old next pointer of c.
 ***)

let NANO_MALLOC_SPLIT_HEAD = prove
 (`!pc start (limit:int64) c j k cnext J.
      val start <= val c /\ val c + j <= val limit /\
      16 <= k /\ k + 16 <= j /\ j - k < 2 EXP 31 /\
      nonoverlapping (word pc,1724) (start,val limit - val start) /\
      nonoverlapping (word_add (word pc) (word 131096),8)
                     (start,val limit - val start) /\
      (!s s'. J s /\
              (!x. ALL (nonoverlapping (x,1))
                       [c,8; word_add c (word k),8; word_add c (word(k + 8)),8;
                        word_add (word pc) (word 131096),8]
                   ==> read (memory :> bytes8 x) s' =
                       read (memory :> bytes8 x) s)
              ==> J s')
      ==> ensures arm
           (\s. (aligned_bytes_loaded s (word pc) newlib_nano_mc /\
                 read PC s = word(pc + 0x428) /\
                 read X19 s = c /\ read X2 s = c /\ read X20 s = word k /\
                 read X21 s = word_add (word pc) (word 131072) /\
                 read X0 s = word(j - k) /\
                 read (memory :> bytes64(word_add c (word 8))) s = cnext) /\
                J s)
           (\s. (read PC s = word(pc + 0x48c) /\
                 read X19 s = c /\ read X20 s = word k /\
                 read (memory :> bytes64 c) s = word k /\
                 read (memory :> bytes64(word_add (word pc) (word 131096))) s =
                 word_add c (word k) /\
                 read (memory :> bytes64(word_add c (word k))) s =
                 word(j - k) /\
                 read (memory :> bytes64(word_add c (word(k + 8)))) s =
                 cnext) /\
                J s)
           (MAYCHANGE [PC; X0; X1; X2; X21] ,, MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [events] ,,
            MAYCHANGE [memory :> bytes(start,val limit - val start)] ,,
            MAYCHANGE [memory :> bytes64(word_add (word pc) (word 131096))])`,
  REPEAT GEN_TAC THEN REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(LABEL_TAC "J") THEN
  MP_TAC(ISPEC `limit:int64` VAL_BOUND_64) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `val(word_add c (word k):int64) = val c + k /\
    val(word_add c (word(k + 8)):int64) = val c + k + 8 /\
    val(word_add c (word 8):int64) = val c + 8`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC VAL_WORD_ADD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  NANO_TAIL_SETUP_TAC
   `PAIRWISE nonoverlapping
     [c:int64,8; word_add c (word 8),8;
      word_add c (word k),8; word_add c (word(k + 8)),8] /\
    ALL (nonoverlapping (word pc:int64,1724))
     [c,8; word_add c (word 8),8;
      word_add c (word k),8; word_add c (word(k + 8)),8] /\
    ALL (nonoverlapping (word_add (word pc) (word 131096):int64,8))
     [c,8; word_add c (word 8),8;
      word_add c (word k),8; word_add c (word(k + 8)),8]` THEN
  NANO_TAIL_WIDEN_TAC
   `MAYCHANGE [PC; X0; X1; X2; X21] ,, MAYCHANGE SOME_FLAGS ,,
    MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 c;
               memory :> bytes64 (word_add c (word k));
               memory :> bytes64 (word_add c (word(k + 8)))] ,,
    MAYCHANGE [memory :> bytes64(word_add (word pc) (word 131096))]` THEN
  NANO_TAIL_FRAME_TAC THEN
  REWRITE_TAC[SOME_FLAGS] THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC NEWLIB_NANO_EXEC (1--4) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [MATCH_MP NANO_SXTW (ASSUME `j - k < 2 EXP 31`)]) THEN
  ARM_STEPS_TAC NEWLIB_NANO_EXEC (5--11) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

(*** Taking the whole chunk c after the chunk p: p points past c ***)

let NANO_MALLOC_WHOLE_MID = prove
 (`!pc start (limit:int64) c p mp cnext J.
      val start <= val p /\ val p + mp <= val c /\ 16 <= mp /\
      val c + 16 <= val limit /\
      nonoverlapping (word pc,1724) (start,val limit - val start) /\
      (!s s'. J s /\
              (!x. ALL (nonoverlapping (x,1)) [word_add p (word 8),8]
                   ==> read (memory :> bytes8 x) s' =
                       read (memory :> bytes8 x) s)
              ==> J s')
      ==> ensures arm
           (\s. (aligned_bytes_loaded s (word pc) newlib_nano_mc /\
                 read PC s = word(pc + 0x4c0) /\
                 read X19 s = c /\ read X2 s = p /\
                 read (memory :> bytes64(word_add c (word 8))) s = cnext) /\
                J s)
           (\s. (read PC s = word(pc + 0x48c) /\ read X19 s = c /\
                 read (memory :> bytes64(word_add p (word 8))) s = cnext) /\
                J s)
           (MAYCHANGE [PC; X0] ,, MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [events] ,,
            MAYCHANGE [memory :> bytes(start,val limit - val start)])`,
  REPEAT GEN_TAC THEN REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(LABEL_TAC "J") THEN
  MP_TAC(ISPEC `limit:int64` VAL_BOUND_64) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `val(word_add c (word 8):int64) = val c + 8 /\
    val(word_add p (word 8):int64) = val p + 8`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC VAL_WORD_ADD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  NANO_TAIL_SETUP_TAC
   `PAIRWISE nonoverlapping
     [word_add c (word 8):int64,8; word_add p (word 8),8] /\
    ALL (nonoverlapping (word pc:int64,1724))
     [word_add c (word 8),8; word_add p (word 8),8]` THEN
  NANO_TAIL_WIDEN_TAC
   `MAYCHANGE [PC; X0] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_add p (word 8))]` THEN
  NANO_TAIL_FRAME_TAC THEN
  REWRITE_TAC[SOME_FLAGS] THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC NEWLIB_NANO_EXEC (1--3) THEN
  SUBGOAL_THEN `~(val(word_sub (p:int64) c) = 0)`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
    DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ARM_STEPS_TAC NEWLIB_NANO_EXEC (4--5) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

(*** Taking the whole first chunk c: free_list points past c ***)

let NANO_MALLOC_WHOLE_HEAD = prove
 (`!pc c cnext J.
      (!s s'. J s /\
              (!x. ALL (nonoverlapping (x,1))
                       [word_add (word pc) (word 131096),8]
                   ==> read (memory :> bytes8 x) s' =
                       read (memory :> bytes8 x) s)
              ==> J s')
      ==> ensures arm
           (\s. (aligned_bytes_loaded s (word pc) newlib_nano_mc /\
                 read PC s = word(pc + 0x4c0) /\
                 read X19 s = c /\ read X2 s = c /\
                 read X21 s = word_add (word pc) (word 131072) /\
                 read (memory :> bytes64(word_add c (word 8))) s = cnext) /\
                J s)
           (\s. (read PC s = word(pc + 0x48c) /\ read X19 s = c /\
                 read (memory :> bytes64(word_add (word pc) (word 131096))) s =
                 cnext) /\
                J s)
           (MAYCHANGE [PC; X0; X21] ,, MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [events] ,,
            MAYCHANGE [memory :> bytes64(word_add (word pc) (word 131096))])`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "J") THEN
  NANO_TAIL_FRAME_TAC THEN
  REWRITE_TAC[SOME_FLAGS] THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC NEWLIB_NANO_EXEC (1--6) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

(*** The header of a chunk of fresh memory from sbrk_aligned ***)

let NANO_MALLOC_FRESH = prove
 (`!pc start (limit:int64) r k J.
      val start <= val r /\ val r + 8 <= val limit /\
      nonoverlapping (word pc,1724) (start,val limit - val start) /\
      (!s s'. J s /\
              (!x. ALL (nonoverlapping (x,1)) [r,8]
                   ==> read (memory :> bytes8 x) s' =
                       read (memory :> bytes8 x) s)
              ==> J s')
      ==> ensures arm
           (\s. (aligned_bytes_loaded s (word pc) newlib_nano_mc /\
                 read PC s = word(pc + 0x488) /\
                 read X0 s = r /\ read X19 s = r /\ read X20 s = word k) /\
                J s)
           (\s. (read PC s = word(pc + 0x48c) /\ read X19 s = r /\
                 read (memory :> bytes64 r) s = word k) /\
                J s)
           (MAYCHANGE [PC] ,, MAYCHANGE [events] ,,
            MAYCHANGE [memory :> bytes(start,val limit - val start)])`,
  REPEAT GEN_TAC THEN REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(LABEL_TAC "J") THEN
  MP_TAC(ISPEC `limit:int64` VAL_BOUND_64) THEN DISCH_TAC THEN
  NANO_TAIL_SETUP_TAC `ALL (nonoverlapping (word pc:int64,1724)) [r,8]` THEN
  NANO_TAIL_WIDEN_TAC
   `MAYCHANGE [PC] ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 r]` THEN
  NANO_TAIL_FRAME_TAC THEN
  ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC NEWLIB_NANO_EXEC [1] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

(*** Growing the last free chunk a from m to k bytes, after sbrk has given
 *** the bytes missing from it.
 ***)

let NANO_MALLOC_MERGE_SIZE = prove
 (`!pc start (limit:int64) a m k hd J.
      val start <= val a /\ val a + 8 <= val limit /\
      nonoverlapping (word pc,1724) (start,val limit - val start) /\
      (!s s'. J s /\
              (!x. ALL (nonoverlapping (x,1)) [a,8]
                   ==> read (memory :> bytes8 x) s' =
                       read (memory :> bytes8 x) s)
              ==> J s')
      ==> ensures arm
           (\s. (aligned_bytes_loaded s (word pc) newlib_nano_mc /\
                 read PC s = word(pc + 0x558) /\
                 read X19 s = a /\ read X20 s = word_sub (word k) (word m) /\
                 read X21 s = word_add (word pc) (word 131072) /\
                 read (memory :> bytes64 a) s = word m /\
                 read (memory :> bytes64(word_add (word pc) (word 131096))) s =
                 hd) /\
                J s)
           (\s. (read PC s = word(pc + 0x56c) /\ read X19 s = a /\
                 read X1 s = hd /\
                 read X21 s = word_add (word pc) (word 131088) /\
                 read (memory :> bytes64 a) s = word k) /\
                J s)
           (MAYCHANGE [PC; X0; X1; X21] ,, MAYCHANGE [events] ,,
            MAYCHANGE [memory :> bytes(start,val limit - val start)])`,
  REPEAT GEN_TAC THEN REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(LABEL_TAC "J") THEN
  MP_TAC(ISPEC `limit:int64` VAL_BOUND_64) THEN DISCH_TAC THEN
  NANO_TAIL_SETUP_TAC `ALL (nonoverlapping (word pc:int64,1724)) [a,8]` THEN
  NANO_TAIL_WIDEN_TAC
   `MAYCHANGE [PC; X0; X1; X21] ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 a]` THEN
  NANO_TAIL_FRAME_TAC THEN
  ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC NEWLIB_NANO_EXEC (1--5) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE);;

(*** Removing a, which was the only free chunk: free_list becomes NULL ***)

let NANO_MALLOC_MERGE_SINGLE = prove
 (`!pc a J.
      (!s s'. J s /\
              (!x. ALL (nonoverlapping (x,1))
                       [word_add (word pc) (word 131096),8]
                   ==> read (memory :> bytes8 x) s' =
                       read (memory :> bytes8 x) s)
              ==> J s')
      ==> ensures arm
           (\s. (aligned_bytes_loaded s (word pc) newlib_nano_mc /\
                 read PC s = word(pc + 0x56c) /\
                 read X1 s = a /\ read X19 s = a /\
                 read X21 s = word_add (word pc) (word 131088) /\
                 read (memory :> bytes64(word_add a (word 8))) s = word 0) /\
                J s)
           (\s. (read PC s = word(pc + 0x48c) /\ read X19 s = a /\
                 read (memory :> bytes64(word_add (word pc) (word 131096))) s =
                 word 0) /\
                J s)
           (MAYCHANGE [PC; X0] ,, MAYCHANGE [events] ,,
            MAYCHANGE [memory :> bytes64(word_add (word pc) (word 131096))])`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "J") THEN
  NANO_TAIL_FRAME_TAC THEN
  ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC NEWLIB_NANO_EXEC (1--5) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

(*** Removing a, the last of several free chunks: the loop walks from the
 *** head to the chunk before a, which then ends the list. The chunks before
 *** a are l0, as the segment from the head to a.
 ***)

let NANO_MALLOC_MERGE_WALK = prove
 (`!pc start (limit:int64) hd l0 a J.
      ~(l0 = []) /\ ~(a = word 0) /\ ALL (\(c,j). ~(c = a)) l0 /\
      val start <= val(FST(LAST l0)) /\ val(FST(LAST l0)) + 16 <= val limit /\
      nonoverlapping (word pc,1724) (start,val limit - val start) /\
      (!s s'. J s /\
              (!x. ALL (nonoverlapping (x,1))
                       [word_add (FST(LAST l0)) (word 8),8]
                   ==> read (memory :> bytes8 x) s' =
                       read (memory :> bytes8 x) s)
              ==> J s')
      ==> ensures arm
           (\s. (aligned_bytes_loaded s (word pc) newlib_nano_mc /\
                 read PC s = word(pc + 0x56c) /\
                 read X1 s = hd /\ read X19 s = a /\
                 listseg (read memory s) hd a l0) /\
                J s)
           (\s. (read PC s = word(pc + 0x48c) /\ read X19 s = a /\
                 read (memory :> bytes64(word_add (FST(LAST l0)) (word 8))) s =
                 word 0) /\
                J s)
           (MAYCHANGE [PC; X0; X1] ,, MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [events] ,,
            MAYCHANGE [memory :> bytes(start,val limit - val start)])`,
  REPEAT GEN_TAC THEN REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(LABEL_TAC "J") THEN
  MP_TAC(ISPEC `limit:int64` VAL_BOUND_64) THEN DISCH_TAC THEN
  ABBREV_TAC `q = FST(LAST(l0:(int64#num)list))` THEN
  SUBGOAL_THEN `val(word_add q (word 8):int64) = val q + 8` ASSUME_TAC THENL
   [MATCH_MP_TAC VAL_WORD_ADD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  NANO_TAIL_SETUP_TAC
   `ALL (nonoverlapping (word pc:int64,1724)) [word_add q (word 8),8]` THEN
  NANO_TAIL_WIDEN_TAC
   `MAYCHANGE [PC; X0; X1] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
    MAYCHANGE [memory :> bytes64 (word_add q (word 8))]` THEN
  NANO_TAIL_FRAME_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  SUBGOAL_THEN
   `LENGTH(l0:(int64#num)list) - 1 < LENGTH l0 /\
    LENGTH(l0:(int64#num)list) - 1 + 1 = LENGTH l0 /\
    listseg_ptr l0 a (LENGTH(l0:(int64#num)list) - 1) = q`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(l0:(int64#num)list = [])` THEN EXPAND_TAC "q" THEN
    SIMP_TAC[LAST_EL] THEN REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN DISCH_TAC THEN
    REPEAT CONJ_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC LISTSEG_PTR_EL THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC ENSURES_COUNTED_LOOP THEN
  EXISTS_TAC `LENGTH(l0:(int64#num)list) - 1` THEN
  EXISTS_TAC
   `\i s. aligned_bytes_loaded s (word pc) newlib_nano_mc /\
          read PC s = word(pc + 0x580) /\
          read X1 s = listseg_ptr l0 a i /\
          read X0 s = listseg_ptr l0 a (i + 1) /\
          read X19 s = a /\
          listseg (read memory s) hd a l0` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MAYCHANGE_IDEMPOT_TAC;

    (*** The head: its next pointer is a node or a, so not 0 ***)

    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM(ASSUME_TAC o SYM o MATCH_MP LISTSEG_HEAD o check (fun th ->
      can (term_match [] `listseg m p q l`) (concl th))) THEN
    LISTSEG_STEP_TAC `0` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `listseg_ptr l0 a 0 = hd`]) THEN
    ARM_STEPS_TAC NEWLIB_NANO_EXEC (1--2) THEN
    SUBGOAL_THEN `~(val(listseg_ptr l0 a 1) = 0)`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [REWRITE_TAC[VAL_EQ_0] THEN MATCH_MP_TAC LISTSEG_PTR_NONZERO THEN
      MAP_EVERY EXISTS_TAC [`read memory s2`; `hd:int64`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ARITH] THEN
    FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP LISTSEG_HEAD o check (fun th ->
      can (term_match [] `listseg m p q l`) (concl th)));

    (*** A chunk before the one that points to a ***)

    X_GEN_TAC `i:num` THEN DISCH_TAC THEN ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `~(listseg_ptr l0 a (i + 1) = a)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[LISTSEG_PTR_EL; ARITH_RULE `i < l - 1 ==> i + 1 < l`] THEN
      UNDISCH_TAC `ALL (\(c:int64,j:num). ~(c = a)) l0` THEN
      REWRITE_TAC[GSYM ALL_MEM] THEN
      DISCH_THEN(MP_TAC o SPEC `EL (i + 1) (l0:(int64#num)list)`) THEN
      ASM_SIMP_TAC[MEM_EL; ARITH_RULE `i < l - 1 ==> i + 1 < l`] THEN
      SPEC_TAC(`EL (i + 1) (l0:(int64#num)list)`,`x:int64#num`) THEN
      REWRITE_TAC[FORALL_PAIR_THM];
      ALL_TAC] THEN
    ARM_STEPS_TAC NEWLIB_NANO_EXEC (1--2) THEN
    SUBGOAL_THEN `~(val(word_sub (listseg_ptr l0 a (i + 1)) a) = 0)`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [ASM_REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0]; ALL_TAC] THEN
    LISTSEG_STEP_TAC `i + 1` THEN
    ARM_STEPS_TAC NEWLIB_NANO_EXEC (3--4) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];

    (*** The chunk before a: it now ends the list ***)

    ASM_REWRITE_TAC[] THEN SIMP_TAC[LISTSEG_PTR_LENGTH; LE_REFL] THEN
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC NEWLIB_NANO_EXEC (1--4) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The model's side of a first fit: when the chunks before (c,j) are all too *)
(* small and (c,j) is big enough, nano_alloc takes (c,j), split or whole.    *)
(* ------------------------------------------------------------------------- *)

let NANO_ALLOC_FIT = prove
 (`!limit l1 c j l2 al ss b n k.
        k = MAX (8 * (n + 7) DIV 8 + 8) 16 /\ ~(2 EXP 31 <= k) /\
        ALL (\(a,m). m < k) l1 /\ k <= j
        ==> nano_alloc limit (APPEND l1 (CONS (c,j) l2),al,ss,b) n =
            if 16 <= j - k
            then word_add c (word 8),
                 (APPEND l1 (CONS (word_add c (word k),j - k) l2),
                  CONS (c,k,n) al,ss,b)
            else word_add c (word 8),(APPEND l1 l2,CONS (c,j,n) al,ss,b)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nano_alloc] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `EX (\(a:int64,m). k <= m) (APPEND l1 (CONS (c,j) l2))`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[GSYM EX_MEM; MEM_APPEND; MEM] THEN
    EXISTS_TAC `(c:int64,j:num)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NANO_FIT_SPLIT] THEN COND_CASES_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Disjointness from the order of the free list. The chunks before (c,j) end *)
(* at or below c and the ones after start at or above c + j.                 *)
(* ------------------------------------------------------------------------- *)

let NONOVERLAPPING_IN_CHUNK = prove
 (`!(a:int64) k (c:int64) j (w:int64) m.
        (val a + k <= val c \/ val c + j <= val a) /\
        val c <= val w /\ val w + m <= val c + j /\
        val a + k <= 2 EXP 64 /\ val c + j <= 2 EXP 64
        ==> nonoverlapping (a,k) (w,m)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NONOVERLAPPING_CHUNKS THEN
  ASM_ARITH_TAC);;

let NANO_INV_ORDER = prove
 (`!start l1 c j l2 al ss b.
        nano_inv start (APPEND l1 (CONS (c,j) l2),al,ss,b)
        ==> (!a m. MEM (a,m) l1 ==> val a + m <= val c) /\
            (!a m. MEM (a,m) l2 ==> val c + j <= val a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nano_inv; SORTED_CHUNKS_INSERT] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Tactics for the frame conditions of J. They pick facts about one chunk    *)
(* out of the universally quantified ones that NANO_INV_MEM gives, and prove *)
(* that the words written lie outside the chunks that J talks about.         *)
(* ------------------------------------------------------------------------- *)

let NANO_HEAP_OUT_TAC =
  W(fun (_,gl) ->
    let wv,wn = dest_pair(rand gl) in
    MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
    MAP_EVERY EXISTS_TAC
     [`start:int64`; `val(limit:int64) - val(start:int64)`; wv; wn] THEN
    REPEAT CONJ_TAC THENL
     [ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC CONTAINED_CHUNKS THEN ASM_ARITH_TAC;
      REWRITE_TAC[contained; CONTAINED_MODULO_REFL; LE_REFL]]);;

let OUTSIDE_TAC =
  REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
  FIRST [MATCH_MP_TAC NONOVERLAPPING_CHUNKS THEN ASM_REWRITE_TAC[] THEN
         ASM_ARITH_TAC;
         NANO_HEAP_OUT_TAC];;

let NANO_FL_FACT_TAC (a:term) (m:term) =
  FIRST_ASSUM(fun th ->
    let vs,bod = strip_forall(concl th) in
    if length vs = 2 && is_imp bod &&
       can (find_term (fun t -> t = mk_comb(`(divides) 8`,el 1 vs))) bod
    then MP_TAC(SPECL [a; m] th) else NO_TAC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[MEM_APPEND; MEM]; STRIP_TAC];;

let NANO_AL_FACT_TAC (a:term) (k:term) (n:term) =
  FIRST_ASSUM(fun th ->
    let vs,bod = strip_forall(concl th) in
    if length vs = 3 && is_imp bod &&
       can (find_term (fun t ->
         t = mk_binop `(<):num->num->bool` (el 1 vs) `2 EXP 63`)) bod
    then MP_TAC(SPECL [a; k; n] th) else NO_TAC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC];;

let NANO_AL_FL_DISJ_TAC (a:term) (k:term) (n:term) (c:term) (j:term) =
  FIRST_ASSUM(fun th ->
    if is_forall(concl th) && length(fst(strip_forall(concl th))) = 5
    then MP_TAC(SPECL [a; k; n; c; j] th) else NO_TAC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[MEM_APPEND; MEM]; DISCH_TAC];;

let NANO_AL_TAC (w:term) (chunks:(term*term)list) =
  MP_TAC(ISPECL [`al:(int64#num#num)list`; w;
                 `s:armstate`; `s':armstate`; `cont:int64#num->num`]
         NANO_ALLOC_OUTSIDE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
      MAP_EVERY X_GEN_TAC [`a:int64`; `k:num`; `n:num`] THEN DISCH_TAC THEN
      NANO_AL_FACT_TAC `a:int64` `k:num` `n:num` THEN ASM_ARITH_TAC;
      MAP_EVERY X_GEN_TAC [`a:int64`; `k:num`; `n:num`] THEN DISCH_TAC THEN
      NANO_AL_FACT_TAC `a:int64` `k:num` `n:num` THEN
      MAP_EVERY (fun (c,j) ->
        NANO_AL_FL_DISJ_TAC `a:int64` `k:num` `n:num` c j) chunks THEN
      REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
      FIRST(map (fun (c,j) ->
        MATCH_MP_TAC NONOVERLAPPING_IN_CHUNK THEN
        MAP_EVERY EXISTS_TAC [c; j] THEN
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC) chunks @
            [MATCH_MP_TAC NONOVERLAPPING_CHUNKS THEN ASM_REWRITE_TAC[] THEN
             ASM_ARITH_TAC;
             NANO_HEAP_OUT_TAC])];
    SIMP_TAC[]];;

let NANO_ORDER_FACT_TAC (c:term) (j:term) =
  FIRST_ASSUM(fun th ->
    let tm = concl th in
    if is_forall tm && can (find_term (fun t -> t = mk_eq(`a:int64`,c))) tm
    then MP_TAC(SPECL [c; j] th) else NO_TAC) THEN
  REWRITE_TAC[] THEN DISCH_TAC;;

(*** J for unlinking (c,j) after (p,mp): the rest of the free list, the
 *** headers and the live blocks, none of which is in the next pointer of p.
 ***)

let NANO_WHOLE_MID_FRAME = prove
 (`!start (limit:int64) l1 p mp c j l2 al ss b hd cnext (cont:int64#num->num).
   nano_inv start (APPEND l1 (CONS (p,mp) (CONS (c,j) l2)),al,ss,b) /\
   val b <= val limit
   ==> !s s'. (listseg (read memory s) hd p l1 /\
               read (memory :> bytes64 p) s = word mp /\
               read (memory :> bytes64 c) s = word j /\
               listseg (read memory s) cnext (word 0) l2 /\
               ALL (\(a,k,n). read (memory :> bytes64 a) s = word k) al /\
               ALL (\x. read (memory :> bytes x) s = cont x)
                   (MAP (\(a,k,n). word_add a (word 8),n) al)) /\
              (!x. ALL (nonoverlapping (x,1)) [word_add p (word 8),8]
                   ==> read (memory :> bytes8 x) s' =
                       read (memory :> bytes8 x) s)
              ==> (listseg (read memory s') hd p l1 /\
                   read (memory :> bytes64 p) s' = word mp /\
                   read (memory :> bytes64 c) s' = word j /\
                   listseg (read memory s') cnext (word 0) l2 /\
                   ALL (\(a,k,n). read (memory :> bytes64 a) s' = word k) al /\
                   ALL (\x. read (memory :> bytes x) s' = cont x)
                       (MAP (\(a,k,n). word_add a (word 8),n) al))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NANO_INV_MEM) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NANO_INV_ORDER) THEN
  REWRITE_TAC[MEM; PAIR_EQ] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!a m. MEM (a,m) (l2:(int64#num)list) ==> val(c:int64) + j <= val(a:int64)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`start:int64`; `APPEND l1 [p:int64,mp:num]`; `c:int64`;
                   `j:num`; `l2:(int64#num)list`; `al:(int64#num#num)list`;
                   `ss:int64`; `b:int64`] NANO_INV_ORDER) THEN
    REWRITE_TAC[GSYM APPEND_ASSOC; APPEND] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  NANO_FL_FACT_TAC `p:int64` `mp:num` THEN
  NANO_FL_FACT_TAC `c:int64` `j:num` THEN
  NANO_ORDER_FACT_TAC `c:int64` `j:num` THEN
  MP_TAC(ISPEC `limit:int64` VAL_BOUND_64) THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(word_add p (word 8):int64) = val p + 8` ASSUME_TAC THENL
   [MATCH_MP_TAC VAL_WORD_ADD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`memory:(armstate,int64->byte)component`;
                   `[word_add p (word 8):int64,8]`; `s:armstate`; `s':armstate`;
                   `hd:int64`; `p:int64`; `l1:(int64#num)list`]
                  LISTSEG_OUTSIDE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY X_GEN_TAC [`a:int64`; `m:num`] THEN DISCH_TAC THEN
    NANO_FL_FACT_TAC `a:int64` `m:num` THEN
    SUBGOAL_THEN `val(a:int64) + m <= val(p:int64)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    OUTSIDE_TAC;
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `read (memory :> bytes64 p) s = word mp`)) THEN
    MATCH_MP_TAC BYTES64_OUTSIDE_EQ THEN
    EXISTS_TAC `[word_add p (word 8):int64,8]` THEN ASM_REWRITE_TAC[] THEN
    OUTSIDE_TAC;
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `read (memory :> bytes64 c) s = word j`)) THEN
    MATCH_MP_TAC BYTES64_OUTSIDE_EQ THEN
    EXISTS_TAC `[word_add p (word 8):int64,8]` THEN ASM_REWRITE_TAC[] THEN
    OUTSIDE_TAC;
    MP_TAC(ISPECL [`memory:(armstate,int64->byte)component`;
                   `[word_add p (word 8):int64,8]`; `s:armstate`; `s':armstate`;
                   `cnext:int64`; `word 0:int64`; `l2:(int64#num)list`]
           LISTSEG_OUTSIDE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY X_GEN_TAC [`a:int64`; `m:num`] THEN DISCH_TAC THEN
    NANO_FL_FACT_TAC `a:int64` `m:num` THEN
    SUBGOAL_THEN `val(c:int64) + j <= val(a:int64)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    OUTSIDE_TAC;
    NANO_AL_TAC `[word_add p (word 8):int64,8]` [`p:int64`,`mp:num`];
    NANO_AL_TAC `[word_add p (word 8):int64,8]` [`p:int64`,`mp:num`]]);;

(*** J for splitting (c,j) after (p,mp) into r bytes and the rest. The
 *** header of c is rewritten, so J has the rest of the free list, the
 *** headers and the live blocks.
 ***)

let NANO_SPLIT_MID_FRAME = prove
 (`!start (limit:int64) l1 p mp c j l2 al ss b r hd cnext (cont:int64#num->num).
   nano_inv start (APPEND l1 (CONS (p,mp) (CONS (c,j) l2)),al,ss,b) /\
   val b <= val limit /\ r + 16 <= j
   ==> !s s'. (listseg (read memory s) hd p l1 /\
               read (memory :> bytes64 p) s = word mp /\
               listseg (read memory s) cnext (word 0) l2 /\
               ALL (\(a,k,n). read (memory :> bytes64 a) s = word k) al /\
               ALL (\x. read (memory :> bytes x) s = cont x)
                   (MAP (\(a,k,n). word_add a (word 8),n) al)) /\
              (!x. ALL (nonoverlapping (x,1))
                       [c,8; word_add p (word 8),8; word_add c (word r),8;
                        word_add c (word(r + 8)),8]
                   ==> read (memory :> bytes8 x) s' =
                       read (memory :> bytes8 x) s)
              ==> (listseg (read memory s') hd p l1 /\
                   read (memory :> bytes64 p) s' = word mp /\
                   listseg (read memory s') cnext (word 0) l2 /\
                   ALL (\(a,k,n). read (memory :> bytes64 a) s' = word k) al /\
                   ALL (\x. read (memory :> bytes x) s' = cont x)
                       (MAP (\(a,k,n). word_add a (word 8),n) al))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NANO_INV_MEM) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NANO_INV_ORDER) THEN
  REWRITE_TAC[MEM; PAIR_EQ] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!a m. MEM (a,m) (l2:(int64#num)list) ==> val(c:int64) + j <= val(a:int64)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`start:int64`; `APPEND l1 [p:int64,mp:num]`; `c:int64`;
                   `j:num`; `l2:(int64#num)list`; `al:(int64#num#num)list`;
                   `ss:int64`; `b:int64`] NANO_INV_ORDER) THEN
    REWRITE_TAC[GSYM APPEND_ASSOC; APPEND] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  NANO_FL_FACT_TAC `p:int64` `mp:num` THEN
  NANO_FL_FACT_TAC `c:int64` `j:num` THEN
  NANO_ORDER_FACT_TAC `c:int64` `j:num` THEN
  MP_TAC(ISPEC `limit:int64` VAL_BOUND_64) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `val(word_add p (word 8):int64) = val p + 8 /\
    val(word_add c (word r):int64) = val c + r /\
    val(word_add c (word(r + 8)):int64) = val c + r + 8`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC VAL_WORD_ADD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`memory:(armstate,int64->byte)component`;
                   `[c:int64,8; word_add p (word 8),8; word_add c (word r),8;
                     word_add c (word(r + 8)),8]`; `s:armstate`; `s':armstate`;
                   `hd:int64`; `p:int64`; `l1:(int64#num)list`]
                  LISTSEG_OUTSIDE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY X_GEN_TAC [`a:int64`; `m:num`] THEN DISCH_TAC THEN
    NANO_FL_FACT_TAC `a:int64` `m:num` THEN
    SUBGOAL_THEN `val(a:int64) + m <= val(p:int64)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    OUTSIDE_TAC;
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `read (memory :> bytes64 p) s = word mp`)) THEN
    MATCH_MP_TAC BYTES64_OUTSIDE_EQ THEN
    EXISTS_TAC `[c:int64,8; word_add p (word 8),8; word_add c (word r),8;
                 word_add c (word(r + 8)),8]` THEN ASM_REWRITE_TAC[] THEN
    OUTSIDE_TAC;
    MP_TAC(ISPECL [`memory:(armstate,int64->byte)component`;
                   `[c:int64,8; word_add p (word 8),8; word_add c (word r),8;
                     word_add c (word(r + 8)),8]`; `s:armstate`; `s':armstate`;
                   `cnext:int64`; `word 0:int64`; `l2:(int64#num)list`]
           LISTSEG_OUTSIDE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY X_GEN_TAC [`a:int64`; `m:num`] THEN DISCH_TAC THEN
    NANO_FL_FACT_TAC `a:int64` `m:num` THEN
    SUBGOAL_THEN `val(c:int64) + j <= val(a:int64)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    OUTSIDE_TAC;
    NANO_AL_TAC `[c:int64,8; word_add p (word 8),8; word_add c (word r),8;
                  word_add c (word(r + 8)),8]`
                [`p:int64`,`mp:num`; `c:int64`,`j:num`];
    NANO_AL_TAC `[c:int64,8; word_add p (word 8),8; word_add c (word r),8;
                  word_add c (word(r + 8)),8]`
                [`p:int64`,`mp:num`; `c:int64`,`j:num`]]);;

(*** The same for splitting the first chunk, where the write of free_list
 *** at fls is outside the sbrk region.
 ***)

let NANO_SPLIT_HEAD_FRAME = prove
 (`!start (limit:int64) c j l2 al ss b r fls cnext (cont:int64#num->num).
   nano_inv start (CONS (c,j) l2,al,ss,b) /\
   val b <= val limit /\ r + 16 <= j /\
   nonoverlapping (fls,8) (start,val limit - val start)
   ==> !s s'. (listseg (read memory s) cnext (word 0) l2 /\
               ALL (\(a,k,n). read (memory :> bytes64 a) s = word k) al /\
               ALL (\x. read (memory :> bytes x) s = cont x)
                   (MAP (\(a,k,n). word_add a (word 8),n) al)) /\
              (!x. ALL (nonoverlapping (x,1))
                       [c,8; word_add c (word r),8; word_add c (word(r + 8)),8;
                        fls,8]
                   ==> read (memory :> bytes8 x) s' =
                       read (memory :> bytes8 x) s)
              ==> (listseg (read memory s') cnext (word 0) l2 /\
                   ALL (\(a,k,n). read (memory :> bytes64 a) s' = word k) al /\
                   ALL (\x. read (memory :> bytes x) s' = cont x)
                       (MAP (\(a,k,n). word_add a (word 8),n) al))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NANO_INV_MEM) THEN
  MP_TAC(ISPECL [`start:int64`; `[]:(int64#num)list`; `c:int64`;
                 `j:num`; `l2:(int64#num)list`; `al:(int64#num#num)list`;
                 `ss:int64`; `b:int64`] NANO_INV_ORDER) THEN
  ASM_REWRITE_TAC[APPEND; MEM] THEN STRIP_TAC THEN
  NANO_FL_FACT_TAC `c:int64` `j:num` THEN
  MP_TAC(ISPEC `limit:int64` VAL_BOUND_64) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `val(word_add c (word r):int64) = val c + r /\
    val(word_add c (word(r + 8)):int64) = val c + r + 8`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC VAL_WORD_ADD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`memory:(armstate,int64->byte)component`;
                   `[c:int64,8; word_add c (word r),8;
                     word_add c (word(r + 8)),8;
                     fls,8]`; `s:armstate`; `s':armstate`;
                   `cnext:int64`; `word 0:int64`; `l2:(int64#num)list`]
           LISTSEG_OUTSIDE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY X_GEN_TAC [`a:int64`; `m:num`] THEN DISCH_TAC THEN
    NANO_FL_FACT_TAC `a:int64` `m:num` THEN
    SUBGOAL_THEN `val(c:int64) + j <= val(a:int64)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    OUTSIDE_TAC;
    NANO_AL_TAC `[c:int64,8; word_add c (word r),8; word_add c (word(r + 8)),8;
                  fls,8]` [`c:int64`,`j:num`];
    NANO_AL_TAC `[c:int64,8; word_add c (word r),8; word_add c (word(r + 8)),8;
                  fls,8]` [`c:int64`,`j:num`]]);;

(* ------------------------------------------------------------------------- *)
(* The return of a block. malloc computes the pointer after the header and   *)
(* checks that it is 8-aligned, which it is since chunks are, and restores   *)
(* the registers from its frame. The split path has its own copy of the      *)
(* check, at 0x44c.                                                          *)
(* ------------------------------------------------------------------------- *)

let NANO_ALIGN8_ADD8 = prove
 (`!c:int64.
        8 divides val c /\ val c + 16 <= 2 EXP 64
        ==> word_and (word_add c (word 15)) (word 18446744073709551608) =
            word_add c (word 8)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `q:num` o REWRITE_RULE[divides]) THEN
  SUBST1_TAC(WORD_RULE
   `word_add c (word 15):int64 = word_add (word_add c (word 8)) (word 7)`) THEN
  REWRITE_TAC[NANO_ALIGN8_WORD] THEN
  SUBGOAL_THEN `val(word_add c (word 8):int64) = 8 * q + 8` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `val(c:int64) + 16 <= 2 EXP 64` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `((8 * q + 8) + 7) DIV 8 = q + 1` SUBST1_TAC THENL
   [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `7` THEN ARITH_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [GSYM WORD_VAL] THEN
  ASM_REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN ARITH_TAC);;

let nano_epilogue_stmt off =
  subst [mk_small_numeral off,`off:num`]
  `!pc c sp x19 x20 x21 x22 x29 ret.
      8 divides val c /\ val c + 16 <= 2 EXP 64 /\ aligned 16 sp
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) newlib_nano_mc /\
                read PC s = word(pc + off) /\
                read X19 s = c /\ read SP s = sp /\
                read (memory :> bytes64 sp) s = x29 /\
                read (memory :> bytes64(word_add sp (word 8))) s = ret /\
                read (memory :> bytes64(word_add sp (word 16))) s = x19 /\
                read (memory :> bytes64(word_add sp (word 24))) s = x20 /\
                read (memory :> bytes64(word_add sp (word 32))) s = x21 /\
                read (memory :> bytes64(word_add sp (word 40))) s = x22)
           (\s. read PC s = ret /\ read X0 s = word_add c (word 8) /\
                read SP s = word_add sp (word 48) /\
                read X19 s = x19 /\ read X20 s = x20 /\ read X21 s = x21 /\
                read X22 s = x22 /\ read X29 s = x29 /\ read X30 s = ret)
           (MAYCHANGE [PC; X0; X1; X2; X19; X20; X21; X22; X29; X30; SP] ,,
            MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`;;

let NANO_EPILOGUE_TAC =
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  MP_TAC(SPEC `c:int64` NANO_ALIGN8_ADD8) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC NEWLIB_NANO_EXEC (1--3) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
   `word_and (word_add c (word 15)) (word 18446744073709551608):int64 =
    word_add c (word 8)`]) THEN
  ARM_STEPS_TAC NEWLIB_NANO_EXEC (4--10) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

let NANO_MALLOC_EPILOGUE = prove
 (nano_epilogue_stmt 0x48c,NANO_EPILOGUE_TAC);;

let NANO_MALLOC_EPILOGUE_SPLIT = prove
 (nano_epilogue_stmt 0x44c,NANO_EPILOGUE_TAC);;

(* ------------------------------------------------------------------------- *)
(* nano_sbrk_aligned in the form of the postcondition of                     *)
(* NANO_SBRK_ALIGNED_CORRECT: a call for s bytes returns the break b rounded *)
(* up to a multiple of 8 if that and s bytes fit below the limit, and -1     *)
(* otherwise, with the break moved by s if only the padding call failed.     *)
(* ------------------------------------------------------------------------- *)

let NANO_SBRK_ALIGNED_EQ = prove
 (`!limit ss b s.
        nano_sbrk_aligned limit (ss,b) s =
        if 8 * (val b + 7) DIV 8 + val s <= val limit
        then word(8 * (val b + 7) DIV 8),(if ss = word 0 then b else ss),
             word_add (word(8 * (val b + 7) DIV 8)) s
        else word_neg(word 1),(if ss = word 0 then b else ss),
             (if val b + val s <= val limit then word_add b s else b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nano_sbrk_aligned; nano_sbrk] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MP_TAC(SPEC `val(b:int64)` NANO_ALIGN8_BOUNDS) THEN
  MP_TAC(ISPEC `b:int64` VAL_BOUND_64) THEN
  MP_TAC(ISPEC `limit:int64` VAL_BOUND_64) THEN
  MP_TAC(ISPEC `s:int64` VAL_BOUND_64) THEN
  ABBREV_TAC `x = 8 * (val(b:int64) + 7) DIV 8` THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `val(b:int64) + val(s:int64) <= val(limit:int64)` THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[] THENL
   [ALL_TAC;
    SUBGOAL_THEN `~(x + val(s:int64) <= val(limit:int64))`
     (fun th -> REWRITE_TAC[th]) THEN
    ASM_ARITH_TAC] THEN
  SUBGOAL_THEN `val(word_add b s:int64) = val b + val(s:int64)` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ADD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `b = word_neg(word 1):int64` THEN
  ASM_REWRITE_TAC[] THENL
   [(*** b is -1, which only fits below the limit with s = 0 ***)

    SUBGOAL_THEN `x = 2 EXP 64` ASSUME_TAC THENL
     [UNDISCH_TAC `8 * (val(b:int64) + 7) DIV 8 = x` THEN
      UNDISCH_TAC `b = word_neg(word 1):int64` THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[VAL_WORD_NEG_CASES; VAL_WORD_1; DIMINDEX_64] THEN
      CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(x + val(s:int64) <= val(limit:int64))`
     (fun th -> REWRITE_TAC[th]) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `q = word_and (word_add b (word 7)) (word_not (word 7)):int64` THEN
  SUBGOAL_THEN `val(q:int64) = 8 * val(word_add b (word 7):int64) DIV 8`
  ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN REWRITE_TAC[VAL_WORD_ALIGN8]; ALL_TAC] THEN
  MP_TAC(ISPECL [`q:int64`; `b:int64`] VAL_WORD_SUB_CASES) THEN
  REWRITE_TAC[DIMINDEX_64] THEN DISCH_TAC THEN
  ASM_CASES_TAC `val(b:int64) + 7 < 2 EXP 64` THENL
   [(*** No wraparound: the aligned pointer q is x ***)

    SUBGOAL_THEN `val(q:int64) = x` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      SUBGOAL_THEN `(val(b:int64) + 7) MOD 18446744073709551616 = val b + 7`
      SUBST1_TAC THENL
       [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `val(b:int64) + 7 < 2 EXP 64` THEN
        ARITH_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `q:int64 = word x` ASSUME_TAC THENL
     [ASM_MESON_TAC[WORD_VAL]; ALL_TAC] THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      concl th =
      `val(q:int64) = 8 * val(word_add b (word 7):int64) DIV 8`)) THEN
    ASM_CASES_TAC `x = val(b:int64)` THENL
     [SUBGOAL_THEN `q:int64 = b` ASSUME_TAC THENL
       [ASM_MESON_TAC[WORD_VAL]; ALL_TAC] THEN
      SUBGOAL_THEN `x + val(s:int64) <= val(limit:int64)` ASSUME_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[WORD_VAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(q:int64 = b)` ASSUME_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `val(word_sub q b:int64) = x - val(b:int64)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(val(b:int64) + val(s:int64)) + (x - val b) = x + val s`
    SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `x + val(s:int64) <= val(limit:int64)` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(word_add b s:int64 = word_neg(word 1))`
     (fun th -> REWRITE_TAC[th]) THENL
     [DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN
      ASM_REWRITE_TAC[VAL_WORD_NEG_CASES; VAL_WORD_1; DIMINDEX_64] THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
      REWRITE_TAC[PAIR_EQ] THEN CONV_TAC WORD_RULE];

    (*** b + 7 wraps around, so q is 0 and the padding call must fail ***)

    SUBGOAL_THEN `val(q:int64) = 0` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      SUBGOAL_THEN
       `(val(b:int64) + 7) MOD 18446744073709551616 =
        (val b + 7) - 18446744073709551616`
      SUBST1_TAC THENL
       [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN
        UNDISCH_TAC `~(val(b:int64) + 7 < 2 EXP 64)` THEN
        UNDISCH_TAC `val(b:int64) < 2 EXP 64` THEN ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `((val(b:int64) + 7) - 18446744073709551616) DIV 8 = 0`
      SUBST1_TAC THENL
       [MATCH_MP_TAC DIV_LT THEN
        UNDISCH_TAC `~(val(b:int64) + 7 < 2 EXP 64)` THEN
        UNDISCH_TAC `val(b:int64) < 2 EXP 64` THEN ARITH_TAC;
        ARITH_TAC];
      ALL_TAC] THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      concl th =
      `val(q:int64) = 8 * val(word_add b (word 7):int64) DIV 8`)) THEN
    SUBGOAL_THEN `~(q:int64 = b)` ASSUME_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(val(b:int64) + 7 < 2 EXP 64)` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `2 EXP 64 <= x` ASSUME_TAC THENL
     [EXPAND_TAC "x" THEN
      MP_TAC(SPECL [`2 EXP 64`; `val(b:int64) + 7`; `8`] DIV_MONO) THEN
      ANTS_TAC THENL
       [UNDISCH_TAC `~(val(b:int64) + 7 < 2 EXP 64)` THEN ARITH_TAC;
        ALL_TAC] THEN
      CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(x + val(s:int64) <= val(limit:int64))`
     (fun th -> REWRITE_TAC[th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `~(val(b:int64) <= 0)` (fun th -> REWRITE_TAC[th]) THENL
     [UNDISCH_TAC `~(val(b:int64) + 7 < 2 EXP 64)` THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `~((val(b:int64) + val(s:int64)) + 0 + 2 EXP 64 - val b <=
        val(limit:int64))`
     (fun th -> REWRITE_TAC[th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* J for the paths that get memory from sbrk. The header of a fresh chunk is *)
(* at or above the old break, past every chunk. Growing the last free chunk *)
(* z rewrites its header, and the chunks before it end at or below z. Then  *)
(* malloc cuts z off the list by clearing the next pointer of the chunk q    *)
(* before it, or free_list if z was the only free chunk.                     *)
(* ------------------------------------------------------------------------- *)

let NANO_FRESH_FRAME = prove
 (`!start (limit:int64) fl al ss b r hd (cont:int64#num->num).
   nano_inv start (fl,al,ss,b) /\ val b <= val r /\ val r + 8 <= val limit
   ==> !s s'. (listseg (read memory s) hd (word 0) fl /\
               ALL (\(a,k,n). read (memory :> bytes64 a) s = word k) al /\
               ALL (\x. read (memory :> bytes x) s = cont x)
                   (MAP (\(a,k,n). word_add a (word 8),n) al)) /\
              (!x. ALL (nonoverlapping (x,1)) [r,8]
                   ==> read (memory :> bytes8 x) s' =
                       read (memory :> bytes8 x) s)
              ==> (listseg (read memory s') hd (word 0) fl /\
                   ALL (\(a,k,n). read (memory :> bytes64 a) s' = word k) al /\
                   ALL (\x. read (memory :> bytes x) s' = cont x)
                       (MAP (\(a,k,n). word_add a (word 8),n) al))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NANO_INV_MEM) THEN
  MP_TAC(ISPEC `limit:int64` VAL_BOUND_64) THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`memory:(armstate,int64->byte)component`;
                   `[r:int64,8]`; `s:armstate`; `s':armstate`;
                   `hd:int64`; `word 0:int64`; `fl:(int64#num)list`]
           LISTSEG_OUTSIDE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY X_GEN_TAC [`a:int64`; `m:num`] THEN DISCH_TAC THEN
    NANO_FL_FACT_TAC `a:int64` `m:num` THEN OUTSIDE_TAC;
    NANO_AL_TAC `[r:int64,8]` [];
    NANO_AL_TAC `[r:int64,8]` []]);;

let NANO_MERGE_SIZE_FRAME = prove
 (`!start (limit:int64) l0 z mz al ss b hd (cont:int64#num->num).
   nano_inv start (APPEND l0 [z,mz],al,ss,b) /\ val b <= val limit
   ==> !s s'. (listseg (read memory s) hd z l0 /\
               read (memory :> bytes64 (word_add z (word 8))) s = word 0 /\
               ALL (\(a,k,n). read (memory :> bytes64 a) s = word k) al /\
               ALL (\x. read (memory :> bytes x) s = cont x)
                   (MAP (\(a,k,n). word_add a (word 8),n) al)) /\
              (!x. ALL (nonoverlapping (x,1)) [z,8]
                   ==> read (memory :> bytes8 x) s' =
                       read (memory :> bytes8 x) s)
              ==> (listseg (read memory s') hd z l0 /\
                   read (memory :> bytes64 (word_add z (word 8))) s' = word 0 /\
                   ALL (\(a,k,n). read (memory :> bytes64 a) s' = word k) al /\
                   ALL (\x. read (memory :> bytes x) s' = cont x)
                       (MAP (\(a,k,n). word_add a (word 8),n) al))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NANO_INV_MEM) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP NANO_INV_ORDER) THEN DISCH_TAC THEN
  NANO_FL_FACT_TAC `z:int64` `mz:num` THEN
  MP_TAC(ISPEC `limit:int64` VAL_BOUND_64) THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(word_add z (word 8):int64) = val z + 8` ASSUME_TAC THENL
   [MATCH_MP_TAC VAL_WORD_ADD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`memory:(armstate,int64->byte)component`;
                   `[z:int64,8]`; `s:armstate`; `s':armstate`;
                   `hd:int64`; `z:int64`; `l0:(int64#num)list`]
                  LISTSEG_OUTSIDE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY X_GEN_TAC [`c:int64`; `j:num`] THEN DISCH_TAC THEN
    NANO_FL_FACT_TAC `c:int64` `j:num` THEN
    SUBGOAL_THEN `val(c:int64) + j <= val(z:int64)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    OUTSIDE_TAC;
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th =
      `read (memory :> bytes64 (word_add z (word 8))) s = word 0`)) THEN
    MATCH_MP_TAC BYTES64_OUTSIDE_EQ THEN
    EXISTS_TAC `[z:int64,8]` THEN ASM_REWRITE_TAC[] THEN
    OUTSIDE_TAC;
    NANO_AL_TAC `[z:int64,8]` [`z:int64`,`mz:num`];
    NANO_AL_TAC `[z:int64,8]` [`z:int64`,`mz:num`]]);;

let NANO_MERGE_WALK_FRAME = prove
 (`!start (limit:int64) l1 q mq z mz kz al ss b hd (cont:int64#num->num).
   nano_inv start (APPEND l1 (CONS (q,mq) [z,mz]),al,ss,b) /\ val b <= val limit
   ==> !s s'. (listseg (read memory s) hd q l1 /\
               read (memory :> bytes64 q) s = word mq /\
               read (memory :> bytes64 z) s = word kz /\
               ALL (\(a,k,n). read (memory :> bytes64 a) s = word k) al /\
               ALL (\x. read (memory :> bytes x) s = cont x)
                   (MAP (\(a,k,n). word_add a (word 8),n) al)) /\
              (!x. ALL (nonoverlapping (x,1)) [word_add q (word 8),8]
                   ==> read (memory :> bytes8 x) s' =
                       read (memory :> bytes8 x) s)
              ==> (listseg (read memory s') hd q l1 /\
                   read (memory :> bytes64 q) s' = word mq /\
                   read (memory :> bytes64 z) s' = word kz /\
                   ALL (\(a,k,n). read (memory :> bytes64 a) s' = word k) al /\
                   ALL (\x. read (memory :> bytes x) s' = cont x)
                       (MAP (\(a,k,n). word_add a (word 8),n) al))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NANO_INV_MEM) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NANO_INV_ORDER) THEN
  REWRITE_TAC[MEM; PAIR_EQ] THEN STRIP_TAC THEN
  NANO_FL_FACT_TAC `q:int64` `mq:num` THEN
  NANO_FL_FACT_TAC `z:int64` `mz:num` THEN
  NANO_ORDER_FACT_TAC `z:int64` `mz:num` THEN
  MP_TAC(ISPEC `limit:int64` VAL_BOUND_64) THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(word_add q (word 8):int64) = val q + 8` ASSUME_TAC THENL
   [MATCH_MP_TAC VAL_WORD_ADD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`memory:(armstate,int64->byte)component`;
                   `[word_add q (word 8):int64,8]`; `s:armstate`; `s':armstate`;
                   `hd:int64`; `q:int64`; `l1:(int64#num)list`]
                  LISTSEG_OUTSIDE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY X_GEN_TAC [`c:int64`; `j:num`] THEN DISCH_TAC THEN
    NANO_FL_FACT_TAC `c:int64` `j:num` THEN
    SUBGOAL_THEN `val(c:int64) + j <= val(q:int64)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    OUTSIDE_TAC;
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `read (memory :> bytes64 q) s = word mq`)) THEN
    MATCH_MP_TAC BYTES64_OUTSIDE_EQ THEN
    EXISTS_TAC `[word_add q (word 8):int64,8]` THEN ASM_REWRITE_TAC[] THEN
    OUTSIDE_TAC;
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `read (memory :> bytes64 z) s = word kz`)) THEN
    MATCH_MP_TAC BYTES64_OUTSIDE_EQ THEN
    EXISTS_TAC `[word_add q (word 8):int64,8]` THEN ASM_REWRITE_TAC[] THEN
    OUTSIDE_TAC;
    NANO_AL_TAC `[word_add q (word 8):int64,8]` [`q:int64`,`mq:num`];
    NANO_AL_TAC `[word_add q (word 8):int64,8]` [`q:int64`,`mq:num`]]);;

let NANO_MERGE_SINGLE_FRAME = prove
 (`!start (limit:int64) fl al ss b fls z kz (cont:int64#num->num).
   nano_inv start (fl,al,ss,b) /\ val b <= val limit /\
   val start <= val z /\ val z + 8 <= val limit /\
   nonoverlapping (fls,8) (start,val limit - val start)
   ==> !s s'. (read (memory :> bytes64 z) s = word kz /\
               ALL (\(a,k,n). read (memory :> bytes64 a) s = word k) al /\
               ALL (\x. read (memory :> bytes x) s = cont x)
                   (MAP (\(a,k,n). word_add a (word 8),n) al)) /\
              (!x. ALL (nonoverlapping (x,1)) [fls,8]
                   ==> read (memory :> bytes8 x) s' =
                       read (memory :> bytes8 x) s)
              ==> (read (memory :> bytes64 z) s' = word kz /\
                   ALL (\(a,k,n). read (memory :> bytes64 a) s' = word k) al /\
                   ALL (\x. read (memory :> bytes x) s' = cont x)
                       (MAP (\(a,k,n). word_add a (word 8),n) al))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NANO_INV_MEM) THEN
  MP_TAC(ISPEC `limit:int64` VAL_BOUND_64) THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `read (memory :> bytes64 z) s = word kz`)) THEN
    MATCH_MP_TAC BYTES64_OUTSIDE_EQ THEN
    EXISTS_TAC `[fls:int64,8]` THEN ASM_REWRITE_TAC[] THEN
    OUTSIDE_TAC;
    NANO_AL_TAC `[fls:int64,8]` [];
    NANO_AL_TAC `[fls:int64,8]` []]);;

(*** cmn x0, #1 on a result that is not -1 ***)

let NANO_CMN1 = prove
 (`!r. r + 1 < 2 EXP 64 ==> ~(val(word_add (word r:int64) (word 1)) = 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(word_add (word r:int64) (word 1)) = r + 1`
   (fun th -> POP_ASSUM MP_TAC THEN REWRITE_TAC[th]) THENL
   [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC MOD_DOWN_CONV THEN
    MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[];
    ARITH_TAC]);;

(*** The window of _sbrk_r inside malloc's, and the order of the last two
 *** free chunks q and z, for the merge.
 ***)

let NANO_MALLOC_WINDOW_SBRK = prove
 (`!(stackpointer:int64) sk.
       contained (word_sub stackpointer (word sk),sk)
                 (word_sub stackpointer (word(sk + 32)),sk + 80)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONTAINED] THEN X_GEN_TAC `i:num` THEN
  DISCH_TAC THEN EXISTS_TAC `32 + i:num` THEN CONJ_TAC THENL
   [ASM_ARITH_TAC; REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE]);;

let NANO_MERGE_ORDER = prove
 (`!start l0 q mq a m al ss b.
     nano_inv start (APPEND (APPEND l0 [q,mq]) [a,m],al,ss,b)
     ==> val start <= val q /\ val q + mq <= val a /\ 16 <= mq /\
         ALL (\(c,j). ~(c = a)) (APPEND l0 [q,mq])`,
  let is_order th =
    let vs,bod = strip_forall(concl th) in
    length vs = 2 && is_imp bod &&
    rand bod = mk_binop `(<=):num->num->bool`
     (mk_binop `(+):num->num->num` (mk_comb(`val:int64->num`,el 0 vs))
               (el 1 vs))
     `val(a:int64)` in
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NANO_INV_MEM) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP NANO_INV_ORDER) THEN DISCH_TAC THEN
  NANO_FL_FACT_TAC `q:int64` `mq:num` THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_X_ASSUM(MP_TAC o SPECL [`q:int64`; `mq:num`] o check is_order) THEN
    REWRITE_TAC[MEM_APPEND; MEM];
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`c:int64`; `j:num`] THEN DISCH_TAC THEN
    NANO_FL_FACT_TAC `c:int64` `j:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`c:int64`; `j:num`] o check is_order) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `val(a:int64) + j <= val a` THEN UNDISCH_TAC `16 <= j` THEN
    ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The correctness theorem. Besides the contracts of the two PLT targets and *)
(* sbrk_model, the hypotheses are the int rem bound on the sbrk region (see  *)
(* the README), an sbrk region that does not start at address 0, the code    *)
(* and data (ea,el) of malloc's callees and the image, which (ea,el) pins    *)
(* down, and the disjointness of malloc's globals, errno, the sbrk region    *)
(* and the regions of _sbrk_r. malloc needs 80 bytes of stack beyond what    *)
(* _sbrk_r needs: its own 48-byte frame and the 32 bytes of sbrk_aligned.   *)
(* ------------------------------------------------------------------------- *)

let NANO_MALLOC_CORRECT_STMT =
 `!sf sea sel sev ef eea eel eev ea el ev sk sregions start limit brk_repr
   errno pc.
      sbrk_model sregions start limit brk_repr /\
      sbrk_contract sf sea sel sev sk sregions limit brk_repr /\
      errno_location_contract ef eea eel eev errno /\
      aligned 4096 (word pc:int64) /\
      ~(start = word 0) /\
      val limit - val start < 2 EXP 31 + 16 /\
      contained (word pc,nano_size) (ea,el) /\
      contained (word(pc + nano_got_sbrk_r),16) (ea,el) /\
      contained (sea,sel) (ea,el) /\
      contained (eea,eel) (ea,el) /\
      (!s. read (memory :> bytes(ea,el)) s = ev
           ==> aligned_bytes_loaded s (word pc) newlib_nano_mc /\
               read (memory :> bytes64(word(pc + nano_got_sbrk_r))) s = sf /\
               read (memory :> bytes64(word(pc + nano_got_errno_location))) s =
               ef /\
               read (memory :> bytes(sea,sel)) s = sev /\
               read (memory :> bytes(eea,eel)) s = eev) /\
      ALLPAIRS nonoverlapping
       [word(pc + nano_free_list),8; word(pc + nano_sbrk_start),8]
       [errno,4; start,val limit - val start] /\
      nonoverlapping (errno,4) (start,val limit - val start) /\
      ALLPAIRS nonoverlapping
       [word(pc + nano_free_list),8; word(pc + nano_sbrk_start),8; errno,4]
       sregions
      ==> malloc_contract (word(pc + nano_fn_malloc)) ea el ev (sk + 80)
           (nano_regions (word(pc + nano_free_list))
                         (word(pc + nano_sbrk_start)) errno sregions
                         start limit)
           (nano_repr (word(pc + nano_free_list)) (word(pc + nano_sbrk_start))
                      start brk_repr)
           nano_live (nano_alloc limit)`;;

(*** Unfolding the contract. The hypotheses of NANO_SBRK_ALIGNED_CORRECT
 *** that do not depend on the call are discharged at once, giving
 *** H_SBRK_ALIGNED. The frame is F0 ,, regions as regions_call.ml wants it,
 *** with the stack window split into malloc's frame, the window of
 *** sbrk_aligned and the window of _sbrk_r.
 ***)

let NANO_MALLOC_SETUP_TAC =
  MAP_EVERY X_GEN_TAC
   [`sf:int64`; `sea:int64`; `sel:num`; `sev:num`; `ef:int64`; `eea:int64`;
    `eel:num`; `eev:num`; `ea:int64`; `el:num`; `ev:num`; `sk:num`;
    `sregions:(int64#num)list`; `start:int64`; `limit:int64`;
    `brk_repr:int64->armstate->bool`; `errno:int64`; `pc:num`] THEN
  REWRITE_TAC[malloc_contract; FORALL_PAIR_THM; nano_regions; MAP_APPEND;
              MAYCHANGE_APPEND; MAP] THEN
  REWRITE_TAC[ALLPAIRS; ALL; ALL_APPEND; C_ARGUMENTS; C_RETURN] THEN
  REWRITE_TAC[SPECL [`pc:num`; `nano_got_sbrk_r:num`] WORD_ADD;
              SPECL [`pc:num`; `nano_got_errno_location:num`] WORD_ADD;
              SPECL [`pc:num`; `nano_sbrk_start:num`] WORD_ADD;
              SPECL [`pc:num`; `nano_free_list:num`] WORD_ADD] THEN
  DISCH_THEN(fun th ->
    let model = CONJUNCT1 th and contract = CONJUNCT1(CONJUNCT2 th)
    and al4096 = CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2 th))) in
    LABEL_TAC "H_SBRK_ALIGNED"
     (REWRITE_RULE[model; contract; al4096;
                   SPECL [`pc:num`; `nano_got_sbrk_r:num`] WORD_ADD;
                   SPECL [`pc:num`; `nano_sbrk_start:num`] WORD_ADD]
       (SPECL [`sf:int64`; `sea:int64`; `sel:num`; `sev:num`; `sk:num`;
               `sregions:(int64#num)list`; `start:int64`; `limit:int64`;
               `brk_repr:int64->armstate->bool`; `pc:num`]
              NANO_SBRK_ALIGNED_CORRECT)) THEN
    MP_TAC th) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o REWRITE_RULE[sbrk_model])
   (CONJUNCTS_THEN2 (LABEL_TAC "H_SBRK" o REWRITE_RULE[sbrk_contract])
     (CONJUNCTS_THEN2
       (LABEL_TAC "H_ERRNO" o REWRITE_RULE[errno_location_contract])
       (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "H_BRK_BOUND") (LABEL_TAC "H_BRK_FRAME")))) THEN
  MAP_EVERY X_GEN_TAC
   [`fl:(int64#num)list`; `al:(int64#num#num)list`; `ss:int64`; `b:int64`;
    `n:int64`; `cont:int64#num->num`] THEN
  WORD_FORALL_OFFSET_TAC 48 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[WORD_RULE
   `word_sub (word_add x (word 48)) (word (sk + 80)):int64 =
    word_sub x (word(sk + 32))`] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN DISCH_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (can (term_match []
      `aligned 16 (word_add x (word 48):int64)`) o concl)) THEN
    MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
    MATCH_MP_TAC(CONJUNCT2 ALIGNED_WORD_ADD_EQ) THEN
    REWRITE_TAC[aligned; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC DIVIDES_CONV)) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
  EXISTS_TAC
   `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
    MAYCHANGE [memory :> bytes(stackpointer:int64,48);
               memory :> bytes(word_sub stackpointer (word(sk + 32)),sk + 32);
               memory :> bytes(word_sub stackpointer (word sk),sk)] ,,
    MAYCHANGE [memory :> bytes (word_add (word pc) (word 131096),8);
               memory :> bytes (word_add (word pc) (word 131088),8);
               memory :> bytes (errno,4);
               memory :> bytes (start,val(limit:int64) - val start)] ,,
    MAYCHANGE (MAP (\r. memory :> bytes r) (sregions:(int64#num)list))` THEN
  CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC) THEN
    (MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
     MATCH_ACCEPT_TAC NANO_MALLOC_WINDOW);
    ALL_TAC] THEN
  REGIONS_EXISTING_PRESERVED_TAC `SP` THEN
  REGIONS_PRESERVED_TAC "x19_init" `X19` THEN
  REGIONS_PRESERVED_TAC "x20_init" `X20` THEN
  REGIONS_PRESERVED_TAC "x21_init" `X21` THEN
  REGIONS_PRESERVED_TAC "x22_init" `X22` THEN
  REGIONS_PRESERVED_TAC "x29_init" `X29` THEN
  CONV_TAC(RAND_CONV
   (REWRITE_CONV[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THENC
    REGIONS_FRAME_NORM_CONV));;

(*** The disjointness facts the simulation needs, from the containment of
 *** the image, the GOT and the callees' code in (ea,el).
 ***)

let NANO_DERIVE_DISJ_TAC =
  let inner = [`word pc:int64,1724`;
               `word_add (word pc) (word 131072):int64,16`;
               `sea:int64,sel:num`; `eea:int64,eel:num`]
  and outer = [`word_sub stackpointer (word(sk + 32)):int64,sk + 80`;
               `word_add (word pc) (word 131096):int64,8`;
               `word_add (word pc) (word 131088):int64,8`;
               `errno:int64,4`;
               `start:int64,val(limit:int64) - val start`] in
  let mk_no x y =
    list_mk_comb(`nonoverlapping:int64#num->int64#num->bool`,[x;y]) in
  let tac1 y x =
    SUBGOAL_THEN (mk_no y x) ASSUME_TAC THENL
     [MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
      MAP_EVERY EXISTS_TAC
       [fst(dest_pair y); snd(dest_pair y); `ea:int64`; `el:num`] THEN
      REPEAT CONJ_TAC THENL
       [ASM_MESON_TAC[NONOVERLAPPING_SYM];
        REWRITE_TAC[contained; CONTAINED_MODULO_REFL; LE_REFL];
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC]
  and tac2 x =
    SUBGOAL_THEN
     (list_mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
       [mk_comb(`nonoverlapping:int64#num->int64#num->bool`,x);
        `sregions:(int64#num)list`]))
     ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o check (fun th ->
        concl th = `ALL (nonoverlapping (ea:int64,el:num)) sregions`)) THEN
      MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
      MAP_EVERY X_GEN_TAC [`r1:int64`; `r2:num`] THEN DISCH_TAC THEN
      MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
      MAP_EVERY EXISTS_TAC [`ea:int64`; `el:num`; `r1:int64`; `r2:num`] THEN
      ASM_REWRITE_TAC[contained; CONTAINED_MODULO_REFL; LE_REFL] THEN
      ASM_REWRITE_TAC[GSYM contained];
      ALL_TAC] in
  MAP_EVERY (fun y -> MAP_EVERY (tac1 y) inner) outer THEN
  MAP_EVERY tac2 inner;;


(*** The start state: (ea,el) gives the code and the GOT, nano_repr gives
 *** the abstract state, and the heap ghost heap0 = the bytes of the sbrk
 *** region gives the free list, the headers and the live blocks in any
 *** later state where the sbrk region is unchanged (H_HEAP).
 ***)

let NANO_MALLOC_INIT_TAC =
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(fun th ->
    let c = concl th in
    if is_forall c && can (find_term ((=) `ev:num`)) c
    then MP_TAC(SPEC `s0:armstate` th) else NO_TAC) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (can (term_match [] `nano_repr a b c d h s`) o
    concl)) THEN
  REWRITE_TAC[nano_repr] THEN STRIP_TAC THEN
  ABBREV_TAC
   `hd = read (memory :> bytes64(word_add (word pc) (word 131096))) s0` THEN
  ABBREV_TAC
   `heap0 = read (memory :> bytes(start,val(limit:int64) - val start)) s0` THEN
  USE_THEN "H_BRK_BOUND" (fun th ->
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th o check (fun th ->
      can (term_match [] `brk_repr (b:int64) (s0:armstate)`) (concl th)))) THEN
  MP_TAC(ISPECL
   [`start:int64`; `limit:int64`; `fl:(int64#num)list`;
    `al:(int64#num#num)list`; `ss:int64`; `b:int64`; `hd:int64`;
    `cont:int64#num->num`; `s0:armstate`] NANO_HEAP_FRAME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "H_HEAP");;

(*** Helpers for the main proof. NANO_ASM_REWRITE_WITH_TAC tm rewrites the
 *** other assumptions with the assumption tm. NANO_HEAP_AT_TAC s gets the
 *** facts of H_HEAP at state s, and NANO_LIVE_MAP_TAC s the live blocks at
 *** s in the form of the J predicates. NANO_SIDE_W_TAC proves the side
 *** conditions of a tail lemma, using the frame lemma for J with the given
 *** witnesses for its other variables (by default, the variables of the
 *** same name).
 ***)

let NANO_ASM_REWRITE_WITH_TAC tm =
  FIRST_ASSUM(fun th ->
    if concl th = tm then
      RULE_ASSUM_TAC(fun th' ->
        if concl th' = tm then th' else REWRITE_RULE[th] th')
    else NO_TAC);;

let NANO_HEAP_AT_TAC s =
  let gtm = subst [mk_var(s,`:armstate`),`s:armstate`]
    `read (memory :> bytes(start:int64,val(limit:int64) - val start)) s =
     heap0` in
  USE_THEN "H_HEAP" (fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th o
    check (fun th -> concl th = gtm)));;

let NANO_LIVE_MAP_TAC s =
  let sv = mk_var(s,`:armstate`) in
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[nano_live] o check (fun th ->
    vfree_in sv (concl th) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "nano_live"))
        (concl th)));;

let NANO_SIDE_W_TAC frameth (wits:(string*term)list) =
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC;
         MATCH_MP_TAC frameth THEN
         W(fun (_,w) -> MAP_EVERY (fun v ->
           EXISTS_TAC (try assoc (fst(dest_var v)) wits with Failure _ -> v))
           (fst(strip_exists w))) THEN
         ASM_REWRITE_TAC[]];;

let NANO_SIDE_TAC frameth = NANO_SIDE_W_TAC frameth [];;

let NANO_EPILOGUE_AT_TAC eth ctm anttac s =
  MP_TAC(SPECL [`pc:num`; ctm; `stackpointer:int64`; `x19_init:int64`;
                `x20_init:int64`; `x21_init:int64`; `x22_init:int64`;
                `x29_init:int64`; `returnaddress:int64`] eth) THEN
  ANTS_TAC THENL [anttac; ALL_TAC] THEN
  REWRITE_TAC[SOME_FLAGS] THEN ARM_BIGSTEP_TAC NEWLIB_NANO_EXEC s;;

let NANO_EPI_ANTS_TAC =
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(ISPEC `limit:int64` VAL_BOUND_64) THEN
    MAP_EVERY UNDISCH_TAC
     [`val(c:int64) + j <= val(b:int64)`; `val(b:int64) <= val(limit:int64)`;
      `16 <= j`] THEN
    ARITH_TAC;
    FIRST_ASSUM ACCEPT_TAC];;

let NANO_SMALL_TAC =
  FIRST_ASSUM(MP_TAC o check (fun th -> match concl th with
      Comb(Comb(Const("ALL",_),Abs(_,Comb(Const("~",_),_))),_) -> true
    | _ -> false)) THEN
  MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[NOT_LE];;

(*** The end of malloc: given the equation for nano_alloc as an assumption,
 *** the invariant of the new state, the frame and the parts of nano_repr,
 *** with brk_repr carried over from the last call of _sbrk_r.
 ***)

let NANO_FINISH_GEN_TAC fl p fl' al' ss' b' =
  MP_TAC(ISPECL [`start:int64`; `limit:int64`; fl; `al:(int64#num#num)list`;
                 `ss:int64`; `b:int64`; `val(n:int64)`; p; fl'; al'; ss'; b']
         NANO_INV_ALLOC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REGIONS_FINAL_STATE_TAC THEN
  REWRITE_TAC[nano_repr; nano_live; ALL] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN ASM_REWRITE_TAC[LISTSEG_NIL] THEN
  USE_THEN "H_BRK_FRAME" (fun fth -> ABSTRACT_TRANSFER_TAC [fth]);;

let NANO_FINISH_TAC fl fl' al' =
  NANO_FINISH_GEN_TAC fl `word_add c (word 8):int64` fl' al'
                      `ss:int64` `b:int64`;;

let NANO_FIT_EQ_TAC tm l1 =
  SUBGOAL_THEN tm ASSUME_TAC THENL
   [MP_TAC(ISPECL [`limit:int64`; l1; `c:int64`; `j:num`; `l2:(int64#num)list`;
                   `al:(int64#num#num)list`; `ss:int64`; `b:int64`;
                   `val(n:int64)`; `k:num`] NANO_ALLOC_FIT) THEN
    REWRITE_TAC[GSYM APPEND_ASSOC; APPEND] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ALL] THEN NANO_SMALL_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[ARITH_RULE `16 <= j - k <=> ~(j - k < 16)`];
    ALL_TAC];;

(*** The chunks before the fit: none, or l1' and then (p,mp) ***)

let NANO_L1_NIL_TAC =
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `l1:(int64#num)list = []`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[APPEND; LENGTH; ARITH_RULE `0 - 1 = 0`;
                              LISTSEG_PTR_CLAUSES; ADD_CLAUSES]) THEN
  REWRITE_TAC[APPEND];;

let NANO_L1_SNOC_TAC =
  SUBGOAL_THEN `?l1' p mp. l1 = APPEND l1' [p:int64,mp:num]`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXISTS_TAC
      [`BUTLAST(l1:(int64#num)list)`; `FST(LAST(l1:(int64#num)list))`;
                          `SND(LAST(l1:(int64#num)list))`] THEN
    ASM_SIMP_TAC[PAIR; APPEND_BUTLAST_LAST];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `l1:(int64#num)list`)) THEN
  SUBGOAL_THEN
   `listseg_ptr (APPEND (APPEND l1' [p,mp]) (CONS (c,j) l2)) (word 0)
      (LENGTH (APPEND l1' [p:int64,mp:num]) - 1) = p`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`APPEND l1' [p:int64,mp:num]`; `CONS (c:int64,j:num) l2`;
                   `word 0:int64`] LISTSEG_PTR_APPEND_LAST) THEN
    REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL; LAST_APPEND; LAST];
    ALL_TAC] THEN
  NANO_ASM_REWRITE_WITH_TAC
   `listseg_ptr (APPEND (APPEND l1' [p,mp]) (CONS (c,j) l2)) (word 0)
      (LENGTH (APPEND l1' [p:int64,mp:num]) - 1) = p` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM APPEND_ASSOC; APPEND]) THEN
  REWRITE_TAC[GSYM APPEND_ASSOC; APPEND] THEN
  SUBGOAL_THEN `listseg (read memory s27) hd p l1' /\
                read (memory :> bytes64 p) s27 = word mp /\
                listseg (read memory s27) cnext (word 0) l2 /\ ~(p = word 0)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `listseg (read memory s27) hd (word 0)
                   (APPEND l1' (CONS (p,mp) (CONS (c,j) l2)))` THEN
    REWRITE_TAC[LISTSEG_APPEND_CONS; LISTSEG_CONS] THEN STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
    REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th =
      `read (bytes64 (word_add c (word 8))) (read memory s27) = cnext`))
      THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `val (read (bytes64 p) (read memory s27)) = mp`)) THEN
    ASM_REWRITE_TAC[WORD_VAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `val(start:int64) <= val(p:int64) /\ val p + mp <= val(c:int64) /\
    16 <= mp /\ val c + j <= val(limit:int64)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP NANO_INV_MEM o check (fun th ->
      can (term_match [] `nano_inv start x`) (concl th))) THEN
    DISCH_THEN(MP_TAC o SPECL [`p:int64`; `mp:num`]) THEN
    REWRITE_TAC[MEM_APPEND; MEM] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o MATCH_MP NANO_INV_ORDER o check (fun th ->
      can (term_match [] `nano_inv start x`) (concl th))) THEN
    DISCH_THEN(MP_TAC o SPECL [`c:int64`; `j:num`]) THEN
    REWRITE_TAC[MEM] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`val(c:int64) + j <= val(b:int64)`;
      `val(b:int64) <= val(limit:int64)`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  NANO_LIVE_MAP_TAC "s27";;

(*** The J predicates of the tail lemmas ***)

let whole_mid_j = `\s:armstate. listseg (read memory s) hd p l1' /\
               read (memory :> bytes64 p) s = word mp /\
               read (memory :> bytes64 c) s = word j /\
               listseg (read memory s) cnext (word 0) l2 /\
               ALL (\(a,k,n). read (memory :> bytes64 a) s = word k) al /\
               ALL (\x. read (memory :> bytes x) s = cont x)
                   (MAP (\(a,k,n). word_add a (word 8),n) al)`;;

let split_head_j = `\s:armstate. listseg (read memory s) cnext (word 0) l2 /\
               ALL (\(a,k,n). read (memory :> bytes64 a) s = word k) al /\
               ALL (\x. read (memory :> bytes x) s = cont x)
                   (MAP (\(a,k,n). word_add a (word 8),n) al)`;;

let split_mid_j = `\s:armstate. listseg (read memory s) hd p l1' /\
               read (memory :> bytes64 p) s = word mp /\
               listseg (read memory s) cnext (word 0) l2 /\
               ALL (\(a,k,n). read (memory :> bytes64 a) s = word k) al /\
               ALL (\x. read (memory :> bytes x) s = cont x)
                   (MAP (\(a,k,n). word_add a (word 8),n) al)`;;

let fresh_j = `\s:armstate. listseg (read memory s) hd (word 0) fl /\
               ALL (\(a,k,n). read (memory :> bytes64 a) s = word k) al /\
               ALL (\x. read (memory :> bytes x) s = cont x)
                   (MAP (\(a,k,n). word_add a (word 8),n) al)`;;

let merge_size_j = `\s:armstate. listseg (read memory s) hd a l0 /\
               read (memory :> bytes64 (word_add a (word 8))) s = word 0 /\
               ALL (\(a,k,n). read (memory :> bytes64 a) s = word k) al /\
               ALL (\x. read (memory :> bytes x) s = cont x)
                   (MAP (\(a,k,n). word_add a (word 8),n) al)`;;

let merge_single_j = `\s:armstate. read (memory :> bytes64 a) s = word k /\
               ALL (\(a,k,n). read (memory :> bytes64 a) s = word k) al /\
               ALL (\x. read (memory :> bytes x) s = cont x)
                   (MAP (\(a,k,n). word_add a (word 8),n) al)`;;

let merge_walk_j = `\s:armstate. listseg (read memory s) hd q l0' /\
               read (memory :> bytes64 q) s = word mq /\
               read (memory :> bytes64 a) s = word k /\
               ALL (\(a,k,n). read (memory :> bytes64 a) s = word k) al /\
               ALL (\x. read (memory :> bytes x) s = cont x)
                   (MAP (\(a,k,n). word_add a (word 8),n) al)`;;

(*** First fit at chunk c: the whole chunk or a split, at the head of the
 *** list or after p.
 ***)

let NANO_WHOLE_HEAD_TAC =
  NANO_L1_NIL_TAC THEN
  MP_TAC(BETA_RULE(SPECL [`pc:num`; `c:int64`; `cnext:int64`; `\s:armstate. T`]
                         NANO_MALLOC_WHOLE_HEAD)) THEN
  REWRITE_TAC[SOME_FLAGS] THEN ARM_BIGSTEP_TAC NEWLIB_NANO_EXEC "s28" THEN
  NANO_EPILOGUE_AT_TAC NANO_MALLOC_EPILOGUE `c:int64` NANO_EPI_ANTS_TAC
    "s29" THEN
  NANO_HEAP_AT_TAC "s29" THEN
  SUBGOAL_THEN `listseg (read memory s29) cnext (word 0) l2 /\
                read (memory :> bytes64 c) s29 = word j`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `listseg_ptr (CONS (c,j) l2) (word 0) 1 = cnext` THEN
    REWRITE_TAC[ONE; LISTSEG_PTR_CLAUSES] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `listseg (read memory s29) hd (word 0) (CONS (c,j) l2)` THEN
    REWRITE_TAC[LISTSEG_CONS; READ_COMPONENT_COMPOSE] THEN STRIP_TAC THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP LISTSEG_HEAD) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `val(read (bytes64 c) (read memory s29)) = j`)) THEN
    REWRITE_TAC[WORD_VAL];
    ALL_TAC] THEN
  NANO_FIT_EQ_TAC
   `nano_alloc limit (CONS (c,j) l2,al,ss,b) (val(n:int64)) =
    word_add c (word 8),(l2,CONS (c,j,val n) al,ss,b)` `[]:(int64#num)list` THEN
  NANO_FINISH_TAC `CONS (c:int64,j:num) l2` `l2:(int64#num)list`
                  `CONS (c:int64,j:num,val(n:int64)) al`;;

let NANO_WHOLE_MID_TAC =
  NANO_L1_SNOC_TAC THEN
  SUBGOAL_THEN `val(c:int64) + 16 <= val(limit:int64)` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
      [`val(c:int64) + j <= val(limit:int64)`; `16 <= j`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(SPECL [`pc:num`; `start:int64`; `limit:int64`; `c:int64`;
                          `p:int64`; `mp:num`; `cnext:int64`; whole_mid_j]
                         NANO_MALLOC_WHOLE_MID)) THEN
  ANTS_TAC THENL [NANO_SIDE_TAC NANO_WHOLE_MID_FRAME; ALL_TAC] THEN
  REWRITE_TAC[SOME_FLAGS] THEN ARM_BIGSTEP_TAC NEWLIB_NANO_EXEC "s28" THEN
  NANO_EPILOGUE_AT_TAC NANO_MALLOC_EPILOGUE `c:int64` NANO_EPI_ANTS_TAC
    "s29" THEN
  SUBGOAL_THEN
   `listseg (read memory s29) hd (word 0) (APPEND l1' (CONS (p,mp) l2))`
  ASSUME_TAC THENL
   [REWRITE_TAC[LISTSEG_APPEND_CONS; LISTSEG_CONS] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
    REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
    MP_TAC(ISPEC `c:int64` VAL_BOUND_64) THEN
    UNDISCH_TAC `val(p:int64) + mp <= val(c:int64)` THEN ARITH_TAC;
    ALL_TAC] THEN
  NANO_FIT_EQ_TAC
   `nano_alloc limit (APPEND l1' (CONS (p,mp) (CONS (c,j) l2)),al,ss,b)
               (val(n:int64)) =
    word_add c (word 8),(APPEND l1' (CONS (p,mp) l2),CONS (c,j,val n) al,ss,b)`
   `APPEND l1' [p:int64,mp:num]` THEN
  NANO_FINISH_TAC `APPEND l1' (CONS (p:int64,mp:num) (CONS (c:int64,j:num) l2))`
                  `APPEND l1' (CONS (p:int64,mp:num) l2)`
                  `CONS (c:int64,j:num,val(n:int64)) al`;;

let NANO_SPLIT_HEAD_TAC =
  NANO_L1_NIL_TAC THEN
  SUBGOAL_THEN `listseg (read memory s27) cnext (word 0) l2` ASSUME_TAC THENL
   [UNDISCH_TAC `listseg (read memory s27) hd (word 0) (CONS (c,j) l2)` THEN
    REWRITE_TAC[LISTSEG_CONS; READ_COMPONENT_COMPOSE] THEN STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th =
      `read (bytes64 (word_add c (word 8))) (read memory s27) = cnext`))
      THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  NANO_LIVE_MAP_TAC "s27" THEN
  SUBGOAL_THEN
   `val(c:int64) + j <= val(limit:int64) /\ k + 16 <= j /\ j - k < 2 EXP 31`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`val(c:int64) + j <= val(b:int64)`; `val(b:int64) <= val(limit:int64)`;
      `~(j - k < 16)`; `k <= j`; `j < k + 2 EXP 31`] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(SPECL [`pc:num`; `start:int64`; `limit:int64`; `c:int64`;
                          `j:num`;
                          `k:num`; `cnext:int64`; split_head_j]
                         NANO_MALLOC_SPLIT_HEAD)) THEN
  ANTS_TAC THENL [NANO_SIDE_TAC NANO_SPLIT_HEAD_FRAME; ALL_TAC] THEN
  REWRITE_TAC[SOME_FLAGS] THEN ARM_BIGSTEP_TAC NEWLIB_NANO_EXEC "s28" THEN
  NANO_EPILOGUE_AT_TAC NANO_MALLOC_EPILOGUE `c:int64` NANO_EPI_ANTS_TAC
    "s29" THEN
  SUBGOAL_THEN `listseg (read memory s29) (word_add c (word k)) (word 0)
                  (CONS (word_add c (word k),j - k) l2)` ASSUME_TAC THENL
   [REWRITE_TAC[LISTSEG_CONS; READ_COMPONENT_COMPOSE] THEN
    REWRITE_TAC[WORD_RULE
     `word_add (word_add c (word k)) (word 8):int64 =
      word_add c (word(k + 8))`] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `limit:int64` VAL_BOUND_64) THEN DISCH_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM VAL_EQ_0] THEN
      SUBGOAL_THEN `val(word_add c (word k):int64) = val c + k` SUBST1_TAC THENL
       [MATCH_MP_TAC VAL_WORD_ADD_LT THEN
        MAP_EVERY UNDISCH_TAC
         [`val(c:int64) + j <= val(limit:int64)`; `val(limit:int64) < 2 EXP 64`;
          `k + 16 <= j`] THEN ARITH_TAC;
        UNDISCH_TAC `16 <= k` THEN ARITH_TAC];
      MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
      UNDISCH_TAC `j - k < 2 EXP 31` THEN ARITH_TAC];
    ALL_TAC] THEN
  NANO_FIT_EQ_TAC
   `nano_alloc limit (CONS (c,j) l2,al,ss,b) (val(n:int64)) =
    word_add c (word 8),
    (CONS (word_add c (word k),j - k) l2,CONS (c,k,val n) al,ss,b)`
   `[]:(int64#num)list` THEN
  NANO_FINISH_TAC `CONS (c:int64,j:num) l2`
                  `CONS (word_add c (word k):int64,j - k) l2`
                  `CONS (c:int64,k:num,val(n:int64)) al`;;

let NANO_SPLIT_MID_TAC =
  NANO_L1_SNOC_TAC THEN
  SUBGOAL_THEN `k + 16 <= j /\ j - k < 2 EXP 31` STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`~(j - k < 16)`; `k <= j`; `j < k + 2 EXP 31`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(SPECL [`pc:num`; `start:int64`; `limit:int64`; `c:int64`;
                          `j:num`;
                          `k:num`; `p:int64`; `mp:num`; `cnext:int64`;
                          split_mid_j]
                         NANO_MALLOC_SPLIT_MID)) THEN
  ANTS_TAC THENL [NANO_SIDE_TAC NANO_SPLIT_MID_FRAME; ALL_TAC] THEN
  REWRITE_TAC[SOME_FLAGS] THEN ARM_BIGSTEP_TAC NEWLIB_NANO_EXEC "s28" THEN
  NANO_EPILOGUE_AT_TAC NANO_MALLOC_EPILOGUE_SPLIT `c:int64` NANO_EPI_ANTS_TAC
    "s29" THEN
  SUBGOAL_THEN `listseg (read memory s29) hd (word 0)
                  (APPEND l1' (CONS (p,mp)
                          (CONS (word_add c (word k),j - k) l2)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[LISTSEG_APPEND_CONS; LISTSEG_CONS; READ_COMPONENT_COMPOSE] THEN
    REWRITE_TAC[WORD_RULE
     `word_add (word_add c (word k)) (word 8):int64 =
      word_add c (word(k + 8))`] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `limit:int64` VAL_BOUND_64) THEN DISCH_TAC THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
      MAP_EVERY UNDISCH_TAC
       [`val(p:int64) + mp <= val(c:int64)`;
        `val(c:int64) + j <= val(limit:int64)`;
        `val(limit:int64) < 2 EXP 64`] THEN ARITH_TAC;
      REWRITE_TAC[GSYM VAL_EQ_0] THEN
      SUBGOAL_THEN `val(word_add c (word k):int64) = val c + k` SUBST1_TAC THENL
       [MATCH_MP_TAC VAL_WORD_ADD_LT THEN
        MAP_EVERY UNDISCH_TAC
         [`val(c:int64) + j <= val(limit:int64)`; `val(limit:int64) < 2 EXP 64`;
          `k + 16 <= j`] THEN ARITH_TAC;
        UNDISCH_TAC `16 <= k` THEN ARITH_TAC];
      MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
      UNDISCH_TAC `j - k < 2 EXP 31` THEN ARITH_TAC];
    ALL_TAC] THEN
  NANO_FIT_EQ_TAC
   `nano_alloc limit (APPEND l1' (CONS (p,mp) (CONS (c,j) l2)),al,ss,b)
               (val(n:int64)) =
    word_add c (word 8),
    (APPEND l1' (CONS (p,mp) (CONS (word_add c (word k),j - k) l2)),
     CONS (c,k,val n) al,ss,b)`
   `APPEND l1' [p:int64,mp:num]` THEN
  NANO_FINISH_TAC
   `APPEND l1' (CONS (p:int64,mp:num) (CONS (c:int64,j:num) l2))`
   `APPEND l1' (CONS (p:int64,mp:num)
            (CONS (word_add c (word k):int64,j - k) l2))`
   `CONS (c:int64,k:num,val(n:int64)) al`;;

(*** The first-fit loop: it skips the chunks l1, which are too small, and
 *** stops at (c,j). The 32-bit remainder is the exact j - k by NANO_REM32,
 *** so the loop takes the whole chunk if it is under MALLOC_MINCHUNK and
 *** splits it otherwise.
 ***)

let NANO_FIT_TAC =
  FIRST_X_ASSUM(MP_TAC o MATCH_MP EX_SPLIT_FIRST o check (fun th ->
    can (term_match [] `EX (P:int64#num->bool) fl`) (concl th))) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `l1:(int64#num)list` THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`c:int64`; `j:num`; `l2:(int64#num)list`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN `LENGTH(l1:(int64#num)list) < LENGTH(fl:(int64#num)list) /\
                (!i. i < LENGTH l1 ==> SND(EL i fl) < k) /\ k < 2 EXP 31`
   (fun th -> MP_TAC(SPECL [`pc:num`; `hd:int64`]
                           (MATCH_MP NANO_MALLOC_WALK th))) THENL
   [ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH] THEN REPEAT CONJ_TAC THENL
     [ARITH_TAC;
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[EL_APPEND] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o REWRITE_RULE[GSYM ALL_EL] o
        check (fun th ->
        can (term_match [] `ALL P (l1:(int64#num)list)`) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      SPEC_TAC(`EL i (l1:(int64#num)list)`,`x:int64#num`) THEN
      REWRITE_TAC[FORALL_PAIR_THM; NOT_LE];
      UNDISCH_TAC `~(2 EXP 31 <= k)` THEN ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[SOME_FLAGS] THEN ARM_BIGSTEP_TAC NEWLIB_NANO_EXEC "s22" THEN
  SUBGOAL_THEN `LENGTH(l1:(int64#num)list) < LENGTH(fl:(int64#num)list) /\
                listseg_ptr fl (word 0) (LENGTH(l1:(int64#num)list)) = c /\
                EL (LENGTH l1) fl = (c:int64,j:num) /\ MEM (c,j) fl`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH; LISTSEG_PTR_APPEND_CONS; EL_APPEND;
                    LT_REFL; SUB_REFL; EL; HD; MEM_APPEND; MEM] THEN ARITH_TAC;
    ALL_TAC] THEN
  LISTSEG_STEP_TAC `LENGTH(l1:(int64#num)list)` THEN
  NANO_ASM_REWRITE_WITH_TAC
   `listseg_ptr fl (word 0) (LENGTH(l1:(int64#num)list)) = c` THEN
  NANO_ASM_REWRITE_WITH_TAC
   `EL (LENGTH(l1:(int64#num)list)) fl = (c:int64,j:num)` THEN
  FIRST_ASSUM(fun th ->
    if can (term_match [] `nano_inv start (fl,al,ss,b)`) (concl th)
                        then STRIP_ASSUME_TAC(MATCH_MP NANO_INV_MEM th)
                        else NO_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`c:int64`; `j:num`] o check (fun th ->
    is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
    can (find_term ((=) `fl:(int64#num)list`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `16 <= k /\ j < k + 2 EXP 31 /\ k < 2 EXP 31`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN
    UNDISCH_TAC `val(limit:int64) - val(start:int64) < 2 EXP 31 + 16` THEN
    UNDISCH_TAC `val(c:int64) + j <= val(b:int64)` THEN
    UNDISCH_TAC `val(b:int64) <= val(limit:int64)` THEN
    UNDISCH_TAC `val(start:int64) <= val(c:int64)` THEN
    UNDISCH_TAC `~(2 EXP 31 <= k)` THEN EXPAND_TAC "k" THEN ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `cnext = listseg_ptr fl (word 0) (LENGTH(l1:(int64#num)list) + 1)` THEN
  ARM_STEPS_TAC NEWLIB_NANO_EXEC (23--24) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `fl:(int64#num)list`)) THEN
  MP_TAC(SPECL [`j:num`; `k:num`] NANO_REM32) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPECL [`j:num`; `k:num`] NANO_REM32_WORD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `~(j < k)` ASSUME_TAC THENL
   [UNDISCH_TAC `k <= j` THEN ARITH_TAC; ALL_TAC] THEN
  RULE_ASSUM_TAC(fun th -> if vfree_in `s24:armstate` (concl th) then
    REWRITE_RULE
     [ASSUME `ival(word_sub (word_zx (word j:int64))
                        (word_zx (word k:int64)):int32) =
              &j - &k`;
      ASSUME `word_zx (word_sub (word_zx (word j:int64))
                                (word_zx (word k:int64)):int32):int64 =
              word(j - k)`;
      INT_ARITH `!x y:int. x - y < &0 <=> x < y`; INT_OF_NUM_LT;
      ASSUME `~(j < k)`] th
    else th) THEN
  ARM_STEPS_TAC NEWLIB_NANO_EXEC (25--27) THEN
  SUBGOAL_THEN `j - k < 2 EXP 31`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP NANO_LE15 th])) THENL
   [UNDISCH_TAC `j < k + 2 EXP 31` THEN ARITH_TAC; ALL_TAC] THEN
  DISCARD_FLAGS_TAC THEN CASE_SPLIT_TAC `j - k < 16` THENL
   [ASM_CASES_TAC `l1:(int64#num)list = []` THENL
     [NANO_WHOLE_HEAD_TAC; NANO_WHOLE_MID_TAC];
    ASM_CASES_TAC `l1:(int64#num)list = []` THENL
     [NANO_SPLIT_HEAD_TAC; NANO_SPLIT_MID_TAC]];;

(*** Facts about k for the paths through sbrk_aligned ***)

let NANO_K_FACTS_TAC =
  SUBGOAL_THEN `16 <= k /\ 8 divides k /\ val(n:int64) + 8 <= k`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `MAX (8 * (val(n:int64) + 7) DIV 8 + 8) 16 = k`)) THEN
    REPEAT CONJ_TAC THENL
     [ARITH_TAC;
      REWRITE_TAC[MAX] THEN COND_CASES_TAC THENL
       [CONV_TAC DIVIDES_CONV;
        MATCH_MP_TAC DIVIDES_ADD THEN REWRITE_TAC[DIVIDES_REFL] THEN
        MATCH_MP_TAC DIVIDES_RMUL THEN REWRITE_TAC[DIVIDES_REFL]];
      MP_TAC(SPECL [`val(n:int64) + 7`; `8`] DIVISION) THEN ARITH_TAC];
    ALL_TAC];;

(*** Fixing the stack pointer in the contracts of sbrk_aligned and _sbrk_r,
 *** which discharges their hypotheses about the stack windows.
 ***)

let NANO_SUB_NONOVERLAP_TAC =
  FIRST_ASSUM ACCEPT_TAC ORELSE
  W(fun (asl,w) ->
    let (a,_),(b,_) = (dest_pair(lhand w),dest_pair(rand w)) in
    let pick th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),Comb(Comb(_,a'),n')),
             Comb(Comb(_,b'),m'))
          when a' = a && b' = b -> (n',m')
      | _ -> failwith "pick" in
    let n',m' = tryfind (fun (_,th) -> pick th) asl in
    MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
    MAP_EVERY EXISTS_TAC [a; n'; b; m'] THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[contained; CONTAINED_MODULO_REFL] THEN ARITH_TAC;
      REWRITE_TAC[contained; CONTAINED_MODULO_REFL] THEN ARITH_TAC]);;

let NANO_SUB_ALL_NONOVERLAP_TAC =
  FIRST_ASSUM ACCEPT_TAC ORELSE
  W(fun (asl,w) ->
    let a,_ = dest_pair(rand(rand(rator w))) and l = rand w in
    let pick th =
      match concl th with
        Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),
                                      Comb(Comb(_,a'),n'))),l')
          when a' = a && l' = l -> th
      | _ -> failwith "pick" in
    let th = tryfind (fun (_,th) -> pick th) asl in
    MP_TAC th THEN MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`r1:int64`; `r2:num`] THEN DISCH_TAC THEN
    MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
    MAP_EVERY EXISTS_TAC
     [a; snd(dest_pair(rand(rand(rator(concl th))))); `r1:int64`; `r2:num`] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[contained; CONTAINED_MODULO_REFL] THEN ARITH_TAC;
      REWRITE_TAC[contained; CONTAINED_MODULO_REFL; LE_REFL]]);;

let NANO_SBRK_ALIGNED_FIX_TAC =
  REMOVE_THEN "H_SBRK_ALIGNED" (fun th ->
    let th1 = SPECL [`nn:int64`; `bb:int64`; `st:int64`; `stackpointer:int64`;
                     `ra:int64`] th in
    let a1,rest = dest_conj(lhand(concl th1)) in
    SUBGOAL_THEN rest (fun rth ->
      LABEL_TAC "H_SBRK_ALIGNED"
       (GENL [`nn:int64`; `bb:int64`; `st:int64`; `ra:int64`]
         (DISCH a1 (MP th1 (CONJ (ASSUME a1) rth)))))
    THENL
     [REWRITE_TAC[ALLPAIRS; ALL] THEN REPEAT CONJ_TAC THEN
      FIRST [FIRST_ASSUM ACCEPT_TAC; NANO_SUB_NONOVERLAP_TAC;
             NANO_SUB_ALL_NONOVERLAP_TAC];
      ALL_TAC]);;

let NANO_SBRK_FIX_TAC =
  REMOVE_THEN "H_SBRK" (fun th ->
    let th1 = SPECL [`bb:int64`; `nn:int64`; `stackpointer:int64`; `ra:int64`]
                    th in
    let a1,rest = dest_conj(lhand(concl th1)) in
    SUBGOAL_THEN rest (fun rth ->
      LABEL_TAC "H_SBRK"
       (GENL [`bb:int64`; `nn:int64`; `ra:int64`]
         (DISCH a1 (MP th1 (CONJ (ASSUME a1) rth)))))
    THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
        MAP_EVERY EXISTS_TAC
         [`word_sub stackpointer (word(sk + 32)):int64`; `sk + 80`;
          `sea:int64`; `sel:num`] THEN
        REWRITE_TAC[NANO_MALLOC_WINDOW_SBRK] THEN
        REWRITE_TAC[contained; CONTAINED_MODULO_REFL; LE_REFL] THEN
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM(MP_TAC o check (fun th -> concl th =
          `ALL (nonoverlapping (word_sub stackpointer (word (sk + 32)),sk + 80))
               (sregions:(int64#num)list)`)) THEN
        MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
        MAP_EVERY X_GEN_TAC [`r1:int64`; `r2:num`] THEN DISCH_TAC THEN
        MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
        MAP_EVERY EXISTS_TAC
         [`word_sub stackpointer (word(sk + 32)):int64`; `sk + 80`;
          `r1:int64`; `r2:num`] THEN
        ASM_REWRITE_TAC[NANO_MALLOC_WINDOW_SBRK] THEN
        REWRITE_TAC[contained; CONTAINED_MODULO_REFL; LE_REFL]];
      ALL_TAC]);;

(*** The call of sbrk_aligned for k bytes from 0x474, at state s(n0), and
 *** the split on its result.
 ***)

let NANO_SBRK_CALL_TAC fidem n0 =
  SUBGOAL_THEN `val(word k:int64) = k /\ k < 2 EXP 63` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64]; ALL_TAC] THEN
    UNDISCH_TAC `~(2 EXP 31 <= k)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `sk + 80 <= 2 EXP 64` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th -> concl th =
      `nonoverlapping (word_sub stackpointer (word (sk + 32)),sk + 80)
                      (word pc:int64,1724)`)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    DISCH_THEN(MP_TAC o MATCH_MP
      (ONCE_REWRITE_RULE[IMP_CONJ] NONOVERLAPPING_IMP_SMALL_2)) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  NANO_SBRK_ALIGNED_FIX_TAC THEN
  ARM_STEPS_TAC NEWLIB_NANO_EXEC ((n0+1)--(n0+2)) THEN
  USE_THEN "H_BRK_FRAME" (fun fth ->
    REGIONS_CALL_TAC "H_SBRK_ALIGNED" NEWLIB_NANO_EXEC [fth] fidem
     [`read X0 s`; `b:int64`; `ss:int64`; `read X30 s`] (n0+3)) THEN
  CALL_COND_TAC (n0+3);;

(*** sbrk_aligned succeeded at s(n0+3): a fresh chunk at r, the old break
 *** rounded up to a multiple of 8.
 ***)

let NANO_FRESH_TAC n0 fltm pretac =
  let st i = "s"^string_of_int(n0+i) in
  let jtm = vsubst [fltm,`fl:(int64#num)list`] fresh_j in
  let eqtm = vsubst [fltm,`fl:(int64#num)list`]
   `nano_alloc limit (fl,al,ss,b) (val(n:int64)) =
    word_add (word r) (word 8),
    (fl,CONS (word r,k,val n) al,(if ss = word 0 then b else ss),
     word_add (word r) (word k))` in
  ABBREV_TAC `r = 8 * (val(b:int64) + 7) DIV 8` THEN
  ARM_STEPS_TAC NEWLIB_NANO_EXEC ((n0+4)--(n0+5)) THEN
  SUBGOAL_THEN `r + 1 < 2 EXP 64`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP NANO_CMN1 th])) THENL
   [MP_TAC(ISPEC `limit:int64` VAL_BOUND_64) THEN
    MAP_EVERY UNDISCH_TAC [`r + k <= val(limit:int64)`; `16 <= k`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ARM_STEPS_TAC NEWLIB_NANO_EXEC [n0+6] THEN
  NANO_HEAP_AT_TAC (st 6) THEN NANO_LIVE_MAP_TAC (st 6) THEN
  SUBGOAL_THEN `val(word r:int64) = r` ASSUME_TAC THENL
   [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
    MP_TAC(ISPEC `limit:int64` VAL_BOUND_64) THEN
    UNDISCH_TAC `r + k <= val(limit:int64)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(start:int64) <= val(word r:int64) /\
                val(b:int64) <= val(word r:int64) /\
                val(word r:int64) + 8 <= val(limit:int64)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `val(b:int64)` NANO_ALIGN8_BOUNDS) THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`val(start:int64) <= val(b:int64)`; `r + k <= val(limit:int64)`;
      `16 <= k`] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(SPECL [`pc:num`; `start:int64`; `limit:int64`;
                          `word r:int64`;
                          `k:num`; jtm] NANO_MALLOC_FRESH)) THEN
  ANTS_TAC THENL [NANO_SIDE_TAC NANO_FRESH_FRAME; ALL_TAC] THEN
  REWRITE_TAC[SOME_FLAGS] THEN ARM_BIGSTEP_TAC NEWLIB_NANO_EXEC (st 7) THEN
  NANO_EPILOGUE_AT_TAC NANO_MALLOC_EPILOGUE `word r:int64`
   (ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `8 * (val(b:int64) + 7) DIV 8 = r`)) THEN
      MATCH_MP_TAC DIVIDES_RMUL THEN REWRITE_TAC[DIVIDES_REFL];
      MP_TAC(ISPEC `limit:int64` VAL_BOUND_64) THEN
      MAP_EVERY UNDISCH_TAC [`r + k <= val(limit:int64)`; `16 <= k`] THEN
      ARITH_TAC])
   (st 8) THEN
  SUBGOAL_THEN eqtm ASSUME_TAC THENL
   [REWRITE_TAC[nano_alloc] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    ASM_REWRITE_TAC[NANO_SBRK_ALIGNED_EQ; EX] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    SUBGOAL_THEN `~(word r:int64 = word_neg(word 1))`
     (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN
    ASM_REWRITE_TAC[VAL_WORD_NEG_CASES; VAL_WORD_1; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    MP_TAC(ISPEC `limit:int64` VAL_BOUND_64) THEN
    MAP_EVERY UNDISCH_TAC [`r + k <= val(limit:int64)`; `16 <= k`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  pretac THEN
  NANO_FINISH_GEN_TAC fltm `word_add (word r) (word 8):int64` fltm
    `CONS (word r:int64,k:num,val(n:int64)) al`
    `if ss = word 0 then b else ss:int64`
    `word_add (word r) (word k):int64`;;

(*** ENOMEM from 0x590 at state s(m): errno is set through the PLT and
 *** malloc returns 0.
 ***)

let NANO_ENOMEM_TAC m =
  ARM_STEPS_TAC NEWLIB_NANO_EXEC [m+1] THEN
  LIBC_PLT_TAC NEWLIB_NANO_EXEC (m+1) THEN
  LIBC_CALL_TAC "H_ERRNO" NEWLIB_NANO_EXEC [`read X30 s`] (m+6) THEN
  ARM_STEPS_TAC NEWLIB_NANO_EXEC ((m+7)--(m+14));;

(*** The free list is empty: sbrk_aligned at once ***)

let NANO_EMPTY_TAC fidem =
  NANO_K_FACTS_TAC THEN
  SUBGOAL_THEN `fl:(int64#num)list = []` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      if can (term_match [] `(fl:(int64#num)list = []) <=> x`) (concl th)
      then REWRITE_TAC[th] else NO_TAC) THEN
    ASM_REWRITE_TAC[GSYM VAL_EQ_0];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `fl:(int64#num)list = []`)) THEN
  NANO_SBRK_CALL_TAC fidem 18 THENL
   [NANO_FRESH_TAC 18 `[]:(int64#num)list` ALL_TAC;
    ARM_STEPS_TAC NEWLIB_NANO_EXEC (22--27) THEN NANO_ENOMEM_TAC 27 THEN
    SUBGOAL_THEN
     `nano_alloc limit ([],al,ss,b) (val(n:int64)) =
      word 0,([],al,(if ss = word 0 then b else ss),
              (if val b + k <= val limit then word_add b (word k) else b))`
    ASSUME_TAC THENL
     [REWRITE_TAC[nano_alloc] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
      ASM_REWRITE_TAC[NANO_SBRK_ALIGNED_EQ; EX] THEN
      CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[];
      ALL_TAC] THEN
    NANO_HEAP_AT_TAC "s41" THEN
    NANO_FINISH_GEN_TAC `[]:(int64#num)list` `word 0:int64` `[]:(int64#num)list`
      `al:(int64#num#num)list` `if ss = word 0 then b else ss:int64`
      `if val(b:int64) + k <= val(limit:int64) then word_add b (word k)
       else b`];;

(*** No chunk fits. After sbrk_aligned fails, malloc finds the last chunk
 *** (a,m) of fl = APPEND l0 [a,m]; NANO_LAST_FACTS_TAC s reads off its
 *** header and next pointer at state s.
 ***)

let NANO_LAST_FACTS_TAC s =
  let sv = mk_var(s,`:armstate`) in
  let lstm = subst [sv,`s:armstate`]
    `listseg (read memory s) hd (word 0) (APPEND l0 [a:int64,m:num])` in
  let gtm = subst [sv,`s:armstate`]
    `listseg (read memory s) hd a l0 /\ ~(a = word 0) /\
     read (memory :> bytes64 a) s = word m /\
     read (memory :> bytes64 (word_add a (word 8))) s = word 0`
  and vtm = subst [sv,`s:armstate`]
    `val (read (bytes64 a) (read memory s)) = m` in
  NANO_HEAP_AT_TAC s THEN
  SUBGOAL_THEN gtm STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th -> concl th = lstm)) THEN
    REWRITE_TAC[LISTSEG_SNOC; READ_COMPONENT_COMPOSE] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> concl th = vtm)) THEN
    REWRITE_TAC[WORD_VAL];
    ALL_TAC];;

(*** The merge, once sbrk_aligned has given the k - m bytes after a: a is
 *** grown to k bytes and cut off the list, which ends at the chunk q before
 *** it, or is empty if a was the only chunk.
 ***)

let NANO_MERGE_SINGLE_CASE_TAC =
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `l0:(int64#num)list = []`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[APPEND; LISTSEG_NIL]) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `hd:int64 = a`)) THEN
  MP_TAC(BETA_RULE(SPECL [`pc:num`; `a:int64`; merge_single_j]
                         NANO_MALLOC_MERGE_SINGLE)) THEN
  ANTS_TAC THENL
   [NANO_SIDE_W_TAC NANO_MERGE_SINGLE_FRAME ["fl",`[a:int64,m:num]`];
    ALL_TAC] THEN
  ARM_BIGSTEP_TAC NEWLIB_NANO_EXEC "s59" THEN
  NANO_EPILOGUE_AT_TAC NANO_MALLOC_EPILOGUE `a:int64`
   (REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPEC `limit:int64` VAL_BOUND_64) THEN
      MAP_EVERY UNDISCH_TAC
       [`val(a:int64) + m <= val(b:int64)`; `val(b:int64) <= val(limit:int64)`;
        `16 <= m`] THEN ARITH_TAC;
      FIRST_ASSUM ACCEPT_TAC])
   "s60" THEN
  REWRITE_TAC[APPEND] THEN
  NANO_FINISH_GEN_TAC `[a:int64,m:num]` `word_add a (word 8):int64`
   `[]:(int64#num)list` `CONS (a:int64,k:num,val(n:int64)) al`
   `if (if ss = word 0 then b else ss) = word 0 then b1
    else if ss = word 0 then b else ss:int64`
   `word_add (word r2) (word (k - m)):int64`;;

let NANO_MERGE_WALK_CASE_TAC =
  SUBGOAL_THEN `?l0' q mq. l0 = APPEND l0' [q:int64,mq:num]`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXISTS_TAC
      [`BUTLAST(l0:(int64#num)list)`; `FST(LAST(l0:(int64#num)list))`;
                          `SND(LAST(l0:(int64#num)list))`] THEN
    REWRITE_TAC[PAIR] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC APPEND_BUTLAST_LAST THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `l0:(int64#num)list`)) THEN
  SUBGOAL_THEN `listseg (read memory s58) hd q l0' /\ ~(q = word 0) /\
                read (memory :> bytes64 q) s58 = word mq`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th -> concl th =
      `listseg (read memory s58) hd a (APPEND l0' [q:int64,mq:num])`)) THEN
    REWRITE_TAC[LISTSEG_SNOC; READ_COMPONENT_COMPOSE] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `val (read (bytes64 q) (read memory s58)) = mq`)) THEN
    REWRITE_TAC[WORD_VAL];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NANO_MERGE_ORDER o check (fun th ->
    can (term_match [] `nano_inv start x`) (concl th))) THEN
  SUBGOAL_THEN `val(q:int64) + 16 <= val(limit:int64)` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`val(q:int64) + mq <= val(a:int64)`;
      `val(a:int64) + 8 <= val(limit:int64)`;
      `16 <= mq`] THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[GSYM APPEND_ASSOC; APPEND] o
    check (fun th ->
    can (term_match [] `nano_inv start x`) (concl th))) THEN
  MP_TAC(REWRITE_RULE[LAST_APPEND; LAST; NOT_CONS_NIL]
    (BETA_RULE(SPECL [`pc:num`; `start:int64`; `limit:int64`; `hd:int64`;
                      `APPEND l0' [q:int64,mq:num]`; `a:int64`; merge_walk_j]
                     NANO_MALLOC_MERGE_WALK))) THEN
  ANTS_TAC THENL
   [NANO_SIDE_W_TAC NANO_MERGE_WALK_FRAME ["mz",`m:num`]; ALL_TAC] THEN
  REWRITE_TAC[SOME_FLAGS] THEN ARM_BIGSTEP_TAC NEWLIB_NANO_EXEC "s59" THEN
  NANO_EPILOGUE_AT_TAC NANO_MALLOC_EPILOGUE `a:int64`
   (REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPEC `limit:int64` VAL_BOUND_64) THEN
      MAP_EVERY UNDISCH_TAC
       [`val(a:int64) + m <= val(b:int64)`; `val(b:int64) <= val(limit:int64)`;
        `16 <= m`] THEN ARITH_TAC;
      FIRST_ASSUM ACCEPT_TAC])
   "s60" THEN
  SUBGOAL_THEN
   `listseg (read memory s60) hd (word 0) (APPEND l0' [q:int64,mq:num])`
  ASSUME_TAC THENL
   [REWRITE_TAC[LISTSEG_SNOC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
    REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
    MP_TAC(ISPEC `a:int64` VAL_BOUND_64) THEN
    UNDISCH_TAC `val(q:int64) + mq <= val(a:int64)` THEN ARITH_TAC;
    ALL_TAC] THEN
  NANO_FINISH_GEN_TAC `APPEND (APPEND l0' [q:int64,mq:num]) [a:int64,m:num]`
   `word_add a (word 8):int64` `APPEND l0' [q:int64,mq:num]`
   `CONS (a:int64,k:num,val(n:int64)) al`
   `if (if ss = word 0 then b else ss) = word 0 then b1
    else if ss = word 0 then b else ss:int64`
   `word_add (word r2) (word (k - m)):int64`;;

let NANO_MERGE_OK_TAC =
  ABBREV_TAC `r2 = 8 * (val(b1:int64) + 7) DIV 8` THEN
  ARM_STEPS_TAC NEWLIB_NANO_EXEC [56] THEN
  SUBGOAL_THEN `r2 + 1 < 2 EXP 64`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP NANO_CMN1 th])) THENL
   [MP_TAC(ISPEC `limit:int64` VAL_BOUND_64) THEN
    MAP_EVERY UNDISCH_TAC [`r2 + k - m <= val(limit:int64)`; `m < k`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ARM_STEPS_TAC NEWLIB_NANO_EXEC [57] THEN
  NANO_LAST_FACTS_TAC "s57" THEN NANO_LIVE_MAP_TAC "s57" THEN
  SUBGOAL_THEN `val(start:int64) <= val(a:int64) /\ val a + m <= val(b:int64) /\
                16 <= m /\ 8 divides val a /\ 8 divides m`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP NANO_INV_MEM o check (fun th ->
      can (term_match [] `nano_inv start x`) (concl th))) THEN
    DISCH_THEN(MP_TAC o SPECL [`a:int64`; `m:num`]) THEN
    REWRITE_TAC[MEM_APPEND; MEM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(a:int64) + 8 <= val(limit:int64)` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`val(a:int64) + m <= val(b:int64)`; `val(b:int64) <= val(limit:int64)`;
      `16 <= m`] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[ASSUME `word_sub (word k) (word m):int64 = word(k - m)`]
    (BETA_RULE(SPECL [`pc:num`; `start:int64`; `limit:int64`; `a:int64`;
                      `m:num`;
                      `k:num`; `hd:int64`; merge_size_j]
                     NANO_MALLOC_MERGE_SIZE))) THEN
  ANTS_TAC THENL
   [NANO_SIDE_W_TAC NANO_MERGE_SIZE_FRAME ["mz",`m:num`]; ALL_TAC] THEN
  ARM_BIGSTEP_TAC NEWLIB_NANO_EXEC "s58" THEN
  SUBGOAL_THEN
   `nano_alloc limit (APPEND l0 [a,m],al,ss,b) (val(n:int64)) =
    word_add a (word 8),
    (l0,CONS (a,k,val n) al,
     (if (if ss = word 0 then b else ss) = word 0 then b1
      else if ss = word 0 then b else ss),
     word_add (word r2) (word (k - m)))` ASSUME_TAC THENL
   [REWRITE_TAC[nano_alloc] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    ASM_REWRITE_TAC[NANO_SBRK_ALIGNED_EQ] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    ASM_REWRITE_TAC[LAST_APPEND; LAST; NOT_CONS_NIL; APPEND_EQ_NIL;
                    BUTLAST_APPEND; BUTLAST; APPEND_NIL] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `r2 + 1 < 2 EXP 64` ASSUME_TAC THENL
     [MP_TAC(ISPEC `limit:int64` VAL_BOUND_64) THEN
      MAP_EVERY UNDISCH_TAC [`r2 + k - m <= val(limit:int64)`; `m < k`] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(word r2:int64 = word_neg(word 1))`
     (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN
    SUBGOAL_THEN `val(word r2:int64) = r2` SUBST1_TAC THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
      UNDISCH_TAC `r2 + 1 < 2 EXP 64` THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[VAL_WORD_NEG_CASES; VAL_WORD_1; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    UNDISCH_TAC `r2 + 1 < 2 EXP 64` THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `l0:(int64#num)list = []` THENL
   [NANO_MERGE_SINGLE_CASE_TAC; NANO_MERGE_WALK_CASE_TAC];;

let NANO_MERGE_FAIL_TAC =
  ARM_STEPS_TAC NEWLIB_NANO_EXEC (56--57) THEN NANO_ENOMEM_TAC 57 THEN
  SUBGOAL_THEN
   `nano_alloc limit (APPEND l0 [a,m],al,ss,b) (val(n:int64)) =
    word 0,(APPEND l0 [a,m],al,
            (if (if ss = word 0 then b else ss) = word 0 then b1
             else if ss = word 0 then b else ss),
            (if val b1 + k - m <= val limit then word_add b1 (word (k - m))
             else b1))`
  ASSUME_TAC THENL
   [REWRITE_TAC[nano_alloc] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    ASM_REWRITE_TAC[NANO_SBRK_ALIGNED_EQ] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    ASM_REWRITE_TAC[LAST_APPEND; LAST; NOT_CONS_NIL; APPEND_EQ_NIL] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  NANO_HEAP_AT_TAC "s71" THEN
  NANO_FINISH_GEN_TAC `APPEND l0 [a:int64,m:num]` `word 0:int64`
   `APPEND l0 [a:int64,m:num]` `al:(int64#num#num)list`
   `if (if ss = word 0 then b else ss) = word 0 then b1
    else if ss = word 0 then b else ss:int64`
   `if val(b1:int64) + k - m <= val(limit:int64)
    then word_add b1 (word (k - m)) else b1`;;

(*** sbrk_aligned failed for k bytes. malloc walks to the last chunk a,
 *** reads the break with _sbrk_r(0), and if a ends at the break asks
 *** sbrk_aligned for the k - m bytes that a lacks.
 ***)

let NANO_NOFIT_FAIL_TAC fidem =
  ABBREV_TAC
   `b1 = if val(b:int64) + k <= val(limit:int64) then word_add b (word k)
        else b` THEN
  ARM_STEPS_TAC NEWLIB_NANO_EXEC (33--39) THEN
  NANO_HEAP_AT_TAC "s39" THEN
  MP_TAC(MATCH_MP
    (SPECL [`pc:num`; `hd:int64`; `fl:(int64#num)list`] NANO_MALLOC_LAST)
                  (ASSUME `~(fl:(int64#num)list = [])`)) THEN
  ARM_BIGSTEP_TAC NEWLIB_NANO_EXEC "s40" THEN
  SUBGOAL_THEN `?l0 a m. fl = APPEND l0 [a:int64,m:num]` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXISTS_TAC
      [`BUTLAST(fl:(int64#num)list)`; `FST(LAST(fl:(int64#num)list))`;
                          `SND(LAST(fl:(int64#num)list))`] THEN
    REWRITE_TAC[PAIR] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC APPEND_BUTLAST_LAST THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `fl:(int64#num)list`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LAST_APPEND; LAST; NOT_CONS_NIL]) THEN
  SUBGOAL_THEN `listseg (read memory s40) hd a l0 /\ ~(a = word 0) /\
                read (memory :> bytes64 a) s40 = word m /\
                read (memory :> bytes64 (word_add a (word 8))) s40 = word 0`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th -> concl th =
      `listseg (read memory s40) hd (word 0) (APPEND l0 [a:int64,m:num])`)) THEN
    REWRITE_TAC[LISTSEG_SNOC; READ_COMPONENT_COMPOSE] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `val (read (bytes64 a) (read memory s40)) = m`)) THEN
    REWRITE_TAC[WORD_VAL];
    ALL_TAC] THEN
  USE_THEN "H_BRK_BOUND" (fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th o
    check (fun th ->
      concl th = `(brk_repr:int64->armstate->bool) b1 s32`))) THEN
  NANO_SBRK_FIX_TAC THEN
  ARM_STEPS_TAC NEWLIB_NANO_EXEC (41--43) THEN
  LIBC_PLT_TAC NEWLIB_NANO_EXEC 43 THEN
  USE_THEN "H_BRK_FRAME" (fun fth ->
    REGIONS_CALL_TAC "H_SBRK" NEWLIB_NANO_EXEC [fth] fidem
     [`b1:int64`; `read X0 s`; `read X30 s`] 48) THEN
  SUBGOAL_THEN `val(b1:int64) + 0 <= val(limit:int64)`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th; WORD_ADD_0])) THENL
   [UNDISCH_TAC `val(b1:int64) <= val(limit:int64)` THEN ARITH_TAC;
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o check (fun th ->
    is_conj(concl th) && vfree_in `s48:armstate` (concl th)))) THEN
  ARM_STEPS_TAC NEWLIB_NANO_EXEC (49--50) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[VAL_EQ_0; WORD_SUB_EQ_0]) THEN
  DISCARD_FLAGS_TAC THEN
  CASE_SPLIT_TAC `word_add a (word m):int64 = b1` THENL
   [NANO_LAST_FACTS_TAC "s50" THEN
    SUBGOAL_THEN `m < k` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o check (fun th -> concl th =
        `ALL (\(a:int64,m:num). m < k) (APPEND l0 [a,m])`)) THEN
      REWRITE_TAC[ALL_APPEND; ALL] THEN
      CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `word_sub (word k) (word m):int64 = word(k - m) /\
                  val(word(k - m):int64) = k - m /\ k - m < 2 EXP 63`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[WORD_SUB; LT_IMP_LE];
        MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
        UNDISCH_TAC `~(2 EXP 31 <= k)` THEN ARITH_TAC;
        UNDISCH_TAC `~(2 EXP 31 <= k)` THEN ARITH_TAC];
      ALL_TAC] THEN
    ARM_STEPS_TAC NEWLIB_NANO_EXEC (51--54) THEN
    USE_THEN "H_BRK_FRAME" (fun fth ->
      REGIONS_CALL_TAC "H_SBRK_ALIGNED" NEWLIB_NANO_EXEC [fth] fidem
       [`read X0 s`; `b1:int64`; `if ss = word 0 then b else ss:int64`;
        `read X30 s`] 55) THEN
    CALL_COND_TAC 55 THENL [NANO_MERGE_OK_TAC; NANO_MERGE_FAIL_TAC];

    NANO_ENOMEM_TAC 50 THEN
    SUBGOAL_THEN
     `nano_alloc limit (APPEND l0 [a,m],al,ss,b) (val(n:int64)) =
      word 0,(APPEND l0 [a,m],al,(if ss = word 0 then b else ss),b1)`
    ASSUME_TAC THENL
     [REWRITE_TAC[nano_alloc] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
      ASM_REWRITE_TAC[NANO_SBRK_ALIGNED_EQ] THEN
      CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
      ASM_REWRITE_TAC[LAST_APPEND; LAST; NOT_CONS_NIL; APPEND_EQ_NIL];
      ALL_TAC] THEN
    NANO_HEAP_AT_TAC "s64" THEN
    NANO_FINISH_GEN_TAC `APPEND l0 [a:int64,m:num]` `word 0:int64`
     `APPEND l0 [a:int64,m:num]` `al:(int64#num#num)list`
     `if ss = word 0 then b else ss:int64` `b1:int64`];;

(*** No chunk fits: the loop runs to the last chunk and then to 0x474 ***)

let NANO_NOFIT_TAC fidem =
  NANO_K_FACTS_TAC THEN
  SUBGOAL_THEN `ALL (\(a:int64,m:num). m < k) fl` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th ->
      concl th = `~EX (\(a:int64,m:num). k <= m) fl`)) THEN
    REWRITE_TAC[NOT_EX] THEN MATCH_MP_TAC MONO_ALL THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[NOT_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(fl:(int64#num)list) - 1 < LENGTH fl /\
                LENGTH(fl:(int64#num)list) - 1 + 1 = LENGTH fl /\
                (!i. i < LENGTH fl - 1 ==> SND(EL i fl) < k) /\ k < 2 EXP 31`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(fl:(int64#num)list = [])` THEN
    REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN
    DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `~(LENGTH(fl:(int64#num)list) = 0)` THEN ARITH_TAC;
      UNDISCH_TAC `~(LENGTH(fl:(int64#num)list) = 0)` THEN ARITH_TAC;
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o REWRITE_RULE[GSYM ALL_EL] o
        check (fun th ->
        concl th = `ALL (\(a:int64,m:num). m < k) fl`)) THEN
      ANTS_TAC THENL
       [UNDISCH_TAC `i < LENGTH(fl:(int64#num)list) - 1` THEN ARITH_TAC;
        ALL_TAC] THEN
      SPEC_TAC(`EL i (fl:(int64#num)list)`,`x:int64#num`) THEN
      REWRITE_TAC[FORALL_PAIR_THM];
      UNDISCH_TAC `~(2 EXP 31 <= k)` THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(fl:(int64#num)list) - 1 < LENGTH fl /\
                (!i. i < LENGTH fl - 1 ==> SND(EL i fl) < k) /\ k < 2 EXP 31`
   (fun th -> MP_TAC(SPECL [`pc:num`; `hd:int64`]
                           (MATCH_MP NANO_MALLOC_WALK th))) THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[SOME_FLAGS] THEN ARM_BIGSTEP_TAC NEWLIB_NANO_EXEC "s22" THEN
  LISTSEG_STEP_TAC `LENGTH(fl:(int64#num)list) - 1` THEN
  RULE_ASSUM_TAC(REWRITE_RULE
    [ASSUME `LENGTH(fl:(int64#num)list) - 1 + 1 = LENGTH fl`]) THEN
  MP_TAC(ISPECL [`fl:(int64#num)list`; `word 0:int64`;
                 `LENGTH(fl:(int64#num)list)`]
                LISTSEG_PTR_LENGTH) THEN
  REWRITE_TAC[LE_REFL] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  SUBGOAL_THEN `SND(EL (LENGTH fl - 1) (fl:(int64#num)list)) < k`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `LENGTH(fl:(int64#num)list) - 1` o
      REWRITE_RULE[GSYM ALL_EL] o check (fun th ->
        concl th = `ALL (\(a:int64,m:num). m < k) fl`)) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`EL (LENGTH fl - 1) (fl:(int64#num)list)`,`x:int64#num`) THEN
    REWRITE_TAC[FORALL_PAIR_THM];
    ALL_TAC] THEN
  ABBREV_TAC `mlast = SND(EL (LENGTH fl - 1) (fl:(int64#num)list))` THEN
  ARM_STEPS_TAC NEWLIB_NANO_EXEC (23--24) THEN
  MP_TAC(SPECL [`mlast:num`; `k:num`] NANO_REM32) THEN
  ANTS_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`mlast < k`; `k < 2 EXP 31`] THEN ARITH_TAC;
    DISCH_TAC] THEN
  RULE_ASSUM_TAC(fun th -> if vfree_in `s24:armstate` (concl th) then
    REWRITE_RULE
     [ASSUME `ival(word_sub (word_zx (word mlast:int64))
                            (word_zx (word k:int64)):int32) = &mlast - &k`;
      INT_ARITH `!x y:int. x - y < &0 <=> x < y`; INT_OF_NUM_LT;
      ASSUME `mlast < k`] th
    else th) THEN
  ARM_STEPS_TAC NEWLIB_NANO_EXEC (25--29) THEN
  DISCARD_FLAGS_TAC THEN NANO_SBRK_CALL_TAC fidem 29 THENL
   [NANO_FRESH_TAC 29 `fl:(int64#num)list` ALL_TAC;
    NANO_NOFIT_FAIL_TAC fidem];;

(*** The size check, then the first fit or sbrk ***)

let NANO_TOO_BIG_TAC =
  ARM_STEPS_TAC NEWLIB_NANO_EXEC [14] THEN LIBC_PLT_TAC NEWLIB_NANO_EXEC 14 THEN
  LIBC_CALL_TAC "H_ERRNO" NEWLIB_NANO_EXEC [`read X30 s`] 19 THEN
  ARM_STEPS_TAC NEWLIB_NANO_EXEC (20--26) THEN
  NANO_HEAP_AT_TAC "s26" THEN
  SUBGOAL_THEN
   `nano_alloc limit (fl,al,ss,b) (val(n:int64)) = word 0,(fl,al,ss,b)`
  SUBST1_TAC THENL
   [REWRITE_TAC[nano_alloc] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REGIONS_FINAL_STATE_TAC THEN
  REWRITE_TAC[nano_repr] THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "H_BRK_FRAME" (fun fth -> ABSTRACT_TRANSFER_TAC [fth]);;

let NANO_MALLOC_CORRECT = prove
 (NANO_MALLOC_CORRECT_STMT,
  NANO_MALLOC_SETUP_TAC THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o
         check (is_conj o concl))) THEN
  NANO_DERIVE_DISJ_TAC THEN
  W(fun (_,w) ->
    let fidem = REGIONS_FRAME_IDEMPOT_RULE (rand w) in
    NANO_MALLOC_INIT_TAC THEN
    ARM_STEPS_TAC NEWLIB_NANO_EXEC (1--13) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[NANO_ALIGN8_WORD]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[NANO_MALLOC_SIZE_COND]) THEN
    ABBREV_TAC `k = MAX (8 * (val(n:int64) + 7) DIV 8 + 8) 16` THEN
    DISCARD_FLAGS_TAC THEN CASE_SPLIT_TAC `2 EXP 31 <= k` THENL
     [NANO_TOO_BIG_TAC;
      MP_TAC(SPEC `n:int64` NANO_MALLOC_SIZE_K) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
      ARM_STEPS_TAC NEWLIB_NANO_EXEC (14--15) THEN MLKEM_NATIVE_ADRP_TAC THEN
      ARM_STEPS_TAC NEWLIB_NANO_EXEC (16--18) THEN
      NANO_HEAP_AT_TAC "s18" THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP LISTSEG_NULL_EQ_NIL o check (fun th ->
        can (term_match [] `listseg (read memory s18) hd (word 0) fl`)
            (concl th))) THEN
      CASE_SPLIT_TAC `val(hd:int64) = 0` THENL
       [NANO_EMPTY_TAC fidem;
        SUBGOAL_THEN `~(fl:(int64#num)list = [])` ASSUME_TAC THENL
         [FIRST_X_ASSUM(fun th ->
            if can (term_match [] `(fl:(int64#num)list = []) <=> x`) (concl th)
            then REWRITE_TAC[th] else NO_TAC) THEN
          ASM_REWRITE_TAC[GSYM VAL_EQ_0];
          ALL_TAC] THEN
        ARM_STEPS_TAC NEWLIB_NANO_EXEC (19--21) THEN
        SUBGOAL_THEN `k < 2 EXP 32`
         (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP NANO_ZX32 th])) THENL
         [UNDISCH_TAC `~(2 EXP 31 <= k)` THEN ARITH_TAC; ALL_TAC] THEN
        ASM_CASES_TAC `EX (\(a:int64,m). k <= m) fl` THENL
         [NANO_FIT_TAC; NANO_NOFIT_TAC fidem]]]));;
