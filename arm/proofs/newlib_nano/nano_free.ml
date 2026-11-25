(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* newlib-nano's free meets free_contract.                                   *)
(*                                                                           *)
(* The code is free in the image of newlib_nano/libnano.so (nano_image.ml),  *)
(* loaded at an address pc that is a multiple of 4096, with the globals      *)
(* __malloc_free_list and __malloc_sbrk_start at their addresses in the      *)
(* layout. The allocator is the instance of allocator_model in nano_model.ml *)
(* (NANO_ALLOCATOR_MODEL). NANO_FREE_CORRECT says that the code at           *)
(* pc + nano_fn_free meets free_contract for that instance, for any sbrk     *)
(* region and regions of sbrk, if the globals are outside both.              *)
(*                                                                           *)
(* free(p) returns at once for p = 0. Otherwise the chunk (a,k) at p - 8 is  *)
(* allocated, and free puts it back in the address-ordered free list in one  *)
(* of three ways, each with a lemma about the code:                          *)
(*                                                                           *)
(*  - NANO_FREE_EMPTY_LIST: the list is empty and (a,k) becomes the list;    *)
(*  - NANO_FREE_BEFORE_HEAD: a is below the head of the list, and (a,k)      *)
(*    becomes the new head, merged with the old head if they are adjacent;   *)
(*  - NANO_FREE_AFTER_WALK: free walks the list to the last chunk (c,m) at   *)
(*    or below a and links (a,k) after it, merging it with (c,m) and with    *)
(*    the chunk after it where they are adjacent.                            *)
(*                                                                           *)
(* The walk is a loop over the nodes of a list segment. It runs once for     *)
(* each chunk at or below a, a number known from the abstract state, so it   *)
(* is proved with ENSURES_WHILE_UP_TAC and an index into the list (see       *)
(* LIST_SPLIT_WALK in common/listseg.ml).                                    *)
(*                                                                           *)
(* The lemmas about the code only describe the words that free writes: the   *)
(* headers of (a,k) and of one other chunk, or free_list. The rest of        *)
(* heap_repr, the client's blocks and the parts of the list that free does   *)
(* not touch are carried over the call with ENSURES_FRAME_INVARIANT, using   *)
(* nano_inv to keep them apart from the words written.                       *)
(*                                                                           *)
(* free_contract only allows p to be 0 or a live block (D4). For those, the  *)
(* branch of free that finds a double free and sets errno is never taken, so *)
(* the theorem needs no contract for __errno_location, and the stack window  *)
(* can have any size, since the other paths do not use the stack.            *)
(* ========================================================================= *)

needs "arm/proofs/newlib_nano/nano_model.ml";;
needs "arm/proofs/newlib_nano/nano_image.ml";;

(* ------------------------------------------------------------------------- *)
(* Deciding a conditional branch from the arithmetic assumptions. After a    *)
(* conditional branch the simulation leaves read PC s = (if b then x else y) *)
(* when it cannot decide b itself. PC_COND_TAC tac proves b or ~b with tac   *)
(* and rewrites the PC with it; it does nothing if the PC is not             *)
(* conditional. PC_DECIDE_TAC uses for tac the flags of a comparison,        *)
(* written as arithmetic on val, and the assumptions that are linear         *)
(* arithmetic facts without state components, which is quick even when      *)
(* there are many other assumptions.                                         *)
(* ------------------------------------------------------------------------- *)

let PC_COND_TAC (tac:tactic) : tactic =
  fun (asl,w as gl) ->
    let is_pc_cond c = is_eq c && is_read_pc (lhs c) && is_cond (rhs c) in
    match filter (is_pc_cond o concl o snd) asl with
      [] -> ALL_TAC gl
    | (_,th)::_ ->
        let b = rand(rator(rator(rhs(concl th)))) in
        let use bth =
          FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[bth] o
                        check (is_pc_cond o concl)) in
        ((SUBGOAL_THEN b use THENL [tac; ALL_TAC]) ORELSE
         (SUBGOAL_THEN (mk_neg b) use THENL [tac; ALL_TAC])) gl;;

let ARITH_FACTS_TAC =
  let is_read tm =
    match tm with
      Comb(Comb(Const("read",_),_),_) -> true
    | _ -> false in
  let num_ty = `:num` in
  let rec is_arith tm =
    if is_neg tm then is_arith(dest_neg tm)
    else if is_conj tm || is_disj tm || is_imp tm then
      is_arith(lhand tm) && is_arith(rand tm)
    else
      match strip_comb tm with
        Const(("=" | "<" | "<=" | ">" | ">="),_),[l;r] -> type_of l = num_ty
      | _ -> false in
  fun (asl,w as gl) ->
    let ths = filter (fun th -> let c = concl th in
                        is_arith c && not(can (find_term is_read) c))
                     (map snd asl) in
    (MAP_EVERY MP_TAC ths THEN ARITH_TAC) gl;;

let PC_DECIDE_TAC =
  PC_COND_TAC
   (REWRITE_TAC[WORD_SUB_0; NOCARRY_WORD_SUB; VAL_EQ_0; WORD_SUB_EQ_0] THEN
    REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0; COND_EXPAND] THEN
    ARITH_FACTS_TAC);;

(* ------------------------------------------------------------------------- *)
(* free reads the size at p - 8 and adds it to p - 8 if it is negative as a  *)
(* signed number (an offset to the real header when there is padding). The  *)
(* sizes of allocated chunks are below 2^63, so this never happens.          *)
(* ------------------------------------------------------------------------- *)

let IVAL_WORD_NONNEG = prove
 (`!k. k < 2 EXP 63 ==> ~(ival(word k:int64) < &0)`,
  GEN_TAC THEN DISCH_TAC THEN MP_TAC(ISPEC `word k:int64` IVAL_EQ_VAL) THEN
  REWRITE_TAC[DIMINDEX_64; VAL_WORD] THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `k < 2 EXP 63` THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ARITH_RULE `64 - 1 = 63`] THEN
  DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The first nine steps of free for p = a + 8, common to all its paths: it   *)
(* reads the size k of the chunk, keeps a as the chunk (k is not negative),  *)
(* and loads the head of the free list into X1. The assumptions must say     *)
(* that p is not 0 and that k < 2 EXP 63.                                    *)
(* ------------------------------------------------------------------------- *)

let NANO_FREE_PROLOGUE_TAC =
  ARM_STEPS_TAC NEWLIB_NANO_EXEC (1--2) THEN MLKEM_NATIVE_ADRP_TAC THEN
  ARM_STEPS_TAC NEWLIB_NANO_EXEC (3--9) THEN
  FIRST_ASSUM(fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_SUB_0; INT_SUB_RZERO;
                                MATCH_MP IVAL_WORD_NONNEG th]));;

(* ------------------------------------------------------------------------- *)
(* The free list is empty: free_list := a and the next pointer of the chunk  *)
(* becomes NULL.                                                             *)
(* ------------------------------------------------------------------------- *)

let NANO_FREE_EMPTY_LIST = prove
 (`!pc a k returnaddress.
        aligned 4096 (word pc:int64) /\
        ~(val(word_add a (word 8):int64) = 0) /\ k < 2 EXP 63 /\
        nonoverlapping (word pc,nano_size) (a,16) /\
        nonoverlapping (word(pc + nano_free_list),8) (a,16)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) newlib_nano_mc /\
                  read PC s = word(pc + nano_fn_free) /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [word_add a (word 8)] s /\
                  read (memory :> bytes64(word(pc + nano_free_list))) s =
                  word 0 /\
                  read (memory :> bytes64 a) s = word k)
             (\s. read PC s = returnaddress /\
                  read (memory :> bytes64(word(pc + nano_free_list))) s =
                  a /\
                  read (memory :> bytes64 a) s = word k /\
                  read (memory :> bytes64(word_add a (word 8))) s = word 0)
             (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5] ,, MAYCHANGE SOME_FLAGS ,,
              MAYCHANGE [memory :> bytes(a,16);
                         memory :> bytes(word(pc + nano_free_list),8)] ,,
              MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS;
              SPECL [`pc:num`; `nano_free_list:num`] WORD_ADD] THEN
  ENSURES_INIT_TAC "s0" THEN NANO_FREE_PROLOGUE_TAC THEN
  ARM_STEPS_TAC NEWLIB_NANO_EXEC (10--13) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The chunk (a,k) is below the head (c,m) of the free list: it becomes the  *)
(* head, with the size k + m and the next pointer nc of the old head if it   *)
(* ends where the old head starts, and otherwise pointing to the old head.   *)
(* ------------------------------------------------------------------------- *)

let NANO_FREE_BEFORE_HEAD = prove
 (`!pc a k c m nc returnaddress.
        aligned 4096 (word pc:int64) /\
        ~(val(word_add a (word 8):int64) = 0) /\ ~(val c = 0) /\
        k < 2 EXP 63 /\ 0 < k /\ val a + k <= val c /\ val c + m < 2 EXP 64 /\
        nonoverlapping (word pc,nano_size) (a,16) /\
        nonoverlapping (word(pc + nano_free_list),8) (a,16) /\
        nonoverlapping (a,16) (c,16)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) newlib_nano_mc /\
                  read PC s = word(pc + nano_fn_free) /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [word_add a (word 8)] s /\
                  read (memory :> bytes64(word(pc + nano_free_list))) s =
                  c /\
                  read (memory :> bytes64 a) s = word k /\
                  read (memory :> bytes64 c) s = word m /\
                  read (memory :> bytes64(word_add c (word 8))) s = nc)
             (\s. read PC s = returnaddress /\
                  read (memory :> bytes64(word(pc + nano_free_list))) s =
                  a /\
                  (if val a + k = val c
                   then read (memory :> bytes64 a) s = word(k + m) /\
                        read (memory :> bytes64(word_add a (word 8))) s = nc
                   else read (memory :> bytes64 a) s = word k /\
                        read (memory :> bytes64(word_add a (word 8))) s = c))
             (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5] ,, MAYCHANGE SOME_FLAGS ,,
              MAYCHANGE [memory :> bytes(a,16);
                         memory :> bytes(word(pc + nano_free_list),8)] ,,
              MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS;
              SPECL [`pc:num`; `nano_free_list:num`] WORD_ADD] THEN
  SUBGOAL_THEN `val(word_add a (word k):int64) = val a + k` ASSUME_TAC THENL
   [MATCH_MP_TAC VAL_WORD_ADD_LT THEN
    MAP_EVERY UNDISCH_TAC
     [`val(a:int64) + k <= val(c:int64)`; `val(c:int64) + m < 2 EXP 64`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN NANO_FREE_PROLOGUE_TAC THEN
  ARM_STEPS_TAC NEWLIB_NANO_EXEC (10--12) THEN PC_DECIDE_TAC THEN
  ARM_STEPS_TAC NEWLIB_NANO_EXEC (13--16) THEN
  ASM_CASES_TAC `val(a:int64) + k = val(c:int64)` THEN ASM_REWRITE_TAC[] THEN
  PC_DECIDE_TAC THENL
   [ARM_STEPS_TAC NEWLIB_NANO_EXEC (17--24) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE;
    ARM_STEPS_TAC NEWLIB_NANO_EXEC (17--20) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Otherwise free walks the list fl = APPEND l1 (CONS (c,m) l2) to the last  *)
(* chunk (c,m) at or below a, keeping the chunk p it is at in X2 and the     *)
(* next one q in X1, and stops when q is NULL or above a. The loop runs      *)
(* LENGTH l1 + 1 times; at its head, in iteration i, X1 holds node i. The    *)
(* chunk (c,m) ends at or before a, since the two do not overlap, and the    *)
(* chunk after it (if any) starts at or after the end of (a,k). Then free    *)
(* merges (a,k) into (c,m) if they are adjacent, and otherwise links it      *)
(* after (c,m); in both cases the result is merged with the next chunk if    *)
(* they are adjacent. The postcondition gives the headers that free writes,  *)
(* following nano_place.                                                     *)
(* ------------------------------------------------------------------------- *)

let NANO_FREE_AFTER_WALK = prove
 (`!pc a k l1 c m l2 head returnaddress.
        aligned 4096 (word pc:int64) /\
        ~(val(word_add a (word 8):int64) = 0) /\
        k < 2 EXP 63 /\ 0 < k /\ val a + k < 2 EXP 64 /\
        ALL (\x. val(FST x) <= val a) l1 /\ val c + m <= val a /\
        (l2 = [] \/ val a + k <= val(FST(HD l2))) /\
        nonoverlapping (word pc,nano_size) (a,16) /\
        nonoverlapping (word pc,nano_size) (c,16) /\
        nonoverlapping (a,16) (c,16) /\
        (~(l2 = []) ==> nonoverlapping (c,16) (FST(HD l2),16))
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) newlib_nano_mc /\
                  read PC s = word(pc + nano_fn_free) /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [word_add a (word 8)] s /\
                  read (memory :> bytes64(word(pc + nano_free_list))) s =
                  head /\
                  listseg (read memory s) head (word 0)
                          (APPEND l1 (CONS (c,m) l2)) /\
                  read (memory :> bytes64 a) s = word k)
             (\s. read PC s = returnaddress /\
                  (if val c + m = val a then
                     if ~(l2 = []) /\ val a + k = val(FST(HD l2)) then
                       read (memory :> bytes64 c) s =
                       word(m + k + SND(HD l2)) /\
                       read (memory :> bytes64(word_add c (word 8))) s =
                       listseg_ptr (TL l2) (word 0) 0
                     else
                       read (memory :> bytes64 c) s = word(m + k) /\
                       read (memory :> bytes64(word_add c (word 8))) s =
                       listseg_ptr l2 (word 0) 0
                   else
                     read (memory :> bytes64 c) s = word m /\
                     read (memory :> bytes64(word_add c (word 8))) s = a /\
                     (if ~(l2 = []) /\ val a + k = val(FST(HD l2)) then
                        read (memory :> bytes64 a) s = word(k + SND(HD l2)) /\
                        read (memory :> bytes64(word_add a (word 8))) s =
                        listseg_ptr (TL l2) (word 0) 0
                      else
                        read (memory :> bytes64 a) s = word k /\
                        read (memory :> bytes64(word_add a (word 8))) s =
                        listseg_ptr l2 (word 0) 0)))
             (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5] ,, MAYCHANGE SOME_FLAGS ,,
              MAYCHANGE [memory :> bytes(a,16); memory :> bytes(c,16)] ,,
              MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS;
              SPECL [`pc:num`; `nano_free_list:num`] WORD_ADD] THEN
  SUBGOAL_THEN
   `ALL (\x. val(FST x) <= val(a:int64)) (APPEND l1 [c:int64,m:num])`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ALL_APPEND; ALL] THEN
    UNDISCH_TAC `val(c:int64) + m <= val(a:int64)` THEN ARITH_TAC;
    ALL_TAC] THEN
  ENSURES_WHILE_UP_TAC `LENGTH(l1:(int64#num)list) + 1`
   `pc + nano_fn_free_loop` `pc + nano_fn_free_loop_test`
   `\i s. read X0 s = a /\ read X30 s = returnaddress /\
          read X1 s = listseg_ptr (APPEND l1 (CONS (c,m) l2)) (word 0) i /\
          (0 < i
           ==> read X2 s =
               listseg_ptr (APPEND l1 (CONS (c,m) l2)) (word 0) (i - 1)) /\
          read (memory :> bytes64 a) s = word k /\
          listseg (read memory s) head (word 0)
                  (APPEND l1 (CONS (c,m) l2))` THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** The entry: the head is not NULL and is at or below a ***)

    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `~(val(head:int64) = 0) /\ val head <= val(a:int64)`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP LISTSEG_HEAD th) THEN
                            MP_TAC(MATCH_MP LISTSEG_NULL_EQ_NIL th)) THEN
      REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL; VAL_EQ_0] THEN
      DISCH_TAC THEN
      DISCH_THEN(fun th -> ASM_REWRITE_TAC[] THEN SUBST1_TAC th) THEN
      MATCH_MP_TAC(BETA_RULE(ISPEC `\x:int64. val x <= val(a:int64)`
        LISTSEG_PTR_PREFIX_ALL)) THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ALL_TAC] THEN
    NANO_FREE_PROLOGUE_TAC THEN
    ARM_STEPS_TAC NEWLIB_NANO_EXEC (10--12) THEN PC_DECIDE_TAC THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP LISTSEG_HEAD);

    (*** The body loads the next pointer of node i ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `i < LENGTH(APPEND l1 (CONS (c:int64,m:num) l2))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `i < LENGTH(l1:(int64#num)list) + 1` THEN
      REWRITE_TAC[LENGTH_APPEND; LENGTH] THEN ARITH_TAC;
      ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN LISTSEG_STEP_TAC `i:num` THEN
    ARM_STEPS_TAC NEWLIB_NANO_EXEC (1--2) THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[ADD_SUB; ARITH_RULE `0 < i + 1`];

    (*** The loop goes on while node i is not NULL and at or below a ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `i < LENGTH(APPEND l1 (CONS (c:int64,m:num) l2))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `i < LENGTH(l1:(int64#num)list) + 1` THEN
      REWRITE_TAC[LENGTH_APPEND; LENGTH] THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `val(listseg_ptr (APPEND l1 (CONS (c:int64,m:num) l2)) (word 0) i) <=
      val(a:int64)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(BETA_RULE(ISPEC `\x:int64. val x <= val(a:int64)`
        LISTSEG_PTR_PREFIX_ALL)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `0 < i`]) THEN
    LISTSEG_STEP_TAC `i:num` THEN
    FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[GSYM VAL_EQ_0] o check (fun th ->
      is_neg(concl th) && is_eq(dest_neg(concl th)))) THEN
    ARM_STEPS_TAC NEWLIB_NANO_EXEC (1--3) THEN
    PC_DECIDE_TAC THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];

    (*** The loop stops at (c,m), with q the head of l2 ***)

    REWRITE_TAC[LISTSEG_PTR_AFTER; LISTSEG_PTR_APPEND_CONS;
                ARITH_RULE `0 < n + 1`; ADD_SUB] THEN
    MP_TAC(ISPEC `a:int64` VAL_BOUND_64) THEN DISCH_TAC THEN
    SUBGOAL_THEN `val(word_add c (word m):int64) = val c + m /\
                  val(word_add a (word k):int64) = val a + k`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC VAL_WORD_ADD_LT THEN
      MAP_EVERY UNDISCH_TAC [`val(c:int64) + m <= val(a:int64)`;
        `val(a:int64) < 2 EXP 64`; `val(a:int64) + k < 2 EXP 64`] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `val(c:int64) + m = val(a:int64)
      ==> val(word_add c (word_add (word m) (word k)):int64) = val c + m + k`
    ASSUME_TAC THENL
     [DISCH_TAC THEN REWRITE_TAC[GSYM WORD_ADD] THEN
      MATCH_MP_TAC VAL_WORD_ADD_LT THEN
      MAP_EVERY UNDISCH_TAC [`val(c:int64) + m = val(a:int64)`;
        `val(a:int64) + k < 2 EXP 64`] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    DISJ_CASES_THEN2 SUBST_ALL_TAC
     (X_CHOOSE_THEN `d:int64` (X_CHOOSE_THEN `j:num`
       (X_CHOOSE_THEN `t:(int64#num)list` SUBST_ALL_TAC)))
     (ISPEC `l2:(int64#num)list` LIST_PAIR_CASES) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[NOT_CONS_NIL; HD; TL]) THEN
    REWRITE_TAC[NOT_CONS_NIL; HD; TL; LISTSEG_PTR_CLAUSES] THEN
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LISTSEG_NODE_READS) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LISTSEG_PTR_CLAUSES]) THENL
     [(*** No chunk after (c,m) ***)

      ARM_STEPS_TAC NEWLIB_NANO_EXEC (1--3) THEN PC_DECIDE_TAC THEN
      ARM_STEPS_TAC NEWLIB_NANO_EXEC (4--7) THEN
      ASM_CASES_TAC `val(c:int64) + m = val(a:int64)` THEN
      ASM_REWRITE_TAC[] THEN PC_DECIDE_TAC THENL
       [ARM_STEPS_TAC NEWLIB_NANO_EXEC (8--13) THEN PC_DECIDE_TAC THEN
        ARM_STEPS_TAC NEWLIB_NANO_EXEC [14] THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ADD];
        ARM_STEPS_TAC NEWLIB_NANO_EXEC [8] THEN PC_DECIDE_TAC THEN
        ARM_STEPS_TAC NEWLIB_NANO_EXEC (9--12) THEN PC_DECIDE_TAC THEN
        ARM_STEPS_TAC NEWLIB_NANO_EXEC (13--15) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]];

      (*** A chunk (d,j) after (c,m), whose header free may read ***)

      SUBGOAL_THEN
       `listseg (read memory s0) head (word 0)
                (APPEND (APPEND l1 [c:int64,m:num]) (CONS (d,j) t))`
      (STRIP_ASSUME_TAC o MATCH_MP LISTSEG_NODE_READS) THENL
       [ASM_REWRITE_TAC[GSYM APPEND_ASSOC; APPEND]; ALL_TAC] THEN
      ARM_STEPS_TAC NEWLIB_NANO_EXEC (1--3) THEN PC_DECIDE_TAC THEN
      ARM_STEPS_TAC NEWLIB_NANO_EXEC (4--7) THEN
      ASM_CASES_TAC `val(c:int64) + m = val(a:int64)` THEN
      ASM_REWRITE_TAC[] THEN PC_DECIDE_TAC THENL
       [ARM_STEPS_TAC NEWLIB_NANO_EXEC (8--13) THEN
        ASM_CASES_TAC `val(a:int64) + k = val(d:int64)` THEN
        ASM_REWRITE_TAC[] THEN PC_DECIDE_TAC THENL
         [ARM_STEPS_TAC NEWLIB_NANO_EXEC (14--17) THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ADD] THEN
          CONV_TAC WORD_RULE;
          ARM_STEPS_TAC NEWLIB_NANO_EXEC [14] THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ADD]];
        ARM_STEPS_TAC NEWLIB_NANO_EXEC [8] THEN PC_DECIDE_TAC THEN
        ARM_STEPS_TAC NEWLIB_NANO_EXEC (9--12) THEN
        ASM_CASES_TAC `val(a:int64) + k = val(d:int64)` THEN
        ASM_REWRITE_TAC[] THEN PC_DECIDE_TAC THENL
         [ARM_STEPS_TAC NEWLIB_NANO_EXEC (13--17) THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ADD] THEN
          CONV_TAC WORD_RULE;
          ARM_STEPS_TAC NEWLIB_NANO_EXEC (13--15) THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]]]]);;

(* ------------------------------------------------------------------------- *)
(* Two rules for ensures. ENSURES_PRECONDITION_FACT lets a proof assume a    *)
(* fact f that follows from the precondition but does not depend on the      *)
(* state, such as nano_inv for the abstract state.                           *)
(* ENSURES_FRAME_INVARIANT_SUBSUMED proves a triple from a smaller one: a    *)
(* precondition P, postcondition Q and frame C' that a code lemma proves,    *)
(* with C' subsumed by C, and an invariant J that C' keeps. The precondition *)
(* must give P and J, and Q and J must give the postcondition.               *)
(* ------------------------------------------------------------------------- *)

let ENSURES_PRECONDITION_FACT = prove
 (`!step (P:A->bool) Q C f.
        (!s. P s ==> f) /\ (f ==> ensures step P Q C)
        ==> ensures step P Q C`,
  REWRITE_TAC[ensures] THEN MESON_TAC[]);;

let ENSURES_FRAME_INVARIANT_SUBSUMED = prove
 (`!step (pre:A->bool) post C P Q C' J.
        C' subsumed C /\
        (!s. pre s ==> P s /\ J s) /\
        (!s. Q s /\ J s ==> post s) /\
        (!s s'. J s /\ C' s s' ==> J s') /\
        ensures step P Q C'
        ==> ensures step pre post C`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
  EXISTS_TAC `C':A->A->bool` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN
  MAP_EVERY EXISTS_TAC [`\s:A. P s /\ J s`; `\s:A. Q s /\ J s`] THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC ENSURES_FRAME_INVARIANT THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The frames. Each code lemma has the frame                                 *)
(*                                                                           *)
(*   MAYCHANGE [PC; X0; X1; X2; X3; X4; X5] ,, MAYCHANGE SOME_FLAGS ,,       *)
(*   MAYCHANGE [memory :> bytes(a,16); memory :> bytes(r,n)] ,,              *)
(*   MAYCHANGE [events]                                                      *)
(*                                                                           *)
(* for the freed chunk (a,k) and a second piece of memory (r,n): free_list,  *)
(* or the header of the free chunk that (a,k) is linked after.               *)
(* NANO_FREE_SUBSUMED shows that free_contract allows this frame, since      *)
(* (a,16) is in the sbrk region and (r,n) is free_list or in the sbrk        *)
(* region. The lemmas after it say what the frame keeps: the memory apart    *)
(* from (a,16) and (r,n), and with it the rest of heap_repr, the client's    *)
(* blocks and the parts of the free list that free does not write.           *)
(* ------------------------------------------------------------------------- *)

let MAYCHANGE_APPEND = prove
 (`!l1 l2:((A,B)component)list.
        MAYCHANGE (APPEND l1 l2) = MAYCHANGE l1 ,, MAYCHANGE l2`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND; MAYCHANGE; SEQ_ID; SEQ_ASSOC]);;

let SUBSUMED_TRANS = prove
 (`!(R:A->B->bool) S T. R subsumed S /\ S subsumed T ==> R subsumed T`,
  REWRITE_TAC[subsumed] THEN MESON_TAC[]);;

let SUBSUMED_ID_MAYCHANGE_MEMORY_BYTES = prove
 (`!l:(int64#num)list.
        (=) subsumed
        MAYCHANGE (MAP (\r. (memory:(armstate,int64->byte)component) :> bytes r)
                       l)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MAP; MAYCHANGE; SUBSUMED_REFL] THEN
  MATCH_MP_TAC SUBSUMED_ID_SEQ THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`h:int64#num`,`h:int64#num`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC SUBSUMED_ID_EXTENSIONALLY_VALID_COMPONENT THEN
  CONV_TAC EXTENSIONALLY_VALID_COMPONENT_CONV);;

let NANO_FREE_FRAME_MONO = prove
 (`!a r n start len (rr:int64) nn.
        contained (a,16) (start,len) /\ contained (r,n) (rr,nn)
        ==> (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5] ,, MAYCHANGE SOME_FLAGS ,,
             MAYCHANGE [memory :> bytes(a,16); memory :> bytes(r,n)] ,,
             MAYCHANGE [events])
            subsumed
            (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5] ,, MAYCHANGE SOME_FLAGS ,,
             MAYCHANGE [memory :> bytes(start,len); memory :> bytes(rr,nn)] ,,
             MAYCHANGE [events])`,
  REWRITE_TAC[contained] THEN REPEAT STRIP_TAC THEN
  REPEAT(MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC) THEN
  REWRITE_TAC[SUBSUMED_REFL] THEN REWRITE_TAC[MAYCHANGE; SEQ_ID] THEN
  MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THEN
  MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
  MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN ASM_REWRITE_TAC[]);;

let NANO_FREE_SUBSUMED = prove
 (`!fla ssa errno sregions start limit sp sk a r n.
        contained (a,16) (start,val limit - val start) /\
        (contained (r,n) (fla,8) \/
         contained (r,n) (start,val limit - val start))
        ==> (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5] ,, MAYCHANGE SOME_FLAGS ,,
             MAYCHANGE [memory :> bytes(a,16); memory :> bytes(r,n)] ,,
             MAYCHANGE [events])
            subsumed
            (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
             MAYCHANGE [X18; X30] ,,
             MAYCHANGE [memory :> bytes(word_sub sp (word sk),sk)] ,,
             MAYCHANGE (MAP (\r. memory :> bytes r)
                         (nano_regions fla ssa errno sregions start limit)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN ASSUME_TAC)) THEN
  MATCH_MP_TAC SUBSUMED_TRANS THENL
   [EXISTS_TAC
     `MAYCHANGE [PC; X0; X1; X2; X3; X4; X5] ,, MAYCHANGE SOME_FLAGS ,,
      MAYCHANGE [memory :> bytes(start:int64,val(limit:int64) - val start);
                 memory :> bytes(fla:int64,8)] ,,
      MAYCHANGE [events]`;
    EXISTS_TAC
     `MAYCHANGE [PC; X0; X1; X2; X3; X4; X5] ,, MAYCHANGE SOME_FLAGS ,,
      MAYCHANGE [memory :> bytes(start:int64,val(limit:int64) - val start);
                 memory :> bytes(start,val limit - val start)] ,,
      MAYCHANGE [events]`] THEN
  ASM_SIMP_TAC[NANO_FREE_FRAME_MONO] THEN
  REWRITE_TAC[nano_regions; MAP_APPEND; MAYCHANGE_APPEND; MAP] THEN
  REWRITE_TAC[SEQ_ASSOC] THEN MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN
  REWRITE_TAC[SUBSUMED_ID_MAYCHANGE_MEMORY_BYTES] THEN
  REWRITE_TAC[GSYM SEQ_ASSOC] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS] THEN
  SUBSUMED_MAYCHANGE_TAC);;

let NANO_FREE_FRAME_READ = prove
 (`!a r n x len (s:armstate) s'.
        (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5] ,, MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes(a,16); memory :> bytes(r,n)] ,,
         MAYCHANGE [events]) s s' /\
        nonoverlapping (x,len) (a,16) /\ nonoverlapping (x,len) (r,n)
        ==> read (memory :> bytes(x,len)) s' = read (memory :> bytes(x,len)) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[MAYCHANGE; SEQ_ID] THEN REWRITE_TAC[GSYM SEQ_ASSOC] THEN
  PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[ASSIGNS_THM] THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  READ_OVER_WRITE_ORTHOGONAL_TAC);;

let NANO_FREE_FRAME_READ64 = prove
 (`!a r n x v (s:armstate) s'.
        (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5] ,, MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes(a,16); memory :> bytes(r,n)] ,,
         MAYCHANGE [events]) s s' /\
        nonoverlapping (x,8) (a,16) /\ nonoverlapping (x,8) (r,n) /\
        read (memory :> bytes64 x) s = v
        ==> read (memory :> bytes64 x) s' = v`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC READ_MEMORY_BYTES64_EQ THEN
  MATCH_MP_TAC NANO_FREE_FRAME_READ THEN
  MAP_EVERY EXISTS_TAC [`a:int64`; `r:int64`; `n:num`] THEN ASM_REWRITE_TAC[]);;

let NANO_FREE_FRAME_LISTSEG = prove
 (`!a r n p q l (s:armstate) s'.
        (!e z. MEM (e,z) l
               ==> nonoverlapping (e,16) (a,16) /\
                   nonoverlapping (e,16) (r,n)) /\
        (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5] ,, MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes(a,16); memory :> bytes(r,n)] ,,
         MAYCHANGE [events]) s s' /\
        listseg (read memory s) p q l
        ==> listseg (read memory s') p q l`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) LISTSEG_FRAME_COMPONENT o snd) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]] THEN
  MAP_EVERY X_GEN_TAC [`e:int64`; `z:num`] THEN DISCH_TAC THEN
  MATCH_MP_TAC NANO_FREE_FRAME_READ THEN
  MAP_EVERY EXISTS_TAC [`a:int64`; `r:int64`; `n:num`] THEN ASM_MESON_TAC[]);;

let NANO_FREE_FRAME_COMMON = prove
 (`!sregions start limit brk_repr ssa (al:(int64#num#num)list) ss b live cont
    a r n s s'.
        sbrk_model sregions start limit brk_repr /\
        (!x. EX (contained (x,1)) sregions
             ==> nonoverlapping (x,1) (a,16) /\ nonoverlapping (x,1) (r,n)) /\
        nonoverlapping (ssa,8) (a,16) /\ nonoverlapping (ssa,8) (r,n) /\
        (!c j m. MEM (c,j,m) al
                 ==> nonoverlapping (c,8) (a,16) /\
                     nonoverlapping (c,8) (r,n)) /\
        (!x len. MEM (x,len) live
                 ==> nonoverlapping (x,len) (a,16) /\
                     nonoverlapping (x,len) (r,n)) /\
        (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5] ,, MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes(a,16); memory :> bytes(r,n)] ,,
         MAYCHANGE [events]) s s' /\
        brk_repr b s /\ read (memory :> bytes64 ssa) s = ss /\
        ALL (\(c,j,m). read (memory :> bytes64 c) s = word j) al /\
        ALL (\x. read (memory :> bytes x) s = cont x) live
        ==> brk_repr b s' /\ read (memory :> bytes64 ssa) s' = ss /\
            ALL (\(c,j,m). read (memory :> bytes64 c) s' = word j) al /\
            ALL (\x. read (memory :> bytes x) s' = cont x) live`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sbrk_model] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x len. nonoverlapping (x,len) (a,16) /\ nonoverlapping (x,len) (r,n)
            ==> read (memory :> bytes(x,len)) s' =
                read (memory :> bytes(x,len)) s`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NANO_FREE_FRAME_READ THEN
    MAP_EVERY EXISTS_TAC [`a:int64`; `r:int64`; `n:num`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 3 &&
      can (find_term ((=) `brk_repr:int64->armstate->bool`)) (concl th))) THEN
    EXISTS_TAC `s:armstate` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:int64` THEN DISCH_TAC THEN
    REWRITE_TAC[bytes8; READ_COMPONENT_COMPOSE] THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      lhs(concl th) = `read (memory :> bytes64 ssa) (s:armstate)`)) THEN
    MATCH_MP_TAC READ_MEMORY_BYTES64_EQ THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MATCH_MP_TAC o
      MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] ALL_IMP) o check (fun th ->
        rand(concl th) = `al:(int64#num#num)list`)) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`c:int64`; `j:num`; `m:num`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN
    MATCH_MP_TAC READ_MEMORY_BYTES64_EQ THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[];
    FIRST_X_ASSUM(MATCH_MP_TAC o
      MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] ALL_IMP) o check (fun th ->
        rand(concl th) = `live:(int64#num)list`)) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:int64`; `len:num`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]]);;

let MAYCHANGE_PC_EVENTS_MEMORY = prove
 (`!s s':armstate.
        (MAYCHANGE [PC] ,, MAYCHANGE [events]) s s'
        ==> read memory s' = read memory s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE; SEQ_ID] THEN
  REWRITE_TAC[GSYM SEQ_ASSOC] THEN
  PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[ASSIGNS_THM] THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  READ_OVER_WRITE_ORTHOGONAL_TAC);;

let NANO_REPR_MEMORY_EQ = prove
 (`!sregions start limit brk_repr fla ssa h (s:armstate) s'.
        sbrk_model sregions start limit brk_repr /\
        read memory s' = read memory s /\
        nano_repr fla ssa start brk_repr h s
        ==> nano_repr fla ssa start brk_repr h s'`,
  REWRITE_TAC[FORALL_PAIR_THM; nano_repr; sbrk_model] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    is_forall(concl th) && length(fst(strip_forall(concl th))) = 3 &&
    can (find_term ((=) `brk_repr:int64->armstate->bool`)) (concl th))) THEN
  EXISTS_TAC `s:armstate` THEN ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE]);;

(* ------------------------------------------------------------------------- *)
(* The abstract side of free. NANO_FREE_CHUNK unfolds nano_free for the      *)
(* block of an allocated chunk (a,k,n), NANO_FREE_SHAPES splits the free     *)
(* list into the three shapes that the code lemmas cover, and                *)
(* NANO_INSERT_WALK computes nano_insert for the third. The chunks of a      *)
(* state that satisfies nano_inv are at nonzero addresses: none is below     *)
(* sbrk_start, which is not 0 once there is a chunk.                         *)
(* ------------------------------------------------------------------------- *)

let NANO_FREE_CHUNK = prove
 (`!start fl al ss b a k n.
        nano_inv start (fl,al,ss,b) /\ MEM (a,k,n) al
        ==> nano_free (fl,al,ss,b) (word_add a (word 8)) =
            nano_insert (a,k) fl,FILTER (\(c,k,n). ~(c = a)) al,ss,b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NANO_INV_MEM) THEN
  MEM_FACTS_TAC `MEM (a:int64,k:num,n:num) al` THEN
  MP_TAC(ISPEC `b:int64` VAL_BOUND_64) THEN DISCH_TAC THEN
  REWRITE_TAC[nano_free] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add (a:int64) (word 8)) (word 8) = a`]
  THEN
  SUBGOAL_THEN `~(word_add a (word 8):int64 = word 0)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ_0] THEN
    SUBGOAL_THEN `val(word_add a (word 8):int64) = val a + 8` SUBST1_TAC THENL
     [MATCH_MP_TAC VAL_WORD_ADD_LT THEN ASM_ARITH_TAC; ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `MEM (a:int64) (MAP FST (al:(int64#num#num)list))`
  ASSUME_TAC THENL
   [REWRITE_TAC[MEM_MAP; EXISTS_PAIR_THM] THEN
    MAP_EVERY EXISTS_TAC [`a:int64`; `k:num`; `n:num`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEM_ASSOC]) THEN
  SPEC_TAC(`ASSOC (a:int64) (al:(int64#num#num)list)`,`kn:num#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `n':num`] THEN
  DISCH_TAC THEN SUBGOAL_THEN `j:num = k` SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL
     [`a:int64`; `k:num`; `n:num`; `a:int64`; `j:num`; `n':num`] o
     check (fun th -> is_forall(concl th) &&
                      length(fst(strip_forall(concl th))) = 6)) THEN
    MEM_FACTS_TAC `MEM (a:int64,j:num,n':num) al` THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN
    MAP_EVERY UNDISCH_TAC [`16 <= k`; `16 <= j`] THEN ARITH_TAC;
    REWRITE_TAC[]]);;

let NANO_FREE_SHAPES = prove
 (`!(a:int64) (fl:(int64#num)list).
        fl = [] \/
        (?c m l. fl = CONS (c,m) l /\ val a < val c) \/
        (?l1 c m l2. fl = APPEND l1 (CONS (c,m) l2) /\
                     ALL (\x. val(FST x) <= val a) l1 /\ val c <= val a /\
                     (l2 = [] \/ val a < val(FST(HD l2))))`,
  REPEAT GEN_TAC THEN
  DISJ_CASES_THEN2 SUBST1_TAC
   (X_CHOOSE_THEN `c0:int64` (X_CHOOSE_THEN `m0:num`
     (X_CHOOSE_THEN `t0:(int64#num)list` SUBST1_TAC)))
   (ISPEC `fl:(int64#num)list` LIST_PAIR_CASES) THEN
  REWRITE_TAC[NOT_CONS_NIL] THEN
  ASM_CASES_TAC `val(a:int64) < val(c0:int64)` THENL
   [DISJ1_TAC THEN MAP_EVERY EXISTS_TAC
     [`c0:int64`; `m0:num`; `t0:(int64#num)list`] THEN ASM_REWRITE_TAC[];
    DISJ2_TAC] THEN
  MP_TAC(ISPECL [`\x:int64#num. val(FST x) <= val(a:int64)`;
                 `(c0:int64,m0:num)`; `t0:(int64#num)list`]
                LIST_SPLIT_WALK) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l1:(int64#num)list` (X_CHOOSE_THEN `x:int64#num`
   (X_CHOOSE_THEN `l2:(int64#num)list` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC
   [`l1:(int64#num)list`; `FST(x:int64#num)`; `SND(x:int64#num)`;
    `l2:(int64#num)list`] THEN
  ASM_REWRITE_TAC[PAIR; GSYM NOT_LE]);;

let NANO_INSERT_WALK = prove
 (`!a k l1 c m l2.
        ALL (\x. val(FST x) <= val a) (APPEND l1 [c,m]) /\
        (l2 = [] \/ val a < val(FST(HD l2)))
        ==> nano_insert (a,k) (APPEND l1 (CONS (c,m) l2)) =
            APPEND l1 (nano_place (c,m) (a,k) l2)`,
  let lemma_last = prove
   (`!c m a k l2.
        (l2 = [] \/ val(a:int64) < val(FST(HD l2)))
        ==> nano_insert_after (c,m) (a,k) l2 = nano_place (c,m) (a,k) l2`,
    REPEAT GEN_TAC THEN
    STRUCT_CASES_TAC(ISPEC `l2:(int64#num)list` LIST_PAIR_CASES) THEN
    REWRITE_TAC[nano_insert_after; NOT_CONS_NIL; HD] THEN
    SIMP_TAC[GSYM NOT_LT]) in
  let lemma_after = prove
   (`!l1 e z c m l2 a k.
        ALL (\x. val(FST x) <= val a) (APPEND l1 [c,m]) /\
        (l2 = [] \/ val(a:int64) < val(FST(HD l2)))
        ==> nano_insert_after (e,z) (a,k) (APPEND l1 (CONS (c,m) l2)) =
            CONS (e,z) (APPEND l1 (nano_place (c,m) (a,k) l2))`,
    LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; ALL] THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[nano_insert_after; lemma_last];
      ALL_TAC] THEN
    SPEC_TAC(`h:int64#num`,`h:int64#num`) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[nano_insert_after]) in
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `l1:(int64#num)list` LIST_PAIR_CASES) THEN
  REWRITE_TAC[APPEND; ALL] THENL
   [STRIP_TAC THEN ASM_SIMP_TAC[nano_insert; GSYM NOT_LE; lemma_last];
    STRIP_TAC THEN ASM_SIMP_TAC[nano_insert; GSYM NOT_LE] THEN
    MATCH_MP_TAC lemma_after THEN ASM_REWRITE_TAC[]]);;

let NANO_INV_ALLOC_NONZERO = prove
 (`!start fl al ss b (a:int64) k n.
        nano_inv start (fl,al,ss,b) /\ MEM (a,k,n) al ==> ~(val a = 0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[NANO_INV_ALT; GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`a:int64`; `k:num`; `n:num`] o
    check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 3 &&
      can (find_term ((=) `ss:int64`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC o check (is_disj o concl))
  THENL
   [UNDISCH_TAC `MEM (a:int64,k:num,n:num) al` THEN ASM_REWRITE_TAC[MEM];
    UNDISCH_TAC `~(ss:int64 = word 0)` THEN REWRITE_TAC[GSYM VAL_EQ_0] THEN
    UNDISCH_TAC `val(ss:int64) <= val(a:int64)` THEN ARITH_TAC]);;

let NANO_INV_FREE_NONZERO = prove
 (`!start fl al ss b (c:int64) m.
        nano_inv start (fl,al,ss,b) /\ MEM (c,m) fl ==> ~(val c = 0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[NANO_INV_ALT; GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`c:int64`; `m:num`] o check (fun th ->
    is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
    can (find_term ((=) `ss:int64`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC o check (is_disj o concl))
  THENL
   [UNDISCH_TAC `MEM (c:int64,m:num) fl` THEN ASM_REWRITE_TAC[MEM];
    UNDISCH_TAC `~(ss:int64 = word 0)` THEN REWRITE_TAC[GSYM VAL_EQ_0] THEN
    UNDISCH_TAC `val(ss:int64) <= val(c:int64)` THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Disjointness. NANO_FREE_DISJOINT collects what the frames need from       *)
(* nano_inv and the hypotheses on the globals: the freed chunk and the free  *)
(* chunks lie in the sbrk region, and they are apart from each other, from   *)
(* free_list and sbrk_start, from the regions of sbrk and from the headers   *)
(* and blocks of the other allocated chunks. In the walk,                    *)
(* NANO_FREE_WALK_APART adds that the chunks of l1 and l2 are apart from     *)
(* (c,m), since the free list is strictly sorted.                            *)
(* ------------------------------------------------------------------------- *)

let NONOVERLAPPING_INSIDE = prove
 (`!(x:int64) len y m r n.
        contained (x,len) (r,n) /\ nonoverlapping (y,m) (r,n)
        ==> nonoverlapping (x,len) (y,m) /\ nonoverlapping (y,m) (x,len)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THENL
   [MAP_EVERY EXISTS_TAC [`r:int64`; `n:num`; `y:int64`; `m:num`];
    MAP_EVERY EXISTS_TAC [`y:int64`; `m:num`; `r:int64`; `n:num`]] THEN
  ASM_REWRITE_TAC[contained; CONTAINED_MODULO_REFL; LE_REFL] THEN
  ASM_MESON_TAC[NONOVERLAPPING_SYM; contained]);;

let NONOVERLAPPING_REGIONS_BYTE = prove
 (`!(x:int64) regions r n.
        EX (contained (x,1)) regions /\ ALL (nonoverlapping (r,n)) regions
        ==> nonoverlapping (x,1) (r,n)`,
  REWRITE_TAC[GSYM EX_MEM; GSYM ALL_MEM; EXISTS_PAIR_THM; FORALL_PAIR_THM] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p1:int64`; `p2:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
  MAP_EVERY EXISTS_TAC [`p1:int64`; `p2:num`; `r:int64`; `n:num`] THEN
  ASM_REWRITE_TAC[contained; CONTAINED_MODULO_REFL; LE_REFL] THEN
  ASM_MESON_TAC[NONOVERLAPPING_SYM; contained]);;

let NANO_FREE_DISJOINT = prove
 (`!start (limit:int64) sregions fla ssa fl al ss b a k n.
        nano_inv start (fl,al,ss,b) /\ MEM (a,k,n) al /\
        val start <= val limit /\ val b <= val limit /\
        ALL (nonoverlapping (start,val limit - val start)) sregions /\
        ALL (nonoverlapping (fla,8)) sregions /\
        nonoverlapping (fla,8) (start,val limit - val start) /\
        nonoverlapping (ssa,8) (start,val limit - val start) /\
        nonoverlapping (ssa,8) (fla,8)
        ==> contained (a,16) (start,val limit - val start) /\
            (!e z. MEM (e,z) fl
                   ==> contained (e,16) (start,val limit - val start)) /\
            (!x. EX (contained (x,1)) sregions
                 ==> nonoverlapping (x,1) (a,16) /\
                     nonoverlapping (x,1) (fla,8) /\
                     !e z. MEM (e,z) fl ==> nonoverlapping (x,1) (e,16)) /\
            (nonoverlapping (ssa,8) (a,16) /\
             nonoverlapping (ssa,8) (fla,8) /\
             !e z. MEM (e,z) fl ==> nonoverlapping (ssa,8) (e,16)) /\
            (!c j m. MEM (c,j,m) al /\ ~(c = a)
                     ==> nonoverlapping (c,8) (a,16) /\
                         nonoverlapping (c,8) (fla,8) /\
                         (!e z. MEM (e,z) fl ==> nonoverlapping (c,8) (e,16)) /\
                         nonoverlapping (word_add c (word 8),m) (a,16) /\
                         nonoverlapping (word_add c (word 8),m) (fla,8) /\
                         (!e z. MEM (e,z) fl
                                ==> nonoverlapping (word_add c (word 8),m)
                                                   (e,16))) /\
            (nonoverlapping (fla,8) (a,16) /\
             !e z. MEM (e,z) fl ==> nonoverlapping (fla,8) (e,16)) /\
            (!e z. MEM (e,z) fl
                   ==> nonoverlapping (e,16) (a,16) /\
                       nonoverlapping (e,16) (fla,8)) /\
            (!e z e' z'. MEM (e,z) fl /\ MEM (e',z') fl /\ ~(e = e')
                         ==> nonoverlapping (e,16) (e',16))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NANO_INV_MEM) THEN
  FIRST_ASSUM(MAP_EVERY ASSUME_TAC o CONJUNCTS o
    GEN_REWRITE_RULE I [NANO_INV_ALT]) THEN
  MEM_FACTS_TAC `MEM (a:int64,k:num,n:num) al` THEN
  MP_TAC(ISPEC `limit:int64` VAL_BOUND_64) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x:int64 len.
      val(start:int64) <= val x /\ val x + len <= val(limit:int64)
      ==> contained (x,len) (start,val limit - val start)`
  (LABEL_TAC "in") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_CHUNKS THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:int64 len (y:int64) m.
      contained (x,len) (start:int64,val(limit:int64) - val start) /\
      nonoverlapping (y,m) (start,val limit - val start)
      ==> nonoverlapping (x,len) (y,m)`
  (LABEL_TAC "out1") THENL
   [MESON_TAC[NONOVERLAPPING_INSIDE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:int64 len (y:int64) m.
      contained (x,len) (start:int64,val(limit:int64) - val start) /\
      nonoverlapping (y,m) (start,val limit - val start)
      ==> nonoverlapping (y,m) (x,len)`
  (LABEL_TAC "out2") THENL
   [MESON_TAC[NONOVERLAPPING_INSIDE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:int64 len (y:int64) m.
      val x + len <= val(limit:int64) /\ val y + m <= val limit /\
      (val x + len <= val y \/ val y + m <= val x)
      ==> nonoverlapping (x,len) (y,m)`
  (LABEL_TAC "apart") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NONOVERLAPPING_CHUNKS THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `contained (a:int64,16) (start:int64,val(limit:int64) - val start)`
  ASSUME_TAC THENL
   [USE_THEN "in" MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!e z. MEM (e:int64,z:num) fl
          ==> contained (e,16) (start:int64,val(limit:int64) - val start)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MEM_FACTS_TAC `MEM (e:int64,z:num) fl` THEN
    USE_THEN "in" MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  let out_tac =
    let tac l = USE_THEN l MATCH_MP_TAC THEN CONJ_TAC THEN
                FIRST_ASSUM ACCEPT_TAC in
    tac "out1" ORELSE tac "out2" in
  let free_tac =
    MAP_EVERY X_GEN_TAC [`e:int64`; `z:num`] THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o C MATCH_MP (ASSUME `MEM (e:int64,z:num) fl`) o
      check (fun th ->
        length(fst(strip_forall(concl th))) = 2 &&
        can (find_term ((=) `contained:int64#num->int64#num->bool`))
            (concl th))) THEN
    MEM_FACTS_TAC `MEM (e:int64,z:num) fl` in
  REPEAT CONJ_TAC THENL
   [(*** The regions of sbrk are outside the sbrk region ***)

    X_GEN_TAC `x:int64` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `nonoverlapping (x:int64,1) (start:int64,val(limit:int64) - val start) /\
      nonoverlapping (x,1) (fla:int64,8)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC NONOVERLAPPING_REGIONS_BYTE THEN
      EXISTS_TAC `sregions:(int64#num)list` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [out_tac; ALL_TAC] THEN
    free_tac THEN out_tac;

    (*** sbrk_start is outside the sbrk region ***)

    out_tac;
    free_tac THEN out_tac;

    (*** The other allocated chunks ***)

    MAP_EVERY X_GEN_TAC [`c:int64`; `j:num`; `m:num`] THEN STRIP_TAC THEN
    MEM_FACTS_TAC `MEM (c:int64,j:num,m:num) al` THEN
    SUBGOAL_THEN `val(a:int64) + k <= val(c:int64) \/ val c + j <= val a`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o C MATCH_MP
       (CONJ (ASSUME `MEM (a:int64,k:num,n:num) al`)
             (ASSUME `MEM (c:int64,j:num,m:num) al`)) o
       check (fun th -> length(fst(strip_forall(concl th))) = 6)) THEN
      REWRITE_TAC[PAIR_EQ] THEN UNDISCH_TAC `~(c:int64 = a)` THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `val(word_add c (word 8):int64) = val c + 8` ASSUME_TAC THENL
     [MATCH_MP_TAC VAL_WORD_ADD_LT THEN ARITH_FACTS_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `contained (c:int64,8) (start:int64,val(limit:int64) - val start) /\
      contained (word_add c (word 8):int64,m) (start,val limit - val start)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN USE_THEN "in" MATCH_MP_TAC THEN ARITH_FACTS_TAC;
      ALL_TAC] THEN
    REPEAT CONJ_TAC THEN
    TRY(free_tac THEN
        FIRST_ASSUM(ASSUME_TAC o C MATCH_MP
         (CONJ (ASSUME `MEM (c:int64,j:num,m:num) al`)
               (ASSUME `MEM (e:int64,z:num) fl`)) o
         check (fun th -> length(fst(strip_forall(concl th))) = 5))) THEN
    FIRST [out_tac; USE_THEN "apart" MATCH_MP_TAC THEN ARITH_FACTS_TAC];

    (*** free_list is outside the sbrk region ***)

    out_tac;
    free_tac THEN out_tac;

    (*** The free chunks are apart from the freed one ***)

    free_tac THEN
    FIRST_ASSUM(ASSUME_TAC o C MATCH_MP
     (CONJ (ASSUME `MEM (a:int64,k:num,n:num) al`)
           (ASSUME `MEM (e:int64,z:num) fl`)) o
     check (fun th -> length(fst(strip_forall(concl th))) = 5)) THEN
    CONJ_TAC THENL
     [USE_THEN "apart" MATCH_MP_TAC THEN ARITH_FACTS_TAC; out_tac];

    (*** and from each other ***)

    MAP_EVERY X_GEN_TAC [`e:int64`; `z:num`; `e':int64`; `z':num`] THEN
    STRIP_TAC THEN
    MEM_FACTS_TAC `MEM (e:int64,z:num) fl` THEN
    MEM_FACTS_TAC `MEM (e':int64,z':num) fl` THEN
    SUBGOAL_THEN `val(e:int64) + z < val(e':int64) \/ val e' + z' < val e`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPECL [`(e:int64,z:num)`; `(e':int64,z':num)`] o
        MATCH_MP (REWRITE_RULE[IMP_CONJ] PAIRWISE_MEM) o
        check (fun th -> rand(concl th) = `fl:(int64#num)list` &&
                         name_of(fst(strip_comb(concl th))) = "PAIRWISE")) THEN
      REWRITE_TAC[ASSUME `MEM (e:int64,z:num) fl`;
                  ASSUME `MEM (e':int64,z':num) fl`; PAIR_EQ] THEN
      CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
      UNDISCH_TAC `~(e:int64 = e')` THEN MESON_TAC[];
      ALL_TAC] THEN
    USE_THEN "apart" MATCH_MP_TAC THEN ARITH_FACTS_TAC]);;

let NANO_SORTED_APART = prove
 (`!l1 (c:int64) m l2.
        PAIRWISE (\(c:int64,m:num) (d:int64,j:num). val c + m < val d)
                 (APPEND l1 (CONS (c,m) l2))
        ==> (!e z. MEM (e,z) l1 ==> ~(e = c)) /\
            (!e z. MEM (e,z) l2 ==> ~(e = c))`,
  REWRITE_TAC[PAIRWISE_APPEND; PAIRWISE; MEM; GSYM ALL_MEM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN
  MAP_EVERY X_GEN_TAC [`e:int64`; `z:num`] THEN DISCH_TAC THEN
  DISCH_THEN SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`(c:int64,z:num)`; `(c:int64,m:num)`] o
      check (is_forall o concl));
    FIRST_X_ASSUM(MP_TAC o SPEC `(c:int64,z:num)` o
      check (fun th -> is_forall(concl th) &&
                       length(fst(strip_forall(concl th))) = 1))] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
  ARITH_TAC);;

let NANO_FREE_WALK_APART = prove
 (`!l1 (c:int64) m l2 a r n.
        PAIRWISE (\(c:int64,m:num) (d:int64,j:num). val c + m < val d)
                 (APPEND l1 (CONS (c,m) l2)) /\
        (!e z. MEM (e,z) (APPEND l1 (CONS (c,m) l2))
               ==> nonoverlapping (e,16) (a,16) /\
                   nonoverlapping (e,16) (r,n)) /\
        (!e z e' z'. MEM (e,z) (APPEND l1 (CONS (c,m) l2)) /\
                     MEM (e',z') (APPEND l1 (CONS (c,m) l2)) /\ ~(e = e')
                     ==> nonoverlapping (e,16) (e',16))
        ==> (!e z. MEM (e,z) l1
                   ==> nonoverlapping (e,16) (a,16) /\
                       nonoverlapping (e,16) (c,16)) /\
            (!e z. MEM (e,z) l2
                   ==> nonoverlapping (e,16) (a,16) /\
                       nonoverlapping (e,16) (c,16))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP NANO_SORTED_APART) MP_TAC) THEN
  REWRITE_TAC[MEM_APPEND; MEM; PAIR_EQ] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The free list after the call, from the headers that free writes and the   *)
(* parts of the list that it keeps. NANO_FREE_POST_HEAD is the case where    *)
(* (a,k) becomes the head, following nano_link, and NANO_FREE_POST_WALK the  *)
(* case where it goes after (c,m), following nano_place. LISTSEG_CONS_TAC    *)
(* unfolds a goal listseg (read memory s) p q l for a short explicit list l  *)
(* into reads of the headers.                                                *)
(* ------------------------------------------------------------------------- *)

let READ_BYTES64_VAL = prove
 (`!(s:armstate) x n.
        read (memory :> bytes64 x) s = word n /\ n < 2 EXP 64
        ==> val(read (bytes64 x) (read memory s)) = n`,
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT]);;

let NANO_FREE_POST_HEAD = prove
 (`!(s:armstate) a k c m l.
        (if val a + k = val c
         then read (memory :> bytes64 a) s = word(k + m) /\
              read (memory :> bytes64(word_add a (word 8))) s =
              listseg_ptr l (word 0) 0
         else read (memory :> bytes64 a) s = word k /\
              read (memory :> bytes64(word_add a (word 8))) s = c) /\
        listseg (read memory s) c (word 0) (CONS (c,m) l) /\
        ~(a = word 0) /\ k + m < 2 EXP 64
        ==> listseg (read memory s) a (word 0)
                    (nano_link (a,k) (CONS (c,m) l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `k < 2 EXP 64` ASSUME_TAC THENL
   [UNDISCH_TAC `k + m < 2 EXP 64` THEN ARITH_TAC; ALL_TAC] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN
  REWRITE_TAC[nano_link] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LISTSEG_CONS] THEN
  ASM_SIMP_TAC[READ_BYTES64_VAL] THEN
  ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    try fst(dest_const(fst(strip_comb(concl th)))) = "listseg"
    with Failure _ -> false)) THEN
  REWRITE_TAC[LISTSEG_CONS; READ_COMPONENT_COMPOSE] THEN
  MESON_TAC[LISTSEG_HEAD]);;

let LISTSEG_CONS_TAC =
  RULE_ASSUM_TAC(REWRITE_RULE[LISTSEG_CONS; GSYM READ_COMPONENT_COMPOSE]) THEN
  REWRITE_TAC[LISTSEG_CONS; LISTSEG_SING; LISTSEG_NIL] THEN
  ASM_SIMP_TAC[READ_BYTES64_VAL] THEN
  ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE];;

let NANO_FREE_POST_WALK = prove
 (`!(s:armstate) head l1 c m a k l2.
        listseg (read memory s) head c l1 /\
        listseg (read memory s) (listseg_ptr l2 (word 0) 0) (word 0) l2 /\
        (if val c + m = val a then
           if ~(l2 = []) /\ val a + k = val(FST(HD l2)) then
             read (memory :> bytes64 c) s = word(m + k + SND(HD l2)) /\
             read (memory :> bytes64(word_add c (word 8))) s =
             listseg_ptr (TL l2) (word 0) 0
           else
             read (memory :> bytes64 c) s = word(m + k) /\
             read (memory :> bytes64(word_add c (word 8))) s =
             listseg_ptr l2 (word 0) 0
         else
           read (memory :> bytes64 c) s = word m /\
           read (memory :> bytes64(word_add c (word 8))) s = a /\
           (if ~(l2 = []) /\ val a + k = val(FST(HD l2)) then
              read (memory :> bytes64 a) s = word(k + SND(HD l2)) /\
              read (memory :> bytes64(word_add a (word 8))) s =
              listseg_ptr (TL l2) (word 0) 0
            else
              read (memory :> bytes64 a) s = word k /\
              read (memory :> bytes64(word_add a (word 8))) s =
              listseg_ptr l2 (word 0) 0)) /\
        ~(c = word 0) /\ ~(a = word 0) /\
        val c + m <= val a /\ val a + k < 2 EXP 64 /\
        (~(l2 = []) ==> val(FST(HD l2)) + SND(HD l2) < 2 EXP 64)
        ==> listseg (read memory s) head (word 0)
                    (APPEND l1 (nano_place (c,m) (a,k) l2))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[LISTSEG_APPEND] THEN EXISTS_TAC `c:int64` THEN
  ASM_REWRITE_TAC[nano_place] THEN
  SUBGOAL_THEN `~(val(a:int64) < val(c:int64) + m)`
   (fun th -> REWRITE_TAC[th])
  THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC
   (X_CHOOSE_THEN `d:int64` (X_CHOOSE_THEN `j:num`
     (X_CHOOSE_THEN `t:(int64#num)list` SUBST_ALL_TAC)))
   (ISPEC `l2:(int64#num)list` LIST_PAIR_CASES) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NOT_CONS_NIL; HD; TL; LISTSEG_PTR_CLAUSES]) THEN
  REWRITE_TAC[nano_link] THEN
  ASM_CASES_TAC `val(c:int64) + m = val(a:int64)` THEN
  FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [(*** Merged into (c,m), nothing after ***)

    SUBGOAL_THEN `m + k < 2 EXP 64` ASSUME_TAC THENL
     [ASM_ARITH_TAC; LISTSEG_CONS_TAC];

    (*** Linked after (c,m), nothing after ***)

    SUBGOAL_THEN `m < 2 EXP 64 /\ k < 2 EXP 64` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; LISTSEG_CONS_TAC];

    (*** Merged into (c,m), with (d,j) after ***)

    SUBGOAL_THEN
     `listseg (read memory s) (listseg_ptr t (word 0) 0) (word 0) t`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o check (fun th ->
        try fst(dest_const(fst(strip_comb(concl th)))) = "listseg" &&
            rand(rator(rator(concl th))) = `d:int64`
        with Failure _ -> false)) THEN
      REWRITE_TAC[LISTSEG_CONS] THEN MESON_TAC[LISTSEG_HEAD];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `val(c:int64) + m + k = val(d:int64) <=> val(a:int64) + k = val d`
    SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `val(a:int64) + k = val(d:int64)` THEN
    FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
     [SUBGOAL_THEN `(m + k) + j < 2 EXP 64` ASSUME_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ADD_ASSOC]) THEN LISTSEG_CONS_TAC;
      SUBGOAL_THEN `m + k < 2 EXP 64` ASSUME_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      LISTSEG_CONS_TAC];

    (*** Linked after (c,m), with (d,j) after ***)

    SUBGOAL_THEN
     `listseg (read memory s) (listseg_ptr t (word 0) 0) (word 0) t`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o check (fun th ->
        try fst(dest_const(fst(strip_comb(concl th)))) = "listseg" &&
            rand(rator(rator(concl th))) = `d:int64`
        with Failure _ -> false)) THEN
      REWRITE_TAC[LISTSEG_CONS] THEN MESON_TAC[LISTSEG_HEAD];
      ALL_TAC] THEN
    SUBGOAL_THEN `m < 2 EXP 64 /\ k < 2 EXP 64` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `val(a:int64) + k = val(d:int64)` THEN
    FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
     [SUBGOAL_THEN `k + j < 2 EXP 64` ASSUME_TAC THENL
       [ASM_ARITH_TAC; LISTSEG_CONS_TAC];
      LISTSEG_CONS_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The contract gives the contents ev of the region (ea,el) at the image,    *)
(* and the code is the first nano_size bytes of it.                          *)
(* ------------------------------------------------------------------------- *)

let NANO_FREE_LOADED = prove
 (`!pc el ev (s:armstate).
        aligned 4096 (word pc:int64) /\ nano_size <= el /\
        ev MOD 2 EXP (8 * nano_size) = num_of_bytelist newlib_nano_mc /\
        read (memory :> bytes(word pc,el)) s = ev
        ==> aligned_bytes_loaded s (word pc) newlib_nano_mc`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) (ASSUME_TAC o SYM)))) THEN
  REWRITE_TAC[aligned_bytes_loaded; bytes_loaded; READ_BYTELIST_EQ_BYTES;
              LENGTH_NEWLIB_NANO_MC] THEN
  ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_MOD] THEN CONJ_TAC THENL
   [UNDISCH_TAC `aligned 4096 (word pc:int64)` THEN
    REWRITE_TAC[aligned] THEN STRIP_TAC THEN
    MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `4096` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC DIVIDES_CONV;
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[PAIR_EQ] THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Steps shared by the cases of the main proof. NANO_FREE_PRE_TAC starts the *)
(* precondition goal: it unfolds heap_repr, gets the code from the contents  *)
(* of the image, and gets the header of (a,k) and the headers of the other   *)
(* allocated chunks from those of all allocated chunks. NANO_FREE_COMMON_TAC *)
(* [r; n] carries the break, sbrk_start, the headers of the other allocated  *)
(* chunks and the client's blocks over the frame of a code lemma that writes *)
(* (a,16) and (r,n). In the walk (r,n) is the header (c,16), which is one of *)
(* the free chunks; the disjointness facts for it come from those for all    *)
(* free chunks, at (c,m).                                                    *)
(* ------------------------------------------------------------------------- *)

let NANO_FREE_PRE_TAC =
  let is_all_al th =
    try let c = concl th in
        fst(dest_const(fst(strip_comb c))) = "ALL" &&
        rand c = `al:(int64#num#num)list`
    with Failure _ -> false in
  X_GEN_TAC `s:armstate` THEN REWRITE_TAC[nano_repr] THEN STRIP_TAC THEN
  SUBGOAL_THEN `aligned_bytes_loaded s (word pc) newlib_nano_mc`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NANO_FREE_LOADED THEN
    MAP_EVERY EXISTS_TAC [`el:num`; `ev:num`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes64 a) s = word k` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `(a:int64,k:num,n:num)` o
      GEN_REWRITE_RULE I [GSYM ALL_MEM] o check is_all_al) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ALL (\(c,j,m:num). read (memory :> bytes64 c) s = word j)
        (al':(int64#num#num)list)`
  ASSUME_TAC THENL
   [EXPAND_TAC "al'" THEN REWRITE_TAC[ALL_FILTER] THEN
    FIRST_ASSUM(MP_TAC o check is_all_al) THEN
    MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[];;

let NANO_FREE_COMMON_TAC rn =
  MATCH_MP_TAC NANO_FREE_FRAME_COMMON THEN
  MAP_EVERY EXISTS_TAC
   ([`sregions:(int64#num)list`; `start:int64`; `limit:int64`; `a:int64`] @
    rn @ [`s:armstate`]) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:int64` THEN
    DISCH_THEN(fun th -> FIRST_ASSUM(fun ath -> MP_TAC(MATCH_MP ath th)));
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> USE_THEN "hdr" (fun hth -> MP_TAC(MATCH_MP hth th)));
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> USE_THEN "blk" (fun hth -> MP_TAC(MATCH_MP hth th)))]
  THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    REWRITE_TAC ths THEN MATCH_MP_TAC(last ths) THEN
    EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The main theorem. The hypotheses keep free_list and sbrk_start apart from *)
(* the sbrk region and free_list apart from the regions of sbrk; the         *)
(* contract itself keeps the image apart from all the owned regions.         *)
(* free_contract only allows p to be 0 or a live block (D4), so the proof    *)
(* splits on p. For p = 0 free returns at once. Otherwise p = a + 8 for an   *)
(* allocated chunk (a,k,n), and the proof splits on the shape of the free    *)
(* list. In each case ENSURES_FRAME_INVARIANT_SUBSUMED reduces the contract  *)
(* to the code lemma, with an invariant that holds what the code lemma does  *)
(* not mention: the break, sbrk_start, the headers of the other allocated    *)
(* chunks, the client's blocks, and in the walk the parts of the free list   *)
(* before and after (c,m).                                                   *)
(* ------------------------------------------------------------------------- *)

let NANO_FREE_CORRECT = prove
 (`!pc el ev sk errno sregions start limit brk_repr.
        aligned 4096 (word pc:int64) /\
        nano_size <= el /\
        ev MOD 2 EXP (8 * nano_size) = num_of_bytelist newlib_nano_mc /\
        sbrk_model sregions start limit brk_repr /\
        nonoverlapping (word(pc + nano_free_list),8)
                       (start,val limit - val start) /\
        nonoverlapping (word(pc + nano_sbrk_start),8)
                       (start,val limit - val start) /\
        ALL (nonoverlapping (word(pc + nano_free_list),8)) sregions
        ==> free_contract (word(pc + nano_fn_free)) (word pc) el ev sk
             (nano_regions (word(pc + nano_free_list))
                           (word(pc + nano_sbrk_start)) errno sregions
                           start limit)
             (nano_repr (word(pc + nano_free_list))
                        (word(pc + nano_sbrk_start)) start brk_repr)
             nano_live nano_free`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[free_contract; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`fl:(int64#num)list`; `al:(int64#num#num)list`; `ss:int64`; `b:int64`;
    `p:int64`; `cont:int64#num->num`; `stackpointer:int64`;
    `returnaddress:int64`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
    (STRIP_ASSUME_TAC o REWRITE_RULE[nano_regions; APPEND; ALL])
    (CONJUNCTS_THEN2 (K ALL_TAC)
      (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [sbrk_model]) THEN
  SUBGOAL_THEN
   `nonoverlapping (word pc:int64,nano_size)
                   (start,val(limit:int64) - val start)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
    MAP_EVERY EXISTS_TAC
     [`word pc:int64`; `el:num`; `start:int64`;
      `val(limit:int64) - val(start:int64)`] THEN
    ASM_REWRITE_TAC[contained; CONTAINED_MODULO_REFL; LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nonoverlapping (word(pc + nano_sbrk_start):int64,8)
                   (word(pc + nano_free_list),8)`
  ASSUME_TAC THENL
   [REWRITE_TAC[WORD_ADD] THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN2 SUBST_ALL_TAC MP_TAC o
    check (is_disj o concl)) THENL
   [(*** p = 0: free returns at once and nothing changes ***)

    REWRITE_TAC[nano_free] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC ENSURES_FRAME_INVARIANT_SUBSUMED THEN
    MAP_EVERY EXISTS_TAC
     [`\s. aligned_bytes_loaded s (word pc) newlib_nano_mc /\
           read PC s = word(pc + nano_fn_free) /\
           read X30 s = returnaddress /\ C_ARGUMENTS [word 0] s`;
      `\s. read PC s = returnaddress`;
      `MAYCHANGE [PC] ,, MAYCHANGE [events]`;
      `\s. nano_repr (word(pc + nano_free_list))
                     (word(pc + nano_sbrk_start)) start brk_repr
                     (fl,al,ss,b) s /\
           ALL (\b. read (memory :> bytes b) s = cont b)
               (nano_live (fl,al,ss,b))`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[nano_regions; MAP_APPEND; MAYCHANGE_APPEND; MAP;
                  SEQ_ASSOC] THEN
      MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN
      REWRITE_TAC[SUBSUMED_ID_MAYCHANGE_MEMORY_BYTES] THEN
      REWRITE_TAC[GSYM SEQ_ASSOC; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                  SOME_FLAGS] THEN
      SUBSUMED_MAYCHANGE_TAC;
      X_GEN_TAC `s:armstate` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NANO_FREE_LOADED THEN
      MAP_EVERY EXISTS_TAC [`el:num`; `ev:num`] THEN ASM_REWRITE_TAC[];
      SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
      REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAYCHANGE_PC_EVENTS_MEMORY) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NANO_REPR_MEMORY_EQ THEN
        MAP_EVERY EXISTS_TAC
         [`sregions:(int64#num)list`; `limit:int64`; `s:armstate`] THEN
        ASM_REWRITE_TAC[];
        FIRST_X_ASSUM(MP_TAC o check (fun th ->
          try fst(dest_const(fst(strip_comb(concl th)))) = "ALL"
          with Failure _ -> false)) THEN
        ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE]];
      REWRITE_TAC[C_ARGUMENTS] THEN ENSURES_INIT_TAC "s0" THEN
      ARM_STEPS_TAC NEWLIB_NANO_EXEC (1--2) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]];

    ALL_TAC] THEN

  (*** p = a + 8 for an allocated chunk (a,k,n) ***)

  DISCH_THEN(X_CHOOSE_THEN `n0:num` (MP_TAC o
    REWRITE_RULE[nano_live; MEM_MAP; EXISTS_PAIR_THM; PAIR_EQ])) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int64` (X_CHOOSE_THEN `k:num`
   (X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 SUBST_ALL_TAC (K ALL_TAC)))))) THEN
  MATCH_MP_TAC ENSURES_PRECONDITION_FACT THEN
  EXISTS_TAC
   `nano_inv start (fl,al,ss,b) /\
    val(start:int64) <= val(b:int64) /\ val b <= val(limit:int64)` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:armstate` THEN REWRITE_TAC[nano_repr] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `s:armstate` THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN

  (*** The abstract state after the call ***)

  REWRITE_TAC[MATCH_MP NANO_FREE_CHUNK
   (CONJ (ASSUME `nano_inv start (fl,al,ss,b)`)
         (ASSUME `MEM (a:int64,k:num,n:num) al`))] THEN
  SUBGOAL_THEN
   `nano_inv start (nano_insert (a,k) fl,
                    FILTER (\(c,k,n). ~(c = a)) al,ss,b)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`start:int64`; `fl:(int64#num)list`;
                   `al:(int64#num#num)list`; `ss:int64`; `b:int64`;
                   `word_add a (word 8):int64`] NANO_INV_FREE) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MATCH_MP NANO_FREE_CHUNK
     (CONJ (ASSUME `nano_inv start (fl,al,ss,b)`)
           (ASSUME `MEM (a:int64,k:num,n:num) al`))];
    ALL_TAC] THEN
  REWRITE_TAC[nano_live] THEN
  ABBREV_TAC
   `al' = FILTER (\(c,k,n). ~(c = a)) (al:(int64#num#num)list)` THEN
  ABBREV_TAC
   `live' = MAP (\(a,k,n). word_add a (word 8),n)
                (al':(int64#num#num)list)` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NANO_INV_MEM o check (fun th ->
    concl th = `nano_inv start (fl,al,ss,b)`)) THEN
  MEM_FACTS_TAC `MEM (a:int64,k:num,n:num) al` THEN
  MP_TAC(ISPEC `limit:int64` VAL_BOUND_64) THEN DISCH_TAC THEN

  (*** Facts about the freed chunk and the disjointness of everything ***)

  SUBGOAL_THEN `~(val(a:int64) = 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC NANO_INV_ALLOC_NONZERO THEN
    MAP_EVERY EXISTS_TAC
     [`start:int64`; `fl:(int64#num)list`; `al:(int64#num#num)list`;
      `ss:int64`; `b:int64`; `k:num`; `n:num`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word_add a (word 8):int64) = val a + 8` ASSUME_TAC THENL
   [MATCH_MP_TAC VAL_WORD_ADD_LT THEN ARITH_FACTS_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(word_add a (word 8):int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`start:int64`; `limit:int64`; `sregions:(int64#num)list`;
                 `word(pc + nano_free_list):int64`;
                 `word(pc + nano_sbrk_start):int64`;
                 `fl:(int64#num)list`; `al:(int64#num#num)list`; `ss:int64`;
                 `b:int64`; `a:int64`; `k:num`; `n:num`]
         NANO_FREE_DISJOINT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!c j m. MEM (c:int64,j:num,m:num) al' ==> MEM (c,j,m) al /\ ~(c = a)`
  ASSUME_TAC THENL
   [EXPAND_TAC "al'" THEN REWRITE_TAC[MEM_FILTER] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x len. MEM (x:int64,len:num) live'
            ==> ?c j. MEM (c:int64,j:num,len) al' /\
                      x = word_add c (word 8)`
  ASSUME_TAC THENL
   [EXPAND_TAC "live'" THEN
    REWRITE_TAC[MEM_MAP; EXISTS_PAIR_THM; PAIR_EQ] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nonoverlapping (word pc:int64,nano_size) (a,16) /\
    !e z. MEM (e,z:num) fl
          ==> nonoverlapping (word pc:int64,nano_size) (e,16)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`a:int64`; `16`; `word pc:int64`; `nano_size:num`;
                     `start:int64`; `val(limit:int64) - val(start:int64)`]
        NONOVERLAPPING_INSIDE) THEN
      ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o C MATCH_MP (ASSUME `MEM (e:int64,z:num) fl`) o
        check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `contained:int64#num->int64#num->bool`))
              (concl th))) THEN
      MP_TAC(ISPECL [`e:int64`; `16`; `word pc:int64`; `nano_size:num`;
                     `start:int64`; `val(limit:int64) - val(start:int64)`]
        NONOVERLAPPING_INSIDE) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c j m. MEM (c:int64,j:num,m:num) al'
            ==> nonoverlapping (c,8) (a:int64,16) /\
                nonoverlapping (c,8) (word(pc + nano_free_list):int64,8) /\
                (!e z. MEM (e,z:num) fl ==> nonoverlapping (c,8) (e,16))`
  (LABEL_TAC "hdr") THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> MP_TAC(MATCH_MP (ASSUME
     `!c j m. MEM (c:int64,j:num,m:num) al' ==> MEM (c,j,m) al /\ ~(c = a)`)
     th)) THEN
    DISCH_THEN(fun th -> FIRST_ASSUM(fun ath -> MP_TAC(MATCH_MP ath th))) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x len. MEM (x:int64,len:num) live'
            ==> nonoverlapping (x,len) (a:int64,16) /\
                nonoverlapping (x,len) (word(pc + nano_free_list):int64,8) /\
                (!e z. MEM (e,z:num) fl ==> nonoverlapping (x,len) (e,16))`
  (LABEL_TAC "blk") THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> MP_TAC(MATCH_MP (ASSUME
     `!x len. MEM (x:int64,len:num) live'
              ==> ?c j. MEM (c:int64,j:num,len) al' /\
                        x = word_add c (word 8)`) th)) THEN
    DISCH_THEN(X_CHOOSE_THEN `c:int64` (X_CHOOSE_THEN `j:num`
     (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC))) THEN
    DISCH_THEN(fun th -> MP_TAC(MATCH_MP (ASSUME
     `!c j m. MEM (c:int64,j:num,m:num) al' ==> MEM (c,j,m) al /\ ~(c = a)`)
     th)) THEN
    DISCH_THEN(fun th -> FIRST_ASSUM(fun ath -> MP_TAC(MATCH_MP ath th))) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:int64`; `fl:(int64#num)list`] NANO_FREE_SHAPES) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN MP_TAC) THENL
   [(*** The free list is empty ***)

    DISCH_THEN SUBST_ALL_TAC THEN
    MATCH_MP_TAC ENSURES_FRAME_INVARIANT_SUBSUMED THEN
    MAP_EVERY EXISTS_TAC
     [`\s. aligned_bytes_loaded s (word pc) newlib_nano_mc /\
           read PC s = word(pc + nano_fn_free) /\
           read X30 s = returnaddress /\
           C_ARGUMENTS [word_add a (word 8)] s /\
           read (memory :> bytes64(word(pc + nano_free_list))) s =
           word 0 /\
           read (memory :> bytes64 a) s = word k`;
      `\s. read PC s = returnaddress /\
           read (memory :> bytes64(word(pc + nano_free_list))) s = a /\
           read (memory :> bytes64 a) s = word k /\
           read (memory :> bytes64(word_add a (word 8))) s = word 0`;
      `MAYCHANGE [PC; X0; X1; X2; X3; X4; X5] ,, MAYCHANGE SOME_FLAGS ,,
       MAYCHANGE [memory :> bytes(a,16);
                  memory :> bytes(word(pc + nano_free_list),8)] ,,
       MAYCHANGE [events]`;
      `\s. (brk_repr:int64->armstate->bool) b s /\
           read (memory :> bytes64(word(pc + nano_sbrk_start))) s = ss /\
           ALL (\(c,j,m:num). read (memory :> bytes64 c) s = word j)
               (al':(int64#num#num)list) /\
           ALL (\x. read (memory :> bytes x) s = cont x) live'`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NANO_FREE_SUBSUMED THEN ASM_REWRITE_TAC[] THEN
      DISJ1_TAC THEN REWRITE_TAC[contained; CONTAINED_MODULO_REFL; LE_REFL];
      NANO_FREE_PRE_TAC THEN ASM_REWRITE_TAC[LISTSEG_NIL] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[LISTSEG_NIL]) THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `s:armstate` THEN REWRITE_TAC[nano_repr] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[nano_insert; LISTSEG_SING; GSYM VAL_EQ_0] THEN
      SUBGOAL_THEN `k < 2 EXP 64` ASSUME_TAC THENL
       [UNDISCH_TAC `k < 2 EXP 63` THEN ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[READ_BYTES64_VAL] THEN
      ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
      REWRITE_TAC[VAL_WORD_0];
      MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
      REWRITE_TAC[] THEN STRIP_TAC THEN
      NANO_FREE_COMMON_TAC [`word(pc + nano_free_list):int64`; `8`];
      MATCH_MP_TAC NANO_FREE_EMPTY_LIST THEN ASM_REWRITE_TAC[]];

    (*** The freed chunk goes before the head (c,m) ***)

    DISCH_THEN(X_CHOOSE_THEN `c:int64` (X_CHOOSE_THEN `m:num`
     (X_CHOOSE_THEN `l:(int64#num)list` (CONJUNCTS_THEN2 SUBST_ALL_TAC
       ASSUME_TAC)))) THEN
    SUBGOAL_THEN `MEM (c:int64,m:num) (CONS (c,m) l)` ASSUME_TAC THENL
     [REWRITE_TAC[MEM]; ALL_TAC] THEN
    MEM_FACTS_TAC `MEM (c:int64,m:num) (CONS (c,m) l)` THEN
    SUBGOAL_THEN `val(a:int64) + k <= val(c:int64)` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o C MATCH_MP
       (CONJ (ASSUME `MEM (a:int64,k:num,n:num) al`)
             (ASSUME `MEM (c:int64,m:num) (CONS (c,m) l)`)) o
       check (fun th -> length(fst(strip_forall(concl th))) = 5)) THEN
      UNDISCH_TAC `val(a:int64) < val(c:int64)` THEN ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC ENSURES_FRAME_INVARIANT_SUBSUMED THEN
    MAP_EVERY EXISTS_TAC
     [`\s. aligned_bytes_loaded s (word pc) newlib_nano_mc /\
           read PC s = word(pc + nano_fn_free) /\
           read X30 s = returnaddress /\
           C_ARGUMENTS [word_add a (word 8)] s /\
           read (memory :> bytes64(word(pc + nano_free_list))) s = c /\
           read (memory :> bytes64 a) s = word k /\
           read (memory :> bytes64 c) s = word m /\
           read (memory :> bytes64(word_add c (word 8))) s =
           listseg_ptr l (word 0) 0`;
      `\s. read PC s = returnaddress /\
           read (memory :> bytes64(word(pc + nano_free_list))) s = a /\
           (if val a + k = val c
            then read (memory :> bytes64 a) s = word(k + m) /\
                 read (memory :> bytes64(word_add a (word 8))) s =
                 listseg_ptr l (word 0) 0
            else read (memory :> bytes64 a) s = word k /\
                 read (memory :> bytes64(word_add a (word 8))) s = c)`;
      `MAYCHANGE [PC; X0; X1; X2; X3; X4; X5] ,, MAYCHANGE SOME_FLAGS ,,
       MAYCHANGE [memory :> bytes(a,16);
                  memory :> bytes(word(pc + nano_free_list),8)] ,,
       MAYCHANGE [events]`;
      `\s. (brk_repr:int64->armstate->bool) b s /\
           read (memory :> bytes64(word(pc + nano_sbrk_start))) s = ss /\
           ALL (\(c,j,m:num). read (memory :> bytes64 c) s = word j)
               (al':(int64#num#num)list) /\
           ALL (\x. read (memory :> bytes x) s = cont x) live' /\
           listseg (read memory s) c (word 0) (CONS (c,m) l)`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NANO_FREE_SUBSUMED THEN ASM_REWRITE_TAC[] THEN
      DISJ1_TAC THEN REWRITE_TAC[contained; CONTAINED_MODULO_REFL; LE_REFL];
      NANO_FREE_PRE_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP LISTSEG_HEAD o check (fun th ->
        try fst(dest_const(fst(strip_comb(concl th)))) = "listseg"
        with Failure _ -> false)) THEN
      REWRITE_TAC[LISTSEG_PTR_CLAUSES] THEN DISCH_TAC THEN
      MP_TAC(REWRITE_RULE[APPEND] (ISPECL
       [`memory:(armstate,int64->byte)component`; `s:armstate`;
        `read (memory :> bytes64 (word(pc + nano_free_list))) s`;
        `word 0:int64`; `[]:(int64#num)list`; `c:int64`; `m:num`;
        `l:(int64#num)list`] LISTSEG_NODE_READS)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        try fst(dest_const(fst(strip_comb(concl th)))) = "listseg"
        with Failure _ -> false)) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `s:armstate` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
      REWRITE_TAC[nano_repr] THEN ASM_REWRITE_TAC[] THEN
      ASM_REWRITE_TAC[nano_insert] THEN
      MATCH_MP_TAC NANO_FREE_POST_HEAD THEN ASM_REWRITE_TAC[GSYM VAL_EQ_0] THEN
      ARITH_FACTS_TAC;
      MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
      REWRITE_TAC[] THEN STRIP_TAC THEN
      MATCH_MP_TAC(TAUT `(p1 /\ p2 /\ p3 /\ p4) /\ p5
                         ==> p1 /\ p2 /\ p3 /\ p4 /\ p5`) THEN
      CONJ_TAC THENL
       [NANO_FREE_COMMON_TAC [`word(pc + nano_free_list):int64`; `8`];
        MATCH_MP_TAC NANO_FREE_FRAME_LISTSEG THEN
        MAP_EVERY EXISTS_TAC
         [`a:int64`; `word(pc + nano_free_list):int64`; `8`;
          `s:armstate`] THEN
        ASM_REWRITE_TAC[]];
      MATCH_MP_TAC NANO_FREE_BEFORE_HEAD THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN TRY ARITH_FACTS_TAC THEN
      ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
      MP_TAC(SPECL [`c:int64`; `m:num`] (ASSUME
       `!e z. MEM (e,z) (CONS (c:int64,m:num) l)
              ==> nonoverlapping (e,16) (a:int64,16) /\
                  nonoverlapping (e,16)
                                 (word(pc + nano_free_list):int64,8)`)) THEN
      REWRITE_TAC[MEM] THEN SIMP_TAC[]];

    (*** free walks the list to (c,m) and links the chunk after it ***)

    DISCH_THEN(X_CHOOSE_THEN `l1:(int64#num)list` (X_CHOOSE_THEN `c:int64`
     (X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `l2:(int64#num)list`
       (CONJUNCTS_THEN2 SUBST_ALL_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
           ASSUME_TAC))))))) THEN
    SUBGOAL_THEN `MEM (c:int64,m:num) (APPEND l1 (CONS (c,m) l2))`
    ASSUME_TAC THENL [REWRITE_TAC[MEM_APPEND; MEM]; ALL_TAC] THEN
    MEM_FACTS_TAC `MEM (c:int64,m:num) (APPEND l1 (CONS (c,m) l2))` THEN
    SUBGOAL_THEN `val(c:int64) + m <= val(a:int64)` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o C MATCH_MP
       (CONJ (ASSUME `MEM (a:int64,k:num,n:num) al`)
             (ASSUME `MEM (c:int64,m:num) (APPEND l1 (CONS (c,m) l2))`)) o
       check (fun th -> length(fst(strip_forall(concl th))) = 5)) THEN
      MAP_EVERY UNDISCH_TAC [`val(c:int64) <= val(a:int64)`; `16 <= k`] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(l2:(int64#num)list = [])
      ==> MEM (FST(HD l2),SND(HD l2)) (APPEND l1 (CONS (c:int64,m:num) l2)) /\
          val(a:int64) < val(FST(HD l2))`
    ASSUME_TAC THENL
     [DISCH_TAC THEN CONJ_TAC THENL
       [REWRITE_TAC[MEM_APPEND; MEM] THEN ASM_SIMP_TAC[MEM_HD];
        FIRST_X_ASSUM(MP_TAC o check (fun th -> is_disj(concl th) &&
          can (find_term ((=) `l2:(int64#num)list`)) (concl th))) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(l2:(int64#num)list = [])
      ==> val(FST(HD l2)) + SND(HD l2) <= val(b:int64) /\
          val(a:int64) + k <= val(FST(HD l2)) /\
          nonoverlapping (c:int64,16) (FST(HD l2),16)`
    ASSUME_TAC THENL
     [DISCH_TAC THEN
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP
        (ASSUME `~(l2:(int64#num)list = [])`) o check (fun th ->
          is_imp(concl th) &&
          lhand(concl th) = `~(l2:(int64#num)list = [])` &&
          can (find_term ((=) `MEM:int64#num->(int64#num)list->bool`))
              (concl th))) THEN
      MEM_FACTS_TAC
       `MEM (FST(HD l2):int64,SND(HD l2):num) (APPEND l1 (CONS (c,m) l2))` THEN
      SUBGOAL_THEN `val(a:int64) + k <= val(FST(HD(l2:(int64#num)list)))`
      ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o C MATCH_MP
         (CONJ (ASSUME `MEM (a:int64,k:num,n:num) al`)
               (ASSUME `MEM (FST(HD l2):int64,SND(HD l2):num)
                            (APPEND l1 (CONS (c,m) l2))`)) o
         check (fun th -> length(fst(strip_forall(concl th))) = 5)) THEN
        UNDISCH_TAC `val(a:int64) < val(FST(HD(l2:(int64#num)list)))` THEN
        ARITH_TAC;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        length(fst(strip_forall(concl th))) = 4)) THEN
      MAP_EVERY EXISTS_TAC [`m:num`; `SND(HD(l2:(int64#num)list))`] THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN
      UNDISCH_TAC `val(a:int64) < val(FST(HD(l2:(int64#num)list)))` THEN
      UNDISCH_TAC `val(c:int64) <= val(a:int64)` THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC ENSURES_FRAME_INVARIANT_SUBSUMED THEN
    MAP_EVERY EXISTS_TAC
     [`\s. aligned_bytes_loaded s (word pc) newlib_nano_mc /\
           read PC s = word(pc + nano_fn_free) /\
           read X30 s = returnaddress /\
           C_ARGUMENTS [word_add a (word 8)] s /\
           read (memory :> bytes64(word(pc + nano_free_list))) s =
           listseg_ptr (APPEND l1 (CONS (c,m) l2)) (word 0) 0 /\
           listseg (read memory s)
                   (listseg_ptr (APPEND l1 (CONS (c,m) l2)) (word 0) 0)
                   (word 0) (APPEND l1 (CONS (c,m) l2)) /\
           read (memory :> bytes64 a) s = word k`;
      `\s. read PC s = returnaddress /\
           (if val c + m = val a then
              if ~(l2 = []) /\ val a + k = val(FST(HD l2)) then
                read (memory :> bytes64 c) s = word(m + k + SND(HD l2)) /\
                read (memory :> bytes64(word_add c (word 8))) s =
                listseg_ptr (TL l2) (word 0) 0
              else
                read (memory :> bytes64 c) s = word(m + k) /\
                read (memory :> bytes64(word_add c (word 8))) s =
                listseg_ptr l2 (word 0) 0
            else
              read (memory :> bytes64 c) s = word m /\
              read (memory :> bytes64(word_add c (word 8))) s = a /\
              (if ~(l2 = []) /\ val a + k = val(FST(HD l2)) then
                 read (memory :> bytes64 a) s = word(k + SND(HD l2)) /\
                 read (memory :> bytes64(word_add a (word 8))) s =
                 listseg_ptr (TL l2) (word 0) 0
               else
                 read (memory :> bytes64 a) s = word k /\
                 read (memory :> bytes64(word_add a (word 8))) s =
                 listseg_ptr l2 (word 0) 0))`;
      `MAYCHANGE [PC; X0; X1; X2; X3; X4; X5] ,, MAYCHANGE SOME_FLAGS ,,
       MAYCHANGE [memory :> bytes(a,16); memory :> bytes(c,16)] ,,
       MAYCHANGE [events]`;
      `\s. (brk_repr:int64->armstate->bool) b s /\
           read (memory :> bytes64(word(pc + nano_sbrk_start))) s = ss /\
           ALL (\(c,j,m:num). read (memory :> bytes64 c) s = word j)
               (al':(int64#num#num)list) /\
           ALL (\x. read (memory :> bytes x) s = cont x) live' /\
           read (memory :> bytes64(word(pc + nano_free_list))) s =
           listseg_ptr (APPEND l1 (CONS (c,m) l2)) (word 0) 0 /\
           listseg (read memory s)
                   (listseg_ptr (APPEND l1 (CONS (c,m) l2)) (word 0) 0)
                   c l1 /\
           listseg (read memory s) (listseg_ptr l2 (word 0) 0) (word 0)
                   l2`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NANO_FREE_SUBSUMED THEN ASM_REWRITE_TAC[] THEN
      DISJ2_TAC THEN
      MATCH_MP_TAC(ASSUME
       `!e z. MEM (e,z) (APPEND l1 (CONS (c:int64,m:num) l2))
              ==> contained (e,16) (start:int64,val(limit:int64) - val start)`)
      THEN EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[];

      (*** The free list splits at (c,m) into l1, (c,m) and l2 ***)

      NANO_FREE_PRE_TAC THEN
      FIRST_X_ASSUM((fun th ->
        let hd = MATCH_MP LISTSEG_HEAD th in
        ASSUME_TAC hd THEN ASSUME_TAC(REWRITE_RULE[hd] th)) o
        check (can (term_match [] `listseg mm p q l`) o concl)) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LISTSEG_APPEND_CONS] o
        check (can (term_match [] `listseg mm p q l`) o concl)) THEN
      REWRITE_TAC[LISTSEG_CONS] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th] THEN
        MP_TAC(CONJUNCT2 th)) THEN
      DISCH_THEN(fun th -> let ls = last(CONJUNCTS th) in
        REWRITE_TAC[REWRITE_RULE[MATCH_MP LISTSEG_HEAD ls] ls]);

      (*** The new list is l1, then nano_place (c,m) (a,k) l2 ***)

      X_GEN_TAC `s:armstate` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
      REWRITE_TAC[nano_repr] THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `ALL (\x. val(FST x) <= val(a:int64)) (APPEND l1 [c:int64,m:num])`
      ASSUME_TAC THENL
       [ASM_REWRITE_TAC[ALL_APPEND; ALL]; ALL_TAC] THEN
      ASM_SIMP_TAC[NANO_INSERT_WALK] THEN
      MATCH_MP_TAC NANO_FREE_POST_WALK THEN
      ASM_REWRITE_TAC[GSYM VAL_EQ_0] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC NANO_INV_FREE_NONZERO THEN
        MAP_EVERY EXISTS_TAC
         [`start:int64`; `APPEND l1 (CONS (c:int64,m:num) l2)`;
          `al:(int64#num#num)list`; `ss:int64`; `b:int64`; `m:num`] THEN
        ASM_REWRITE_TAC[];
        ARITH_FACTS_TAC;
        DISCH_TAC THEN
        FIRST_X_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP
          (ASSUME `~(l2:(int64#num)list = [])`) o check (fun th ->
            is_imp(concl th) &&
            can (find_term ((=) `b:int64`)) (concl th))) THEN
        ARITH_FACTS_TAC];

      (*** The frame misses the nodes of l1 and l2 ***)

      MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
      REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(SPECL [`l1:(int64#num)list`; `c:int64`; `m:num`;
                    `l2:(int64#num)list`; `a:int64`;
                    `word(pc + nano_free_list):int64`; `8`]
        NANO_FREE_WALK_APART) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        MP_TAC(GEN_REWRITE_RULE I [NANO_INV_ALT] (ASSUME
         `nano_inv start (APPEND l1 (CONS (c:int64,m:num) l2),al,ss,b)`)) THEN
        SIMP_TAC[];
        STRIP_TAC] THEN
      MATCH_MP_TAC(TAUT `(p1 /\ p2 /\ p3 /\ p4) /\ p5 /\ p6 /\ p7
                         ==> p1 /\ p2 /\ p3 /\ p4 /\ p5 /\ p6 /\ p7`) THEN
      CONJ_TAC THENL
       [NANO_FREE_COMMON_TAC [`c:int64`; `16`]; ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC NANO_FREE_FRAME_READ64 THEN
        MAP_EVERY EXISTS_TAC [`a:int64`; `c:int64`; `16`; `s:armstate`] THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC NANO_FREE_FRAME_LISTSEG THEN
        MAP_EVERY EXISTS_TAC [`a:int64`; `c:int64`; `16`; `s:armstate`] THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC NANO_FREE_FRAME_LISTSEG THEN
        MAP_EVERY EXISTS_TAC [`a:int64`; `c:int64`; `16`; `s:armstate`] THEN
        ASM_REWRITE_TAC[]];

      (*** The code ***)

      MATCH_MP_TAC NANO_FREE_AFTER_WALK THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
       [ARITH_FACTS_TAC;
        ARITH_FACTS_TAC;
        ASM_CASES_TAC `l2:(int64#num)list = []` THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP
          (ASSUME `~(l2:(int64#num)list = [])`) o check (fun th ->
            is_imp(concl th) &&
            can (find_term ((=) `b:int64`)) (concl th))) THEN
        ASM_REWRITE_TAC[];
        ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[];
        DISCH_TAC THEN
        FIRST_X_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP
          (ASSUME `~(l2:(int64#num)list = [])`) o check (fun th ->
            is_imp(concl th) &&
            can (find_term ((=) `b:int64`)) (concl th))) THEN
        ASM_REWRITE_TAC[]]]]);;
