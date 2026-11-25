(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* copy_sum, the first client of malloc and free (see                        *)
(* alloc_example/README.md and alloc_example/copy_sum.c), in the image       *)
(* alloc_example_mc (client_image.ml). copy_sum(in, n) allocates n bytes,    *)
(* copies the n bytes at in there, adds them up from the buffer, frees it    *)
(* and returns the sum modulo 2^64, or returns -1 if malloc returns NULL.    *)
(*                                                                           *)
(* The theorem assumes the contracts of malloc and free in                   *)
(* utils/alloc_contract.ml for an allocator that satisfies allocator_model,  *)
(* and nothing else about it: it holds for any regions, heap_repr, live,     *)
(* alloc and free, and any addresses and code of malloc and free.            *)
(* ========================================================================= *)

needs "arm/proofs/alloc_example/client_image.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

(*** The code in the image, as listed in layout.ml:

    copy_sum:
       +0x0: stp     x29, x30, [sp, #-32]!
       +0x4: mov     x29, sp
       +0x8: stp     x19, x20, [sp, #16]
       +0xc: mov     x20, x0
      +0x10: mov     x19, x1
      +0x14: mov     x0, x1
      +0x18: bl      malloc
      +0x1c: cbz     x0, +0x78
      +0x20: cbz     x19, +0x70
      +0x24: mov     x2, #0x0
      +0x28: ldrb    w1, [x20, x2]         // loop1
      +0x2c: strb    w1, [x0, x2]
      +0x30: add     x2, x2, #0x1
      +0x34: cmp     x19, x2
      +0x38: b.ne    loop1
      +0x3c: add     x19, x19, x0
      +0x40: mov     x1, x0
      +0x44: mov     x2, #0x0
      +0x48: ldrb    w3, [x1], #1          // loop2
      +0x4c: add     x2, x2, x3
      +0x50: cmp     x19, x1
      +0x54: b.ne    loop2
      +0x58: mov     x19, x2
      +0x5c: bl      free                  // join1
      +0x60: mov     x0, x19               // join2
      +0x64: ldp     x19, x20, [sp, #16]
      +0x68: ldp     x29, x30, [sp], #32
      +0x6c: ret
      +0x70: mov     x19, #0x0
      +0x74: b       join1
      +0x78: mov     x19, #0xffffffffffffffff
      +0x7c: b       join2
 ***)

(* ------------------------------------------------------------------------- *)
(* The two loops, from loop1 with x2 = 0 to join1, for n > 0 and a buffer at *)
(* p that overlaps neither the code nor the input. The first copies the      *)
(* bytes, keeping bytes(p,i) = x MOD 2 EXP (8 * i) after i of them, and the  *)
(* second adds them up.                                                      *)
(* ------------------------------------------------------------------------- *)

let BYTE_IN_BLOCK_NONOVERLAPPING = prove
 (`!(p:int64) n i r.
        i < n /\ nonoverlapping (p,n) r
        ==> nonoverlapping (word_add p (word i),1) r`,
  REPEAT GEN_TAC THEN SPEC_TAC(`r:int64#num`,`r:int64#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(p:int64,n:num)` THEN ASM_SIMP_TAC[CONTAINED_BYTE] THEN
  ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[]);;

let BYTE_AFTER_PREFIX = prove
 (`!(p:int64) i.
        i < 2 EXP 64 ==> nonoverlapping (word_add p (word i),1) (p,i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `k:num`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  SUBGOAL_THEN `j = 0` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[WORD_ADD_0;
              WORD_RULE `word_add p x:int64 = word_add p y <=> x = y`] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `i MOD 2 EXP 64 = i /\ k MOD 2 EXP 64 = k`
   (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let BYTES_MOD_SUC = prove
 (`!x i. x MOD 2 EXP (8 * (i + 1)) =
         x MOD 2 EXP (8 * i) + 2 EXP (8 * i) * (x DIV 2 EXP (8 * i)) MOD 256`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `8 * (i + 1) = 8 * i + 8`; EXP_ADD] THEN
  REWRITE_TAC[MOD_MULT_MOD] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let BYTE_ZX_CHAIN = WORD_BLAST
 `!b:byte. word_zx(word_zx(word_zx(word_zx b:int32):int64):int32):byte = b`;;

let COPY_SUM_LOOP_TEST = prove
 (`!(n:int64) i.
        i < val n
        ==> (val (word_sub n (word_add (word i) (word 1))) = 0 <=>
             i + 1 = val n) /\
            (!p. val(word_sub (word_add p n)
                       (word_add (word_add p (word i)) (word 1))) = 0 <=>
                 i + 1 = val n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[WORD_RULE
   `word_sub (word_add p n) (word_add (word_add p (word i)) (word 1)):int64 =
    word_sub n (word_add (word i) (word 1))`] THEN
  REWRITE_TAC[VAL_WORD_SUB_EQ_0; GSYM WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  MP_TAC(ISPEC `n:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  DISCH_TAC THEN SUBGOAL_THEN `(i + 1) MOD 2 EXP 64 = i + 1` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ARITH_TAC]);;

let COPY_SUM_LOOPS = prove
 (`!p src n x pc.
     ~(val n = 0) /\
     nonoverlapping (p,val n) (word pc,alloc_example_size) /\
     nonoverlapping (p,val n) (src,val n)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) alloc_example_mc /\
               read PC s = word(pc + copy_sum_loop1) /\
               read X0 s = p /\ read X2 s = word 0 /\
               read X19 s = n /\ read X20 s = src /\
               read (memory :> bytes(src,val n)) s = x)
          (\s. read PC s = word(pc + copy_sum_join1) /\
               read X0 s = p /\
               read X19 s =
                 word(nsum {i | i < val n}
                           (\i. (x DIV 2 EXP (8 * i)) MOD 256)) /\
               read (memory :> bytes(p,val n)) s = x)
          (MAYCHANGE [PC; X1; X2; X3; X19] ,, MAYCHANGE [events] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [memory :> bytes(p,val n)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN
  STRIP_TAC THEN
  ENSURES_SEQUENCE_TAC `pc + copy_sum_loop2`
   `\s. read X0 s = p /\ read X1 s = p /\ read X2 s = word 0 /\
        read X19 s = word_add p n /\
        read (memory :> bytes(p,val n)) s = x` THEN
  CONJ_TAC THENL
   [(*** The first loop, which copies the bytes ***)

    ENSURES_WHILE_PUP_TAC `val(n:int64)` `pc + copy_sum_loop1`
     `pc + copy_sum_loop1_back`
     `\i s. (read X0 s = p /\ read X19 s = n /\ read X20 s = src /\
             read X2 s = word i /\
             read (memory :> bytes(src,val n)) s = x /\
             read (memory :> bytes(p,i)) s = x MOD 2 EXP (8 * i)) /\
            (read ZF s <=> i = val n)` THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];

      ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[MULT_CLAUSES; EXP; MOD_1; READ_COMPONENT_COMPOSE;
                      READ_BYTES_TRIVIAL];

      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `nonoverlapping (word_add p (word i),1)
                       (word pc:int64,alloc_example_size) /\
        nonoverlapping (word_add p (word i),1) (src:int64,val(n:int64)) /\
        nonoverlapping (word_add p (word i),1) (p:int64,i)`
      MP_TAC THENL
       [REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC BYTE_IN_BLOCK_NONOVERLAPPING THEN
          EXISTS_TAC `val(n:int64)` THEN
          ASM_REWRITE_TAC[NONOVERLAPPING_CLAUSES];
          MATCH_MP_TAC BYTE_IN_BLOCK_NONOVERLAPPING THEN
          EXISTS_TAC `val(n:int64)` THEN
          ASM_REWRITE_TAC[NONOVERLAPPING_CLAUSES];
          MATCH_MP_TAC BYTE_AFTER_PREFIX THEN
          MP_TAC(ISPEC `n:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
          UNDISCH_TAC `i < val(n:int64)` THEN ARITH_TAC];
        REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN STRIP_TAC] THEN
      ENSURES_INIT_TAC "s0" THEN
      MP_TAC(SPECL [`src:int64`; `val(n:int64)`; `x:num`; `i:num`;
                    `s0:armstate`] READ_MEMORY_BYTES8_OF_NUM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      ARM_STEPS_TAC ALLOC_EXAMPLE_COPY_SUM_EXEC (1--4) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[BYTE_ZX_CHAIN]) THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[WORD_ADD];
        ONCE_REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
        REWRITE_TAC[READ_BYTES_COMBINE; READ_BYTES_BYTES8] THEN
        REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[BYTES_MOD_SUC; VAL_WORD; DIMINDEX_8] THEN
        CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[MOD_MOD_REFL];
        ASM_SIMP_TAC[COPY_SUM_LOOP_TEST];
        W(fun (asl,w) ->
          let f = rator(rator w) in
          ALLOC_MONOTONE_MAYCHANGE_TAC
           (prove(mk_eq(list_mk_icomb ",," [f; f],f),MAYCHANGE_IDEMPOT_TAC)))];

      REPEAT STRIP_TAC THEN ARM_SIM_TAC ALLOC_EXAMPLE_COPY_SUM_EXEC [1];

      ENSURES_INIT_TAC "s0" THEN
      SUBGOAL_THEN `x < 2 EXP (8 * val(n:int64))` ASSUME_TAC THENL
       [FIRST_X_ASSUM(fun th ->
          if is_eq(concl th) && rhs(concl th) = `x:num`
          then SUBST1_TAC(SYM th) else NO_TAC) THEN
        REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_BOUND];
        ALL_TAC] THEN
      ARM_STEPS_TAC ALLOC_EXAMPLE_COPY_SUM_EXEC (1--4) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[MOD_LT] THEN
      CONV_TAC WORD_RULE];

    (*** The second loop, which adds them up ***)

    ENSURES_WHILE_PUP_TAC `val(n:int64)` `pc + copy_sum_loop2`
     `pc + copy_sum_loop2_back`
     `\i s. (read X0 s = p /\ read X1 s = word_add p (word i) /\
             read X19 s = word_add p n /\
             read X2 s =
               word(nsum {j | j < i} (\j. (x DIV 2 EXP (8 * j)) MOD 256)) /\
             read (memory :> bytes(p,val n)) s = x) /\
            (read ZF s <=> i = val n)` THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];

      ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[WORD_ADD_0; LT; EMPTY_GSPEC; NSUM_CLAUSES];

      X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
      MP_TAC(SPECL [`p:int64`; `val(n:int64)`; `x:num`; `i:num`;
                    `s0:armstate`] READ_MEMORY_BYTES8_OF_NUM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      ARM_STEPS_TAC ALLOC_EXAMPLE_COPY_SUM_EXEC (1--3) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_SIMP_TAC[COPY_SUM_LOOP_TEST] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE;
        REWRITE_TAC[GSYM ADD1; NSUM_CLAUSES_NUMSEG_LT] THEN
        REWRITE_TAC[WORD_BLAST
         `word_zx (word_zx (b:byte):int32):int64 = word_zx b`] THEN
        REWRITE_TAC[WORD_ADD; word_zx; VAL_WORD; DIMINDEX_8] THEN
        CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[MOD_MOD_REFL]];

      REPEAT STRIP_TAC THEN ARM_SIM_TAC ALLOC_EXAMPLE_COPY_SUM_EXEC [1];

      ARM_SIM_TAC ALLOC_EXAMPLE_COPY_SUM_EXEC (1--2)]]);;

(* ------------------------------------------------------------------------- *)
(* Correctness. With p and h' the result of alloc h n, copy_sum returns -1   *)
(* if p is 0, leaving the allocator in state h', and otherwise returns the   *)
(* sum of the n bytes at in, as a 64-bit word, leaving it in state           *)
(* free h' p. In both cases the live blocks of h keep their contents cont,   *)
(* as malloc and free keep them and copy_sum only writes its stack and its   *)
(* own block. The stack is the 32 bytes of the frame of copy_sum and the sk  *)
(* bytes below it that malloc and free may use. The code of the image, the   *)
(* GOT slots, the code and data of the allocator (ea,el), the input and the  *)
(* stack must not overlap the owned regions, and the stack must not overlap  *)
(* the rest.                                                                 *)
(* ------------------------------------------------------------------------- *)

let COPY_SUM_CORRECT = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free
    fm ff ea el ev sk src n x h cont p h' pc stackpointer returnaddress.
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     alloc h (val n) = (p,h') /\
     aligned 4096 (word pc:int64) /\ pc + alloc_example_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     ALLPAIRS nonoverlapping
      [(word pc,alloc_example_size); (word(pc + got_malloc),8);
       (word(pc + got_free),8); (ea,el); (src,val n);
       (word_sub stackpointer (word(sk + 32)),sk + 32)]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 32)),sk + 32))
      [(word pc,alloc_example_size); (word(pc + got_malloc),8);
       (word(pc + got_free),8); (ea,el); (src,val n)]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) alloc_example_mc /\
               read PC s = word(pc + copy_sum) /\
               read SP s = stackpointer /\
               read X30 s = returnaddress /\
               C_ARGUMENTS [src; n] s /\
               read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(src,val n)) s = x /\
               heap_repr h s /\
               ALL (\b. read (memory :> bytes b) s = cont b) (live h))
          (\s. read PC s = returnaddress /\
               (if p = word 0
                then C_RETURN s = word_neg(word 1) /\ heap_repr h' s
                else C_RETURN s =
                       word(nsum {i | i < val n}
                                 (\i. (x DIV 2 EXP (8 * i)) MOD 256)) /\
                     heap_repr (free h' p) s) /\
               ALL (\b. read (memory :> bytes b) s = cont b) (live h))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 32)),
                                      sk + 32)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`,
  MAP_EVERY X_GEN_TAC
   [`regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
    `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
    `fm:int64`; `ff:int64`; `ea:int64`; `el:num`; `ev:num`; `sk:num`;
    `src:int64`; `n:int64`; `x:num`; `h:H`; `cont:int64#num->num`;
    `p:int64`; `h':H`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 32 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; C_ARGUMENTS] THEN
  REWRITE_TAC[SPECL [`pc:num`; `got_malloc:num`] WORD_ADD;
              SPECL [`pc:num`; `got_free:num`] WORD_ADD] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (LABEL_TAC "H_MALLOC" o REWRITE_RULE[malloc_contract])
   (CONJUNCTS_THEN2 (LABEL_TAC "H_FREE" o REWRITE_RULE[free_contract])
    STRIP_ASSUME_TAC))) THEN
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 32):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
  ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
  ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_INIT_TAC "s0" THEN ALLOC_INIT_TAC `s0:armstate` THEN

  (*** The call of malloc ***)

  ARM_STEPS_TAC ALLOC_EXAMPLE_COPY_SUM_EXEC (1--7) THEN
  ALLOC_PLT_TAC ALLOC_EXAMPLE_COPY_SUM_EXEC 7 THEN
  ALLOC_CALL_TAC "H_MALLOC" ALLOC_EXAMPLE_COPY_SUM_EXEC
   [`h:H`; `read X0 s`; `cont:int64#num->num`; `read SP s`; `read X30 s`]
   12 THEN
  ALLOC_RESULT_TAC `(alloc:H->num->int64#H) h (val(n:int64)) = p,h'` THEN

  (*** If it returns NULL, return -1 ***)

  ASM_CASES_TAC `p:int64 = word 0` THENL
   [ARM_STEPS_TAC ALLOC_EXAMPLE_COPY_SUM_EXEC (13--19) THEN
    ALLOC_FINAL_STATE_TAC `s19:armstate` THEN
    ASM_REWRITE_TAC[C_RETURN] THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_imp(concl th) && is_neg(lhand(concl th)))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ALLOC_BLOCK_NONOVERLAPPING_TAC
   `EX (contained (p:int64,val(n:int64))) regions` THEN
  SUBGOAL_THEN `~(val(p:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ARM_STEPS_TAC ALLOC_EXAMPLE_COPY_SUM_EXEC [13] THEN

  (*** If n = 0, free the block at once and return 0 ***)

  ASM_CASES_TAC `val(n:int64) = 0` THENL
   [ARM_STEPS_TAC ALLOC_EXAMPLE_COPY_SUM_EXEC (14--17) THEN
    ALLOC_PLT_TAC ALLOC_EXAMPLE_COPY_SUM_EXEC 17 THEN
    ALLOC_CALL_TAC "H_FREE" ALLOC_EXAMPLE_COPY_SUM_EXEC
     [`h':H`; `read X0 s`; `cont:int64#num->num`; `read SP s`; `read X30 s`]
     22 THEN
    ARM_STEPS_TAC ALLOC_EXAMPLE_COPY_SUM_EXEC (23--26) THEN
    ALLOC_FINAL_STATE_TAC `s26:armstate` THEN
    ASM_REWRITE_TAC[C_RETURN; LT; EMPTY_GSPEC; NSUM_CLAUSES];
    ALL_TAC] THEN

  (*** Otherwise copy and add up the bytes, then free the block ***)

  ARM_STEPS_TAC ALLOC_EXAMPLE_COPY_SUM_EXEC (14--15) THEN
  MP_TAC(SPECL [`p:int64`; `src:int64`; `n:int64`; `x:num`; `pc:num`]
    COPY_SUM_LOOPS) THEN
  ASM_REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN
  ARM_BIGSTEP_TAC ALLOC_EXAMPLE_COPY_SUM_EXEC "s16" THEN
  ARM_STEPS_TAC ALLOC_EXAMPLE_COPY_SUM_EXEC [17] THEN
  ALLOC_PLT_TAC ALLOC_EXAMPLE_COPY_SUM_EXEC 17 THEN
  ALLOC_CALL_TAC "H_FREE" ALLOC_EXAMPLE_COPY_SUM_EXEC
   [`h':H`; `read X0 s`; `cont:int64#num->num`; `read SP s`; `read X30 s`]
   22 THEN
  ARM_STEPS_TAC ALLOC_EXAMPLE_COPY_SUM_EXEC (23--26) THEN
  ALLOC_FINAL_STATE_TAC `s26:armstate` THEN
  ASM_REWRITE_TAC[C_RETURN]);;
