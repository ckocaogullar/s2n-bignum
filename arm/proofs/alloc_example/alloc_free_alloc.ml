(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* alloc_free_alloc, the second client of malloc and free (see               *)
(* alloc_example/README.md and alloc_example/alloc_free_alloc.c), in the     *)
(* image alloc_example_mc (client_image.ml). alloc_free_alloc(n, m)          *)
(* allocates n bytes, frees them and returns an allocation of m bytes, so    *)
(* that each call starts from the state of the allocator that the previous   *)
(* one left. The second malloc is a tail call, which returns directly to the *)
(* caller.                                                                   *)
(*                                                                           *)
(* As for copy_sum, the theorem assumes the contracts of malloc and free in  *)
(* utils/alloc_contract.ml for an allocator that satisfies allocator_model,  *)
(* and nothing else about it.                                                *)
(* ========================================================================= *)

needs "arm/proofs/alloc_example/client_image.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

(*** The code in the image, as listed in layout.ml:

    alloc_free_alloc:
       +0x0: stp     x29, x30, [sp, #-32]!
       +0x4: mov     x29, sp
       +0x8: str     x19, [sp, #16]
       +0xc: mov     x19, x1
      +0x10: bl      malloc
      +0x14: bl      free
      +0x18: mov     x0, x19
      +0x1c: ldr     x19, [sp, #16]
      +0x20: ldp     x29, x30, [sp], #32
      +0x24: b       malloc
 ***)

(* ------------------------------------------------------------------------- *)
(* Correctness. With p and h1 the result of alloc h n, and q and h2 that of  *)
(* alloc (free h1 p) m, alloc_free_alloc returns q and leaves the allocator  *)
(* in state h2, and the live blocks of h keep their contents cont. Freeing p *)
(* gives the live blocks of h back, whether or not the first malloc failed   *)
(* (ALLOCATOR_MODEL_ALLOC_FREE), which is what lets the second malloc keep   *)
(* cont. The stack is the 32 bytes of the frame of alloc_free_alloc and the  *)
(* sk bytes below it for the first malloc and free; the tail call uses the   *)
(* sk bytes below the stack pointer at entry, which are also in it. X30 is   *)
(* in the frame because the tail call may change it, as the contract of      *)
(* malloc allows.                                                            *)
(* ------------------------------------------------------------------------- *)

let ALLOC_FREE_ALLOC_CORRECT = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free
    fm ff ea el ev sk n m h cont p h1 q h2 pc stackpointer returnaddress.
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     alloc h (val n) = (p,h1) /\ alloc (free h1 p) (val m) = (q,h2) /\
     aligned 4096 (word pc:int64) /\ pc + alloc_example_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     ALLPAIRS nonoverlapping
      [(word pc,alloc_example_size); (word(pc + got_malloc),8);
       (word(pc + got_free),8); (ea,el);
       (word_sub stackpointer (word(sk + 32)),sk + 32)]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 32)),sk + 32))
      [(word pc,alloc_example_size); (word(pc + got_malloc),8);
       (word(pc + got_free),8); (ea,el)]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) alloc_example_mc /\
               read PC s = word(pc + alloc_free_alloc) /\
               read SP s = stackpointer /\
               read X30 s = returnaddress /\
               C_ARGUMENTS [n; m] s /\
               read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               ALL (\b. read (memory :> bytes b) s = cont b) (live h))
          (\s. read PC s = returnaddress /\
               C_RETURN s = q /\ heap_repr h2 s /\
               ALL (\b. read (memory :> bytes b) s = cont b) (live h))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 32)),
                                      sk + 32)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`,
  MAP_EVERY X_GEN_TAC
   [`regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
    `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
    `fm:int64`; `ff:int64`; `ea:int64`; `el:num`; `ev:num`; `sk:num`;
    `n:int64`; `m:int64`; `h:H`; `cont:int64#num->num`;
    `p:int64`; `h1:H`; `q:int64`; `h2:H`; `pc:num`] THEN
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
  ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_INIT_TAC "s0" THEN ALLOC_INIT_TAC `s0:armstate` THEN

  (*** malloc(n) ***)

  ARM_STEPS_TAC ALLOC_EXAMPLE_ALLOC_FREE_ALLOC_EXEC (1--5) THEN
  ALLOC_PLT_TAC ALLOC_EXAMPLE_ALLOC_FREE_ALLOC_EXEC 5 THEN
  ALLOC_CALL_TAC "H_MALLOC" ALLOC_EXAMPLE_ALLOC_FREE_ALLOC_EXEC
   [`h:H`; `read X0 s`; `cont:int64#num->num`; `read SP s`; `read X30 s`]
   10 THEN
  ALLOC_RESULT_TAC `(alloc:H->num->int64#H) h (val(n:int64)) = p,h1` THEN

  (*** free(p), for p either NULL or the block just allocated ***)

  ARM_STEPS_TAC ALLOC_EXAMPLE_ALLOC_FREE_ALLOC_EXEC [11] THEN
  ALLOC_PLT_TAC ALLOC_EXAMPLE_ALLOC_FREE_ALLOC_EXEC 11 THEN
  ALLOC_CALL_TAC "H_FREE" ALLOC_EXAMPLE_ALLOC_FREE_ALLOC_EXEC
   [`h1:H`; `read X0 s`; `cont:int64#num->num`; `read SP s`; `read X30 s`]
   16 THEN

  (*** malloc(m) as a tail call, from the state that free left ***)

  ARM_STEPS_TAC ALLOC_EXAMPLE_ALLOC_FREE_ALLOC_EXEC (17--20) THEN
  ALLOC_PLT_TAC ALLOC_EXAMPLE_ALLOC_FREE_ALLOC_EXEC 20 THEN
  ALLOC_CALL_TAC "H_MALLOC" ALLOC_EXAMPLE_ALLOC_FREE_ALLOC_EXEC
   [`(free:H->int64->H) h1 p`; `read X0 s`; `cont:int64#num->num`;
    `read SP s`; `read X30 s`]
   25 THEN
  ALLOC_FINAL_STATE_TAC `s25:armstate` THEN
  ASM_REWRITE_TAC[C_RETURN]);;
