(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The clients copy_sum and alloc_free_alloc linked with newlib-nano's       *)
(* malloc and free and with the bare-metal _sbrk_r and __errno_location of   *)
(* newlib_nano/stub.                                                         *)
(*                                                                           *)
(* COPY_SUM_CORRECT and ALLOC_FREE_ALLOC_CORRECT (copy_sum.ml and            *)
(* alloc_free_alloc.ml) hold for any allocator that satisfies                *)
(* allocator_model, malloc_contract and free_contract. NANO_STUB_ALLOCATOR   *)
(* shows that newlib-nano with the stub is such an allocator. It puts        *)
(* together NANO_ALLOCATOR_MODEL, NANO_MALLOC_CORRECT and NANO_FREE_CORRECT  *)
(* (newlib_nano/nano_model.ml, nano_malloc.ml and nano_free.ml) with         *)
(* SBRK_STUB_CORRECT and ERRNO_STUB_CORRECT (newlib_nano/sbrk_stub.ml),      *)
(* which discharge their hypotheses about sbrk and errno.                    *)
(* COPY_SUM_LINKED_CORRECT and ALLOC_FREE_ALLOC_LINKED_CORRECT are the       *)
(* client theorems for that allocator, with no contracts left.               *)
(*                                                                           *)
(* The memory of the linked program is:                                      *)
(*                                                                           *)
(*   - the image of the clients, alloc_example_mc, at pc, and its GOT slots  *)
(*     for malloc and free at pc + got_malloc, which hold the addresses of   *)
(*     malloc and free in newlib-nano;                                       *)
(*                                                                           *)
(*   - the image of newlib-nano, newlib_nano_mc, at npc, its GOT slots for   *)
(*     _sbrk_r and __errno_location at npc + nano_got_sbrk_r, which hold the *)
(*     addresses of the two functions in the stub, and its globals           *)
(*     sbrk_start and free_list in the 16 bytes at npc + nano_sbrk_start;    *)
(*                                                                           *)
(*   - the code of the stub, sbrk_stub_mc, at spc, with __errno_location at  *)
(*     spc + 48, and its variables: the break at sbrk_break and errno at     *)
(*     errno_value;                                                          *)
(*                                                                           *)
(*   - the heap [heap_start,heap_limit), which the stub hands out.           *)
(*                                                                           *)
(* The contracts of malloc and free fix one region (ea,el) that holds the    *)
(* code and constant data of the allocator and must not overlap the memory   *)
(* it owns. Here (ea,el) is the nano_sbrk_start bytes at npc, the image of   *)
(* newlib-nano with its GOT, and the code of the stub lies in it, between    *)
(* the code of newlib-nano and its GOT. The theorems describe the contents   *)
(* of (ea,el) by the images loaded in it and the values of the GOT slots,    *)
(* using ENSURES_REGION_CONTENTS of utils/link.ml.                           *)
(*                                                                           *)
(* The stack window of the allocator is 80 bytes, the frames of malloc and   *)
(* sbrk_aligned, since the stub does not use the stack. With the 32-byte     *)
(* frames of the clients, the theorems use 112 bytes below the stack         *)
(* pointer. The initial state of the allocator is any h that the memory      *)
(* represents in the sense of nano_repr, with the break of the stub as the   *)
(* state of sbrk. NANO_STUB_REPR_START shows that at the start of a program, *)
(* with both globals 0 and the break at heap_start, the memory represents    *)
(* the empty heap, and LINKED_LAYOUT_EXAMPLE gives a layout that meets the   *)
(* other hypotheses.                                                         *)
(* ========================================================================= *)

needs "arm/proofs/newlib_nano/nano_malloc.ml";;
needs "arm/proofs/newlib_nano/nano_free.ml";;
needs "arm/proofs/newlib_nano/sbrk_stub.ml";;
needs "arm/proofs/alloc_example/copy_sum.ml";;
needs "arm/proofs/alloc_example/alloc_free_alloc.ml";;
needs "arm/proofs/utils/link.ml";;

(* ------------------------------------------------------------------------- *)
(* newlib-nano with the stub is an allocator in the sense of                 *)
(* alloc_contract.ml. The code and data of malloc and free are the contents  *)
(* in a state s0 of the nano_sbrk_start bytes at npc, where the images of    *)
(* newlib-nano and the stub are loaded and the GOT slots of newlib-nano hold *)
(* the addresses of the functions of the stub. The hypotheses on the heap    *)
(* are those of SBRK_STUB_CORRECT and the int rem bound of                   *)
(* NANO_MALLOC_CORRECT, and the globals of newlib-nano, errno, the break and *)
(* the heap must be disjoint.                                                *)
(* ------------------------------------------------------------------------- *)

let NANO_STUB_ALLOCATOR = prove
 (`!npc spc sbrk_break heap_start heap_limit errno_value (s0:armstate).
     aligned 4096 (word npc:int64) /\ npc + nano_sbrk_start + 16 <= 2 EXP 64 /\
     4 divides spc /\ npc + nano_size <= spc /\
     spc + 56 <= npc + nano_got_sbrk_r /\
     adr_within_bounds (word sbrk_break) (word spc) /\
     adr_within_bounds (word heap_limit) (word(spc + 8)) /\
     adr_within_bounds (word errno_value) (word(spc + 48)) /\
     ~(heap_start = 0) /\ heap_start <= heap_limit /\ heap_limit < 2 EXP 64 /\
     heap_limit - heap_start < 2 EXP 31 + 16 /\
     PAIRWISE nonoverlapping
      [word(npc + nano_sbrk_start):int64,16; word errno_value,4;
       word sbrk_break,8; word heap_start,heap_limit - heap_start] /\
     aligned_bytes_loaded s0 (word npc) newlib_nano_mc /\
     aligned_bytes_loaded s0 (word spc)
      (sbrk_stub_mc spc sbrk_break heap_limit errno_value) /\
     read (memory :> bytes64(word(npc + nano_got_sbrk_r))) s0 = word spc /\
     read (memory :> bytes64(word(npc + nano_got_errno_location))) s0 =
     word(spc + 48)
     ==> allocator_model
          (nano_regions (word(npc + nano_free_list))
                        (word(npc + nano_sbrk_start)) (word errno_value)
                        [word sbrk_break,8] (word heap_start) (word heap_limit))
          8
          (nano_repr (word(npc + nano_free_list)) (word(npc + nano_sbrk_start))
                     (word heap_start)
                     (sbrk_stub_brk_repr (word sbrk_break) (word heap_start)
                                         (word heap_limit)))
          nano_live (nano_alloc (word heap_limit)) nano_free /\
         malloc_contract (word(npc + nano_fn_malloc)) (word npc) nano_sbrk_start
          (read (memory :> bytes(word npc,nano_sbrk_start)) s0) 80
          (nano_regions (word(npc + nano_free_list))
                        (word(npc + nano_sbrk_start)) (word errno_value)
                        [word sbrk_break,8] (word heap_start) (word heap_limit))
          (nano_repr (word(npc + nano_free_list)) (word(npc + nano_sbrk_start))
                     (word heap_start)
                     (sbrk_stub_brk_repr (word sbrk_break) (word heap_start)
                                         (word heap_limit)))
          nano_live (nano_alloc (word heap_limit)) /\
         free_contract (word(npc + nano_fn_free)) (word npc) nano_sbrk_start
          (read (memory :> bytes(word npc,nano_sbrk_start)) s0) 80
          (nano_regions (word(npc + nano_free_list))
                        (word(npc + nano_sbrk_start)) (word errno_value)
                        [word sbrk_break,8] (word heap_start) (word heap_limit))
          (nano_repr (word(npc + nano_free_list)) (word(npc + nano_sbrk_start))
                     (word heap_start)
                     (sbrk_stub_brk_repr (word sbrk_break) (word heap_start)
                                         (word heap_limit)))
          nano_live nano_free`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PAIRWISE; ALL] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `val(word heap_start:int64) = heap_start /\
    val(word heap_limit:int64) = heap_limit`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONJ_TAC THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN

  (*** The stub meets the contract of _sbrk_r, with no stack window, and
   *** that of __errno_location.
   ***)

  MP_TAC(SPECL [`spc:num`; `sbrk_break:num`; `heap_start:num`;
                `heap_limit:num`; `errno_value:num`; `0`]
               SBRK_STUB_CORRECT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  MP_TAC(SPECL [`spc:num`; `sbrk_break:num`; `heap_limit:num`;
                `errno_value:num`] ERRNO_STUB_CORRECT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN

  (*** free_list and sbrk_start, 8 bytes each, are in the 16 bytes of the
   *** globals.
   ***)

  SUBGOAL_THEN
   `!r. nonoverlapping (word(npc + nano_sbrk_start):int64,16) r
        ==> nonoverlapping (word(npc + nano_free_list):int64,8) r /\
            nonoverlapping (word(npc + nano_sbrk_start):int64,8) r`
  (fun th -> REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th o
    check (can (term_match []
      `nonoverlapping (word(npc + nano_sbrk_start):int64,16) (r:int64#num)`) o
      concl)))) THENL
   [REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
    MAP_EVERY EXISTS_TAC
     [`word(npc + nano_sbrk_start):int64`; `16`; `p1:int64`; `p2:num`] THEN
    ASM_REWRITE_TAC[CONTAINED_REFL] THEN
    MATCH_MP_TAC CONTAINED_WORD_NUM THEN ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(*** The model ***)

    MATCH_MP_TAC NANO_ALLOCATOR_MODEL THEN ASM_REWRITE_TAC[];

    (*** malloc, whose (ea,el) holds the image, its GOT and the stub ***)

    MP_TAC(SPECL
     [`word spc:int64`; `word spc:int64`; `56`;
      `num_of_bytelist(sbrk_stub_mc spc sbrk_break heap_limit errno_value)`;
      `word(spc + 48):int64`; `word spc:int64`; `56`;
      `num_of_bytelist(sbrk_stub_mc spc sbrk_break heap_limit errno_value)`;
      `word npc:int64`; `nano_sbrk_start:num`;
      `read (memory :> bytes(word npc:int64,nano_sbrk_start)) s0`; `0`;
      `[word sbrk_break:int64,8]`; `word heap_start:int64`;
      `word heap_limit:int64`;
      `sbrk_stub_brk_repr (word sbrk_break) (word heap_start)
                          (word heap_limit)`;
      `word errno_value:int64`; `npc:num`] NANO_MALLOC_CORRECT) THEN
    REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[ALLPAIRS; ALL] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GSYM VAL_EQ_0] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CONTAINED_WORD_NUM THEN ASM_ARITH_TAC;
      MATCH_MP_TAC CONTAINED_WORD_NUM THEN ASM_ARITH_TAC;
      MATCH_MP_TAC CONTAINED_WORD_NUM THEN ASM_ARITH_TAC;
      MATCH_MP_TAC CONTAINED_WORD_NUM THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `s:armstate` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `read (memory :> bytes(word spc,56)) s =
      num_of_bytelist(sbrk_stub_mc spc sbrk_break heap_limit errno_value)`
    (fun th -> REWRITE_TAC[th]) THENL
     [SUBGOAL_THEN
       `aligned_bytes_loaded s (word spc)
          (sbrk_stub_mc spc sbrk_break heap_limit errno_value)`
      MP_TAC THENL
       [MATCH_MP_TAC ALIGNED_BYTES_LOADED_CONTAINED THEN
        MAP_EVERY EXISTS_TAC
         [`s0:armstate`; `word npc:int64`; `nano_sbrk_start:num`] THEN
        ASM_REWRITE_TAC[fst SBRK_STUB_EXEC] THEN
        MATCH_MP_TAC CONTAINED_WORD_NUM THEN ASM_ARITH_TAC;
        REWRITE_TAC[aligned_bytes_loaded; bytes_loaded;
                    READ_BYTELIST_EQ_BYTES; fst SBRK_STUB_EXEC] THEN
        SIMP_TAC[]];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ALIGNED_BYTES_LOADED_CONTAINED THEN
      MAP_EVERY EXISTS_TAC
       [`s0:armstate`; `word npc:int64`; `nano_sbrk_start:num`] THEN
      ASM_REWRITE_TAC[LENGTH_NEWLIB_NANO_MC] THEN
      MATCH_MP_TAC CONTAINED_WORD_NUM THEN ARITH_TAC;
      MP_TAC(ISPECL [`s0:armstate`; `s:armstate`;
                     `word(npc + nano_got_sbrk_r):int64`; `word npc:int64`;
                     `nano_sbrk_start:num`] READ_BYTES64_CONTAINED);
      MP_TAC(ISPECL [`s0:armstate`; `s:armstate`;
                     `word(npc + nano_got_errno_location):int64`;
                     `word npc:int64`; `nano_sbrk_start:num`]
                    READ_BYTES64_CONTAINED)] THEN
    (ANTS_TAC THENL
      [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTAINED_WORD_NUM THEN ARITH_TAC;
       DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);

    (*** free, which only needs the image at the start of (ea,el) ***)

    MATCH_MP_TAC NANO_FREE_CORRECT THEN ASM_REWRITE_TAC[ALL] THEN
    CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_MOD] THEN
    REWRITE_TAC[ARITH_RULE `MIN nano_sbrk_start nano_size = nano_size`] THEN
    UNDISCH_TAC `aligned_bytes_loaded s0 (word npc) newlib_nano_mc` THEN
    REWRITE_TAC[aligned_bytes_loaded; bytes_loaded; READ_BYTELIST_EQ_BYTES;
                LENGTH_NEWLIB_NANO_MC; READ_COMPONENT_COMPOSE] THEN
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* At the start of a program, free_list and sbrk_start are 0, as .bss, and   *)
(* the break of the stub is heap_start, as the data of the stub says. That   *)
(* memory represents the empty heap, with no live blocks, so the theorems    *)
(* below apply to it for any cont.                                           *)
(* ------------------------------------------------------------------------- *)

let NANO_STUB_REPR_START = prove
 (`!npc sbrk_break heap_start heap_limit (s:armstate).
     heap_start <= heap_limit /\ heap_limit < 2 EXP 64 /\
     read (memory :> bytes64(word(npc + nano_free_list))) s = word 0 /\
     read (memory :> bytes64(word(npc + nano_sbrk_start))) s = word 0 /\
     read (memory :> bytes64(word sbrk_break)) s = word heap_start
     ==> nano_repr (word(npc + nano_free_list)) (word(npc + nano_sbrk_start))
                   (word heap_start)
                   (sbrk_stub_brk_repr (word sbrk_break) (word heap_start)
                                       (word heap_limit))
                   ([],[],word 0,word heap_start) s /\
         nano_live ([],[],word 0,word heap_start) = []`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `val(word heap_start:int64) = heap_start /\
    val(word heap_limit:int64) = heap_limit`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONJ_TAC THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[nano_repr; nano_inv; nano_live; sbrk_stub_brk_repr;
                  listseg; SORTED_CHUNKS_CLAUSES; MAP; ALL; APPEND; PAIRWISE;
                  MEM; LE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* copy_sum linked with newlib-nano and the stub. With p and h' the result   *)
(* of nano_alloc for n bytes, it returns -1 if p is 0, leaving newlib-nano   *)
(* in state h', and otherwise the sum of the n bytes at src modulo 2^64,     *)
(* leaving it in state nano_free h' p. The live blocks of h keep their       *)
(* contents. Besides the hypotheses of NANO_STUB_ALLOCATOR, the image of the *)
(* clients must not wrap around, and the memory newlib-nano owns (its        *)
(* globals, errno, the break and the heap) and the 112 bytes of stack must   *)
(* be disjoint from each other and from the image of the clients, their GOT  *)
(* slots, the image of newlib-nano with its GOT and the input.               *)
(* ------------------------------------------------------------------------- *)

let COPY_SUM_LINKED_CORRECT = prove
 (`!pc npc spc sbrk_break heap_start heap_limit errno_value
    src n x h cont p h' stackpointer returnaddress.
     aligned 4096 (word pc:int64) /\ pc + alloc_example_size <= 2 EXP 64 /\
     aligned 4096 (word npc:int64) /\ npc + nano_sbrk_start + 16 <= 2 EXP 64 /\
     4 divides spc /\ npc + nano_size <= spc /\
     spc + 56 <= npc + nano_got_sbrk_r /\
     adr_within_bounds (word sbrk_break) (word spc) /\
     adr_within_bounds (word heap_limit) (word(spc + 8)) /\
     adr_within_bounds (word errno_value) (word(spc + 48)) /\
     ~(heap_start = 0) /\ heap_start <= heap_limit /\ heap_limit < 2 EXP 64 /\
     heap_limit - heap_start < 2 EXP 31 + 16 /\
     aligned 16 stackpointer /\
     PAIRWISE nonoverlapping
      [word(npc + nano_sbrk_start):int64,16; word errno_value,4;
       word sbrk_break,8; word heap_start,heap_limit - heap_start;
       word_sub stackpointer (word 112),112] /\
     ALLPAIRS nonoverlapping
      [word pc:int64,alloc_example_size; word(pc + got_malloc),16;
       word npc,nano_sbrk_start; src,val n]
      [word(npc + nano_sbrk_start),16; word errno_value,4;
       word sbrk_break,8; word heap_start,heap_limit - heap_start;
       word_sub stackpointer (word 112),112] /\
     nano_alloc (word heap_limit) h (val n) = (p,h')
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) alloc_example_mc /\
               aligned_bytes_loaded s (word npc) newlib_nano_mc /\
               aligned_bytes_loaded s (word spc)
                (sbrk_stub_mc spc sbrk_break heap_limit errno_value) /\
               read (memory :> bytes64(word(pc + got_malloc))) s =
               word(npc + nano_fn_malloc) /\
               read (memory :> bytes64(word(pc + got_free))) s =
               word(npc + nano_fn_free) /\
               read (memory :> bytes64(word(npc + nano_got_sbrk_r))) s =
               word spc /\
               read (memory :> bytes64(word(npc + nano_got_errno_location))) s =
               word(spc + 48) /\
               read PC s = word(pc + copy_sum) /\
               read SP s = stackpointer /\
               read X30 s = returnaddress /\
               C_ARGUMENTS [src; n] s /\
               read (memory :> bytes(src,val n)) s = x /\
               nano_repr (word(npc + nano_free_list))
                         (word(npc + nano_sbrk_start)) (word heap_start)
                         (sbrk_stub_brk_repr (word sbrk_break)
                                             (word heap_start)
                                             (word heap_limit)) h s /\
               ALL (\b. read (memory :> bytes b) s = cont b) (nano_live h))
          (\s. read PC s = returnaddress /\
               (if p = word 0
                then C_RETURN s = word_neg(word 1) /\
                     nano_repr (word(npc + nano_free_list))
                               (word(npc + nano_sbrk_start)) (word heap_start)
                               (sbrk_stub_brk_repr (word sbrk_break)
                                                   (word heap_start)
                                                   (word heap_limit)) h' s
                else C_RETURN s =
                       word(nsum {i | i < val n}
                                 (\i. (x DIV 2 EXP (8 * i)) MOD 256)) /\
                     nano_repr (word(npc + nano_free_list))
                               (word(npc + nano_sbrk_start)) (word heap_start)
                               (sbrk_stub_brk_repr (word sbrk_break)
                                                   (word heap_start)
                                                   (word heap_limit))
                               (nano_free h' p) s) /\
               ALL (\b. read (memory :> bytes b) s = cont b) (nano_live h))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 112),112)] ,,
           MAYCHANGE [memory :> bytes(word(npc + nano_free_list),8);
                      memory :> bytes(word(npc + nano_sbrk_start),8);
                      memory :> bytes(word errno_value,4);
                      memory :> bytes(word heap_start,heap_limit - heap_start);
                      memory :> bytes(word sbrk_break,8)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PAIRWISE; ALLPAIRS; ALL] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `val(word heap_start:int64) = heap_start /\
    val(word heap_limit:int64) = heap_limit`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONJ_TAC THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN

  (*** Fix the contents ev of the image of newlib-nano with its GOT, as in
   *** a state s0 that satisfies the precondition. NANO_STUB_ALLOCATOR for
   *** s0 gives the allocator with ev as the code and data of its contracts.
   ***)

  MATCH_MP_TAC(ISPECL [`word npc:int64`; `nano_sbrk_start:num`]
    ENSURES_REGION_CONTENTS) THEN
  X_GEN_TAC `ev:num` THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:armstate` MP_TAC) THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`npc:num`; `spc:num`; `sbrk_break:num`; `heap_start:num`;
                `heap_limit:num`; `errno_value:num`; `s0:armstate`]
               NANO_STUB_ALLOCATOR) THEN
  ASM_REWRITE_TAC[PAIRWISE; ALL] THEN STRIP_TAC THEN

  (*** The client theorem for that allocator, with a stack window of 80
   *** bytes. Its precondition follows from the goal's, and with the
   *** regions of nano_regions listed its postcondition and frame are the
   *** goal's.
   ***)

  MP_TAC(ISPECL
   [`nano_regions (word(npc + nano_free_list))
                  (word(npc + nano_sbrk_start)) (word errno_value)
                  [word sbrk_break,8] (word heap_start) (word heap_limit)`;
    `8`;
    `nano_repr (word(npc + nano_free_list)) (word(npc + nano_sbrk_start))
               (word heap_start)
               (sbrk_stub_brk_repr (word sbrk_break) (word heap_start)
                                   (word heap_limit))`;
    `nano_live`; `nano_alloc (word heap_limit)`; `nano_free`;
    `word(npc + nano_fn_malloc):int64`; `word(npc + nano_fn_free):int64`;
    `word npc:int64`; `nano_sbrk_start:num`; `ev:num`; `80`;
    `src:int64`; `n:int64`; `x:num`;
    `h:(int64#num)list#(int64#num#num)list#int64#int64`;
    `cont:int64#num->num`; `p:int64`;
    `h':(int64#num)list#(int64#num#num)list#int64#int64`; `pc:num`;
    `stackpointer:int64`; `returnaddress:int64`] COPY_SUM_CORRECT) THEN
  ASM_REWRITE_TAC[nano_regions; APPEND; ALLPAIRS; ALL] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ_ALT]
   (REWRITE_RULE[IMP_IMP] ENSURES_SUBLEMMA_THM))) THEN
  REWRITE_TAC[MAP] THEN ASM_REWRITE_TAC[SUBSUMED_REFL] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* alloc_free_alloc linked with newlib-nano and the stub. With p and h1 the  *)
(* result of nano_alloc for n bytes, and q and h2 that for m bytes from      *)
(* nano_free h1 p, it returns q and leaves newlib-nano in state h2, and the  *)
(* live blocks of h keep their contents. The hypotheses are those of         *)
(* COPY_SUM_LINKED_CORRECT without the input.                                *)
(* ------------------------------------------------------------------------- *)

let ALLOC_FREE_ALLOC_LINKED_CORRECT = prove
 (`!pc npc spc sbrk_break heap_start heap_limit errno_value
    n m h cont p h1 q h2 stackpointer returnaddress.
     aligned 4096 (word pc:int64) /\ pc + alloc_example_size <= 2 EXP 64 /\
     aligned 4096 (word npc:int64) /\ npc + nano_sbrk_start + 16 <= 2 EXP 64 /\
     4 divides spc /\ npc + nano_size <= spc /\
     spc + 56 <= npc + nano_got_sbrk_r /\
     adr_within_bounds (word sbrk_break) (word spc) /\
     adr_within_bounds (word heap_limit) (word(spc + 8)) /\
     adr_within_bounds (word errno_value) (word(spc + 48)) /\
     ~(heap_start = 0) /\ heap_start <= heap_limit /\ heap_limit < 2 EXP 64 /\
     heap_limit - heap_start < 2 EXP 31 + 16 /\
     aligned 16 stackpointer /\
     PAIRWISE nonoverlapping
      [word(npc + nano_sbrk_start):int64,16; word errno_value,4;
       word sbrk_break,8; word heap_start,heap_limit - heap_start;
       word_sub stackpointer (word 112),112] /\
     ALLPAIRS nonoverlapping
      [word pc:int64,alloc_example_size; word(pc + got_malloc),16;
       word npc,nano_sbrk_start]
      [word(npc + nano_sbrk_start),16; word errno_value,4;
       word sbrk_break,8; word heap_start,heap_limit - heap_start;
       word_sub stackpointer (word 112),112] /\
     nano_alloc (word heap_limit) h (val n) = (p,h1) /\
     nano_alloc (word heap_limit) (nano_free h1 p) (val m) = (q,h2)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) alloc_example_mc /\
               aligned_bytes_loaded s (word npc) newlib_nano_mc /\
               aligned_bytes_loaded s (word spc)
                (sbrk_stub_mc spc sbrk_break heap_limit errno_value) /\
               read (memory :> bytes64(word(pc + got_malloc))) s =
               word(npc + nano_fn_malloc) /\
               read (memory :> bytes64(word(pc + got_free))) s =
               word(npc + nano_fn_free) /\
               read (memory :> bytes64(word(npc + nano_got_sbrk_r))) s =
               word spc /\
               read (memory :> bytes64(word(npc + nano_got_errno_location))) s =
               word(spc + 48) /\
               read PC s = word(pc + alloc_free_alloc) /\
               read SP s = stackpointer /\
               read X30 s = returnaddress /\
               C_ARGUMENTS [n; m] s /\
               nano_repr (word(npc + nano_free_list))
                         (word(npc + nano_sbrk_start)) (word heap_start)
                         (sbrk_stub_brk_repr (word sbrk_break)
                                             (word heap_start)
                                             (word heap_limit)) h s /\
               ALL (\b. read (memory :> bytes b) s = cont b) (nano_live h))
          (\s. read PC s = returnaddress /\
               C_RETURN s = q /\
               nano_repr (word(npc + nano_free_list))
                         (word(npc + nano_sbrk_start)) (word heap_start)
                         (sbrk_stub_brk_repr (word sbrk_break)
                                             (word heap_start)
                                             (word heap_limit)) h2 s /\
               ALL (\b. read (memory :> bytes b) s = cont b) (nano_live h))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 112),112)] ,,
           MAYCHANGE [memory :> bytes(word(npc + nano_free_list),8);
                      memory :> bytes(word(npc + nano_sbrk_start),8);
                      memory :> bytes(word errno_value,4);
                      memory :> bytes(word heap_start,heap_limit - heap_start);
                      memory :> bytes(word sbrk_break,8)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PAIRWISE; ALLPAIRS; ALL] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `val(word heap_start:int64) = heap_start /\
    val(word heap_limit:int64) = heap_limit`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONJ_TAC THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN

  (*** The same steps as for COPY_SUM_LINKED_CORRECT ***)

  MATCH_MP_TAC(ISPECL [`word npc:int64`; `nano_sbrk_start:num`]
    ENSURES_REGION_CONTENTS) THEN
  X_GEN_TAC `ev:num` THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:armstate` MP_TAC) THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`npc:num`; `spc:num`; `sbrk_break:num`; `heap_start:num`;
                `heap_limit:num`; `errno_value:num`; `s0:armstate`]
               NANO_STUB_ALLOCATOR) THEN
  ASM_REWRITE_TAC[PAIRWISE; ALL] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`nano_regions (word(npc + nano_free_list))
                  (word(npc + nano_sbrk_start)) (word errno_value)
                  [word sbrk_break,8] (word heap_start) (word heap_limit)`;
    `8`;
    `nano_repr (word(npc + nano_free_list)) (word(npc + nano_sbrk_start))
               (word heap_start)
               (sbrk_stub_brk_repr (word sbrk_break) (word heap_start)
                                   (word heap_limit))`;
    `nano_live`; `nano_alloc (word heap_limit)`; `nano_free`;
    `word(npc + nano_fn_malloc):int64`; `word(npc + nano_fn_free):int64`;
    `word npc:int64`; `nano_sbrk_start:num`; `ev:num`; `80`;
    `n:int64`; `m:int64`;
    `h:(int64#num)list#(int64#num#num)list#int64#int64`;
    `cont:int64#num->num`; `p:int64`;
    `h1:(int64#num)list#(int64#num#num)list#int64#int64`; `q:int64`;
    `h2:(int64#num)list#(int64#num#num)list#int64#int64`; `pc:num`;
    `stackpointer:int64`; `returnaddress:int64`]
   ALLOC_FREE_ALLOC_CORRECT) THEN
  ASM_REWRITE_TAC[nano_regions; APPEND; ALLPAIRS; ALL] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ_ALT]
   (REWRITE_RULE[IMP_IMP] ENSURES_SUBLEMMA_THM))) THEN
  REWRITE_TAC[MAP] THEN ASM_REWRITE_TAC[SUBSUMED_REFL] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The hypotheses on the layout can be met. In this example the clients are  *)
(* at 0x100000 and newlib-nano at 0x200000, the stub is at 0x200700, in the  *)
(* gap after the code of newlib-nano, with the break and errno at 0x230000   *)
(* and 0x230008, the heap is [0x240000,0x2a0000), the stack ends at 0x300000 *)
(* and copy_sum gets 16 bytes at 0x310000.                                   *)
(* ------------------------------------------------------------------------- *)

let LINKED_LAYOUT_EXAMPLE = prove
 (`let pc = 0x100000 and npc = 0x200000 and spc = 0x200700
   and sbrk_break = 0x230000 and errno_value = 0x230008
   and heap_start = 0x240000 and heap_limit = 0x2a0000
   and stackpointer = word 0x300000:int64
   and src = word 0x310000:int64 and n = word 16:int64 in
     aligned 4096 (word pc:int64) /\ pc + alloc_example_size <= 2 EXP 64 /\
     aligned 4096 (word npc:int64) /\ npc + nano_sbrk_start + 16 <= 2 EXP 64 /\
     4 divides spc /\ npc + nano_size <= spc /\
     spc + 56 <= npc + nano_got_sbrk_r /\
     adr_within_bounds (word sbrk_break) (word spc) /\
     adr_within_bounds (word heap_limit) (word(spc + 8)) /\
     adr_within_bounds (word errno_value) (word(spc + 48)) /\
     ~(heap_start = 0) /\ heap_start <= heap_limit /\ heap_limit < 2 EXP 64 /\
     heap_limit - heap_start < 2 EXP 31 + 16 /\
     aligned 16 stackpointer /\
     PAIRWISE nonoverlapping
      [word(npc + nano_sbrk_start):int64,16; word errno_value,4;
       word sbrk_break,8; word heap_start,heap_limit - heap_start;
       word_sub stackpointer (word 112),112] /\
     ALLPAIRS nonoverlapping
      [word pc:int64,alloc_example_size; word(pc + got_malloc),16;
       word npc,nano_sbrk_start; src,val n]
      [word(npc + nano_sbrk_start),16; word errno_value,4;
       word sbrk_break,8; word heap_start,heap_limit - heap_start;
       word_sub stackpointer (word 112),112]`,
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[PAIRWISE; ALLPAIRS; ALL; adr_within_bounds; aligned;
              DIMINDEX_64] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV THENC NUM_REDUCE_CONV) THEN
  REPEAT CONJ_TAC THEN
  (TRY(CONV_TAC DIVIDES_CONV THEN NO_TAC) THEN
   TRY(CONV_TAC(WORD_REDUCE_CONV THENC NUM_REDUCE_CONV) THEN NO_TAC) THEN
   REWRITE_TAC[nonoverlapping; DIMINDEX_64; VAL_WORD] THEN
   CONV_TAC NUM_REDUCE_CONV THEN
   MATCH_MP_TAC NONOVERLAPPING_MODULO_SIMPLE THEN ARITH_TAC));;
