(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* An abstract interface for malloc and free, with correctness contracts for *)
(* them and for the two functions that newlib-nano's allocator calls,        *)
(* _sbrk_r and __errno_location.                                             *)
(*                                                                           *)
(* The allocator is not part of the caller's image, so, as for the C library *)
(* functions in utils/mlkem_native_libc.ml, its behaviour is a contract: a   *)
(* hypothesis of the caller's theorems, to be discharged later by a proof of *)
(* the allocator's code. Unlike memset or memcpy, the allocator has state    *)
(* that persists from one call to the next. That state is an abstract value  *)
(* h of a type H, tied to the machine state s by a refinement predicate      *)
(* heap_repr h s, and the machine state itself is not extended. The          *)
(* predicate may depend only on the memory that the allocator owns, a list   *)
(* of regions, outside the blocks that are live in h, so a caller knows      *)
(* which memory is its own. allocator_model gives the axioms of the model,   *)
(* and malloc_contract and free_contract the contracts of malloc and free.   *)
(* _sbrk_r gets a contract of the same kind, sbrk_contract, and              *)
(* __errno_location a trivial one. The contracts are for correctness only;   *)
(* constant time and memory safety are left for later.                       *)
(*                                                                           *)
(* ALLOCATOR_MODEL_SATISFIABLE checks that the axioms are consistent, with a *)
(* bump allocator as the model.                                              *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;

(* ------------------------------------------------------------------------- *)
(* The allocator model. The allocator owns the memory in regions: its own    *)
(* variables, and the memory it hands out. live h lists the blocks that are  *)
(* live in state h, each as its address and the size asked for. alloc h n is *)
(* the address that malloc(n) returns in state h, or 0 if it fails, paired   *)
(* with the state after the call, and free h p is the state after free(p).   *)
(* These are functions, so an allocator that looks nondeterministic has to   *)
(* keep whatever decides its choices in h; client theorems quantify over the *)
(* initial state. align is the alignment of the blocks: 8 for newlib-nano,   *)
(* although C asks for the alignment of max_align_t, 16 on AArch64. The      *)
(* axioms are:                                                               *)
(*                                                                           *)
(*  - Well-formedness. In a state that some machine state represents, the    *)
(*    live blocks are at nonzero, aligned addresses, each lies in one of the *)
(*    owned regions, and they are pairwise disjoint with distinct addresses. *)
(*    Distinct addresses need saying separately for blocks of size 0, which  *)
(*    malloc(0) may return.                                                  *)
(*                                                                           *)
(*  - The frame property. heap_repr h depends only on the owned bytes        *)
(*    outside the live blocks of h, so a client can write its blocks, and    *)
(*    anything outside the owned regions, without disturbing the allocator.  *)
(*                                                                           *)
(*  - Successful alloc. A nonzero result p gives a block (p,n) that is       *)
(*    aligned, lies in an owned region, and is disjoint from the live blocks *)
(*    with an address of its own. It becomes the first live block.           *)
(*                                                                           *)
(*  - Failed alloc. The live blocks stay the same. The rest of the state may *)
(*    change: newlib-nano sets errno, and may record the start of its heap.  *)
(*                                                                           *)
(*  - free. Freeing a live block removes it from the live blocks. Freeing 0  *)
(*    removes nothing, since no live block is at 0. free_contract excludes   *)
(*    any other argument.                                                    *)
(* ------------------------------------------------------------------------- *)

let allocator_model = new_definition
 `allocator_model (regions:(int64#num)list) (align:num)
                  (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
                  (alloc:H->num->int64#H) (free:H->int64->H) <=>
    (!h s. heap_repr h s
           ==> ALL (\(p,n). ~(p = word 0) /\ aligned align p /\
                            EX (contained (p,n)) regions) (live h) /\
               PAIRWISE nonoverlapping (live h) /\
               PAIRWISE (\(p,m) (q,n). ~(p = q)) (live h)) /\
    (!h s s'. heap_repr h s /\
              (!x. EX (contained (x,1)) regions /\
                   ALL (nonoverlapping (x,1)) (live h)
                   ==> read (memory :> bytes8 x) s' =
                       read (memory :> bytes8 x) s)
              ==> heap_repr h s') /\
    (!h s n p h'.
        heap_repr h s /\ alloc h n = (p,h') /\ ~(p = word 0)
        ==> aligned align p /\ EX (contained (p,n)) regions /\
            ALL (\(q,m). ~(q = p) /\ nonoverlapping (p,n) (q,m)) (live h) /\
            live h' = CONS (p,n) (live h)) /\
    (!h s n h'.
        heap_repr h s /\ alloc h n = (word 0,h') ==> live h' = live h) /\
    (!h s p.
        heap_repr h s /\ (p = word 0 \/ ?n. MEM (p,n) (live h))
        ==> live(free h p) = FILTER (\(q,n). ~(q = p)) (live h))`;;

(* ------------------------------------------------------------------------- *)
(* The contracts for malloc and free. As in utils/mlkem_native_libc.ml, each *)
(* states the behaviour of the code at an address f, which a caller reads    *)
(* from the GOT, in any state where the region (ea,el) holding the code and  *)
(* constant data of the allocator has contents ev, with the return address   *)
(* in X30. The functions may also use the sk bytes of stack below the stack  *)
(* pointer, which must be 16-byte aligned, since the model leaves the state  *)
(* undefined after an access based on a misaligned SP. They may change the   *)
(* registers that the ABI allows them to, X18 and X30, the stack window and  *)
(* the owned regions, and no other memory. The owned regions contain the     *)
(* live blocks, so the frame alone would let a call change them: the ghost   *)
(* cont gives the contents of the other live blocks, which the call          *)
(* preserves. The hypotheses keep the code, the owned regions and the stack  *)
(* window apart.                                                             *)
(*                                                                           *)
(* malloc(n) returns FST(alloc h (val n)) and leaves the allocator in state  *)
(* SND(alloc h (val n)). free(p), for p either 0 or the address of a live    *)
(* block, leaves it in state free h p.                                       *)
(* ------------------------------------------------------------------------- *)

let malloc_contract = new_definition
 `malloc_contract (f:int64) (ea:int64) (el:num) (ev:num) (sk:num)
                  (regions:(int64#num)list)
                  (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
                  (alloc:H->num->int64#H) <=>
    !h n cont stackpointer returnaddress.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (ea,el)) regions /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        ALL (nonoverlapping (word_sub stackpointer (word sk),sk)) regions
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [n] s /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  heap_repr h s /\
                  ALL (\b. read (memory :> bytes b) s = cont b) (live h))
             (\s. read PC s = returnaddress /\
                  C_RETURN s = FST(alloc h (val n)) /\
                  heap_repr (SND(alloc h (val n))) s /\
                  ALL (\b. read (memory :> bytes b) s = cont b) (live h))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE
               [memory :> bytes(word_sub stackpointer (word sk),sk)] ,,
              MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let free_contract = new_definition
 `free_contract (f:int64) (ea:int64) (el:num) (ev:num) (sk:num)
                (regions:(int64#num)list)
                (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
                (free:H->int64->H) <=>
    !h p cont stackpointer returnaddress.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (ea,el)) regions /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        ALL (nonoverlapping (word_sub stackpointer (word sk),sk)) regions /\
        (p = word 0 \/ ?n. MEM (p,n) (live h))
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [p] s /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  heap_repr h s /\
                  ALL (\b. read (memory :> bytes b) s = cont b)
                      (live(free h p)))
             (\s. read PC s = returnaddress /\
                  heap_repr (free h p) s /\
                  ALL (\b. read (memory :> bytes b) s = cont b)
                      (live(free h p)))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE
               [memory :> bytes(word_sub stackpointer (word sk),sk)] ,,
              MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

(* ------------------------------------------------------------------------- *)
(* The contract for _sbrk_r, which newlib-nano's malloc calls to get more    *)
(* memory. In the standalone build it takes only the increment. Like the     *)
(* allocator's state, the break is abstract: brk_repr b s says that the      *)
(* break in state s is b. sbrk_model says that the break lies in             *)
(* [start,limit], and that brk_repr depends only on the bytes of the         *)
(* function's own regions, which lie outside [start,limit). For an increment *)
(* that is nonnegative as a ptrdiff_t, _sbrk_r returns the old break and     *)
(* advances the break by the increment if the result is at most limit, and   *)
(* otherwise returns -1 and leaves the break as it was. So it is             *)
(* deterministic, which lets an allocator's alloc be a function of its       *)
(* state. It may change the same registers as malloc, its stack window and   *)
(* its own regions, so it never writes [start,limit).                        *)
(* ------------------------------------------------------------------------- *)

let sbrk_model = new_definition
 `sbrk_model (regions:(int64#num)list) (start:int64) (limit:int64)
             (brk_repr:int64->armstate->bool) <=>
    val start <= val limit /\
    ALL (nonoverlapping (start,val limit - val start)) regions /\
    (!b s. brk_repr b s ==> val start <= val b /\ val b <= val limit) /\
    (!b s s'. brk_repr b s /\
              (!x. EX (contained (x,1)) regions
                   ==> read (memory :> bytes8 x) s' =
                       read (memory :> bytes8 x) s)
              ==> brk_repr b s')`;;

let sbrk_contract = new_definition
 `sbrk_contract (f:int64) (ea:int64) (el:num) (ev:num) (sk:num)
                (regions:(int64#num)list) (limit:int64)
                (brk_repr:int64->armstate->bool) <=>
    !b incr stackpointer returnaddress.
        val incr < 2 EXP 63 /\
        aligned 16 stackpointer /\
        ALL (nonoverlapping (ea,el)) regions /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        ALL (nonoverlapping (word_sub stackpointer (word sk),sk)) regions
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [incr] s /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  brk_repr b s)
             (\s. read PC s = returnaddress /\
                  (if val b + val incr <= val limit
                   then C_RETURN s = b /\ brk_repr (word_add b incr) s
                   else C_RETURN s = word_neg(word 1) /\ brk_repr b s))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE
               [memory :> bytes(word_sub stackpointer (word sk),sk)] ,,
              MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

(* ------------------------------------------------------------------------- *)
(* The contract for __errno_location, through which newlib-nano's            *)
(* standalone build sets errno. It returns the fixed address errno and       *)
(* changes only registers. Like memset and memcpy, it is assumed not to use  *)
(* the stack. An allocator that sets errno owns it as one of its regions.    *)
(* ------------------------------------------------------------------------- *)

let errno_location_contract = new_definition
 `errno_location_contract (f:int64) (ea:int64) (el:num) (ev:num)
                          (errno:int64) <=>
    !returnaddress.
        ensures arm
         (\s. read PC s = f /\
              read X30 s = returnaddress /\
              read (memory :> bytes(ea,el)) s = ev)
         (\s. read PC s = returnaddress /\
              C_RETURN s = errno)
         (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [X18; X30])`;;

(* ------------------------------------------------------------------------- *)
(* The frame properties are stated byte by byte. Two states agree on a       *)
(* region of memory if they agree on each of its bytes.                      *)
(* ------------------------------------------------------------------------- *)

let READ_MEMORY_BYTES_EQ_BYTES8 = prove
 (`!a n (s:armstate) s'.
        read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s <=>
        !i. i < n
            ==> read (memory :> bytes8(word_add a (word i))) s' =
                read (memory :> bytes8(word_add a (word i))) s`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_EQ; BYTES8_ELEMENT;
              READ_ELEMENT]);;

(* ------------------------------------------------------------------------- *)
(* The axioms of allocator_model are satisfiable. The model is a bump        *)
(* allocator over an arena (a,len). Its state is the bump pointer next and   *)
(* the list of live blocks, and live is SND. next is kept in memory at meta, *)
(* so that the frame property is not trivially true. alloc rounds next up to *)
(* a multiple of align, hands out the block there if it fits in the arena,   *)
(* and moves next past it, by at least one byte so that blocks of size 0 get *)
(* distinct addresses. free only removes the block from the list. The        *)
(* theorem holds for any alignment that is a power of 2 no larger than 2^64, *)
(* as aligned requires, and any arena that does not start at 0 or wrap       *)
(* around, with meta outside it.                                             *)
(* ------------------------------------------------------------------------- *)

let bump_repr = new_definition
 `bump_repr (meta:int64) (a:int64) (len:num) (align:num)
            ((next:num),(blocks:(int64#num)list)) (s:armstate) <=>
    read (memory :> bytes64 meta) s = word next /\
    val a <= next /\ next <= val a + len /\
    ALL (\(p,n). ~(p = word 0) /\ aligned align p /\
                 val a <= val p /\ val p + MAX n 1 <= next) blocks /\
    PAIRWISE nonoverlapping blocks /\
    PAIRWISE (\(p,m) (q,n). ~(p = q)) blocks`;;

let bump_alloc = new_definition
 `bump_alloc (a:int64) (len:num) (align:num)
             ((next:num),(blocks:(int64#num)list)) (n:num) =
    let p = align * ((next + align - 1) DIV align) in
    if p + MAX n 1 <= val a + len
    then (word p:int64),(p + MAX n 1,CONS (word p:int64,n) blocks)
    else (word 0:int64),(next,blocks)`;;

let bump_free = new_definition
 `bump_free ((next:num),(blocks:(int64#num)list)) (p:int64) =
    next,FILTER (\(q,n). ~(q = p)) blocks`;;

(*** bump_alloc either hands out a block at a multiple k of align, at or
 *** after next, that fits in the arena, or returns 0 and leaves the state
 *** as it was.
 ***)

let BUMP_ALLOC = prove
 (`!a len align next blocks n p next' blocks'.
        ~(align = 0) /\ val a + len <= 2 EXP 64 /\
        bump_alloc a len align (next,blocks) n = (p,(next',blocks'))
        ==> (?k. align divides k /\ next <= k /\ k + MAX n 1 <= val a + len /\
                 val p = k /\ next' = k + MAX n 1 /\
                 blocks' = CONS (p,n) blocks) \/
            (p = word 0 /\ next' = next /\ blocks' = blocks)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[bump_alloc; LET_DEF; LET_END_DEF] THEN
  COND_CASES_TAC THEN REWRITE_TAC[PAIR_EQ] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM
   (SUBST_ALL_TAC o SYM o check (is_var o rhs o concl))) THEN
  REWRITE_TAC[] THEN DISJ1_TAC THEN
  EXISTS_TAC `align * (next + align - 1) DIV align` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC DIVIDES_RMUL THEN REWRITE_TAC[DIVIDES_REFL];
    MP_TAC(SPECL [`next + align - 1`; `align:num`] DIVISION) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
    ASM_ARITH_TAC]);;

let ALLOCATOR_MODEL_SATISFIABLE = prove
 (`!meta a len align.
        ~(a = word 0) /\ val a + len <= 2 EXP 64 /\
        nonoverlapping (meta,8) (a,len) /\ align divides 2 EXP 64
        ==> allocator_model [meta,8; a,len] align
              (bump_repr meta a len align) SND
              (bump_alloc a len align) bump_free`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(align = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[DIVIDES_ZERO; EXP_EQ_0; ARITH_EQ]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[allocator_model; FORALL_PAIR_THM; bump_repr; bump_free] THEN
  REPEAT CONJ_TAC THENL
   [(*** Well-formedness: the arena is the second owned region ***)

    MAP_EVERY X_GEN_TAC
     [`next:num`; `blocks:(int64#num)list`; `s:armstate`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o
      MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] ALL_IMP)) THEN
    REWRITE_TAC[FORALL_PAIR_THM; EX] THEN
    MAP_EVERY X_GEN_TAC [`p:int64`; `n:num`] THEN
    STRIP_TAC THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[contained] THEN DISJ2_TAC THEN
    MATCH_MP_TAC CONTAINED_MODULO_SIMPLE THEN ASM_ARITH_TAC;

    (*** The frame property: the bytes at meta are owned and not live ***)

    MAP_EVERY X_GEN_TAC
     [`next:num`; `blocks:(int64#num)list`; `s:armstate`; `s':armstate`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `read (memory :> bytes(meta,8)) s' = read (memory :> bytes(meta,8)) s`
    MP_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[bytes64; READ_COMPONENT_COMPOSE] THEN
      DISCH_THEN SUBST1_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[bytes64; READ_COMPONENT_COMPOSE]) THEN
      ASM_REWRITE_TAC[]] THEN
    REWRITE_TAC[READ_MEMORY_BYTES_EQ_BYTES8] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    SUBGOAL_THEN `contained (word_add meta (word i),1) (meta:int64,8)`
    ASSUME_TAC THENL
     [REWRITE_TAC[CONTAINED] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      EXISTS_TAC `i + j:num` THEN
      CONJ_TAC THENL
       [ASM_ARITH_TAC; REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]];
      ASM_REWRITE_TAC[EX]] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o
      MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] ALL_IMP)) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`q:int64`; `m:num`] THEN
    STRIP_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
    MAP_EVERY EXISTS_TAC [`meta:int64`; `8`; `a:int64`; `len:num`] THEN
    ASM_REWRITE_TAC[contained] THEN
    MATCH_MP_TAC CONTAINED_MODULO_SIMPLE THEN ASM_ARITH_TAC;

    (*** Successful alloc: the old blocks all end at or before next ***)

    MAP_EVERY X_GEN_TAC
     [`next:num`; `blocks:(int64#num)list`; `s:armstate`; `n:num`;
      `p:int64`; `next':num`; `blocks':(int64#num)list`] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`a:int64`; `len:num`; `align:num`; `next:num`;
                  `blocks:(int64#num)list`; `n:num`; `p:int64`; `next':num`;
                  `blocks':(int64#num)list`] BUMP_ALLOC) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[aligned; DIMINDEX_64; EX] THEN CONJ_TAC THENL
     [DISJ2_TAC THEN ASM_REWRITE_TAC[contained; DIMINDEX_64] THEN
      MATCH_MP_TAC CONTAINED_MODULO_SIMPLE THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o
      MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] ALL_IMP)) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`q:int64`; `m:num`] THEN
    STRIP_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ASM_REWRITE_TAC[nonoverlapping; DIMINDEX_64] THEN
      MATCH_MP_TAC NONOVERLAPPING_MODULO_SIMPLE THEN ASM_ARITH_TAC];

    (*** Failed alloc: a block handed out is at or after a, so not at 0 ***)

    MAP_EVERY X_GEN_TAC
     [`next:num`; `blocks:(int64#num)list`; `s:armstate`; `n:num`;
      `next':num`; `blocks':(int64#num)list`] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`a:int64`; `len:num`; `align:num`; `next:num`;
                  `blocks:(int64#num)list`; `n:num`; `word 0:int64`;
                  `next':num`; `blocks':(int64#num)list`] BUMP_ALLOC) THEN
    ASM_REWRITE_TAC[VAL_WORD_0] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(a:int64 = word 0)` THEN
    REWRITE_TAC[GSYM VAL_EQ_0] THEN ASM_ARITH_TAC]);;
