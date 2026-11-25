(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* List segments in memory: singly linked lists of (address,size) chunks.    *)
(*                                                                           *)
(* A chunk is a pair (a,n):int64#num standing for the n bytes from a. The    *)
(* list node of a chunk is its first 16 bytes: the size n as a 64-bit word   *)
(* at a and the pointer to the next node as a 64-bit word at a + 8, as for   *)
(* the C type                                                                *)
(*                                                                           *)
(*      struct chunk { uint64_t size; struct chunk *next; };                 *)
(*                                                                           *)
(* listseg m p q l says that in memory m, following next pointers from p     *)
(* passes through the chunks of l in order and then arrives at q. Every node *)
(* is non-NULL and holds the size recorded for it in l. A list ended by NULL *)
(* is the case q = word 0. listseg says nothing about overlap: sorted_chunks *)
(* l says that the chunks are in increasing address order, pairwise disjoint *)
(* and do not wrap around the address space.                                 *)
(*                                                                           *)
(* The intended use is code that walks or updates such a list, for example   *)
(* the address-ordered free list of a first-fit allocator whose head pointer *)
(* is kept in a global variable. A machine state s enters as the memory      *)
(* m = read memory s. An assumption                                          *)
(*                                                                           *)
(*      listseg (read memory s) p (word 0) l                                 *)
(*                                                                           *)
(* is carried by the simulation tactics across steps that write no memory,   *)
(* so a loop that only reads the list can keep it unchanged in its           *)
(* invariant. It is simplest to fix the whole list l and count iterations:   *)
(* listseg_ptr l q i is the pointer reached after following i links, and     *)
(* LISTSEG_STEP_TAC `i` adds the size and next pointer of node i to the      *)
(* assumptions as memory reads that the simulator can use. The lemma         *)
(* LISTSEG_SPLIT_NODE goes from that form to the segments before and after   *)
(* the node where a loop stopped.                                            *)
(*                                                                           *)
(* Steps that write memory drop the listseg assumption. A segment whose      *)
(* nodes the writes miss can be carried over a code block with               *)
(* ENSURES_FRAME_INVARIANT, discharging its side condition with              *)
(* LISTSEG_FRAME_TAC, or over explicit writes with LISTSEG_FRAME and its     *)
(* variants. LISTSEG_WRITE_NEXT, LISTSEG_REMOVE, LISTSEG_INSERT and the      *)
(* other node updates give the new list after the writes that unlink, link   *)
(* or resize a node. The _SORTED versions take their disjointness conditions *)
(* from sorted_chunks and a 16-byte minimum chunk size.                      *)
(*                                                                           *)
(* A loop that walks a list to the place where a node belongs, as the free   *)
(* function of a first-fit allocator does, stops at the last node that       *)
(* passes some test. LIST_SPLIT_WALK splits the list there, and              *)
(* LISTSEG_PTR_PREFIX, LISTSEG_PTR_APPEND_CONS and LISTSEG_PTR_AFTER give    *)
(* the nodes of the walk in the indexed form. LISTSEG_NODE_READS gives the   *)
(* fields of a named node as memory reads.                                   *)
(*                                                                           *)
(* arm/tutorial/linked_list.ml uses both styles on two small routines: one   *)
(* that counts the nodes of a list and one that pushes a node on its front.  *)
(* ========================================================================= *)

needs "common/overlap.ml";;
needs "common/components.ml";;
needs "common/relational.ml";;

(* ------------------------------------------------------------------------- *)
(* The list segment predicate.                                               *)
(* ------------------------------------------------------------------------- *)

let listseg = define
 `(listseg (m:int64->byte) (p:int64) (q:int64) ([]:(int64#num)list) <=>
        p = q) /\
  (listseg m p q (CONS (a,n) l) <=>
        p = a /\ ~(a = word 0) /\ val(read (bytes64 a) m) = n /\
        listseg m (read (bytes64 (word_add a (word 8))) m) q l)`;;

let LISTSEG_NIL = prove
 (`!m p q. listseg m p q [] <=> p = q`,
  REWRITE_TAC[listseg]);;

let LISTSEG_CONS = prove
 (`!m p q a n l.
        listseg m p q (CONS (a,n) l) <=>
        p = a /\ ~(a = word 0) /\ val(read (bytes64 a) m) = n /\
        listseg m (read (bytes64 (word_add a (word 8))) m) q l`,
  REWRITE_TAC[listseg]);;

let LISTSEG_SING = prove
 (`!m p q a n.
        listseg m p q [a,n] <=>
        p = a /\ ~(a = word 0) /\ val(read (bytes64 a) m) = n /\
        read (bytes64 (word_add a (word 8))) m = q`,
  REWRITE_TAC[listseg]);;

(* ------------------------------------------------------------------------- *)
(* Splitting and joining segments.                                           *)
(* ------------------------------------------------------------------------- *)

let LISTSEG_APPEND = prove
 (`!m p q l1 l2.
        listseg m p q (APPEND l1 l2) <=>
        ?r. listseg m p r l1 /\ listseg m r q l2`,
  REPEAT GEN_TAC THEN SPEC_TAC(`p:int64`,`p:int64`) THEN
  SPEC_TAC(`l1:(int64#num)list`,`l1:(int64#num)list`) THEN
  MATCH_MP_TAC list_INDUCT THEN
  REWRITE_TAC[FORALL_PAIR_THM; APPEND; listseg; UNWIND_THM1] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let LISTSEG_APPEND_CONS = prove
 (`!m p q l1 a n l2.
        listseg m p q (APPEND l1 (CONS (a,n) l2)) <=>
        listseg m p a l1 /\ listseg m a q (CONS (a,n) l2)`,
  REWRITE_TAC[LISTSEG_APPEND; listseg] THEN MESON_TAC[]);;

let LISTSEG_SNOC = prove
 (`!m p q l a n.
        listseg m p q (APPEND l [a,n]) <=>
        listseg m p a l /\ ~(a = word 0) /\ val(read (bytes64 a) m) = n /\
        read (bytes64 (word_add a (word 8))) m = q`,
  REWRITE_TAC[LISTSEG_APPEND_CONS; LISTSEG_SING]);;

let LISTSEG_TRANS = prove
 (`!m p r q l1 l2.
        listseg m p r l1 /\ listseg m r q l2
        ==> listseg m p q (APPEND l1 l2)`,
  REWRITE_TAC[LISTSEG_APPEND] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Unfolding at the head, and the NULL-terminated case.                      *)
(* ------------------------------------------------------------------------- *)

let LISTSEG_FROM_NULL = prove
 (`!m q l. listseg m (word 0) q l <=> l = [] /\ q = word 0`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC list_INDUCT THEN
  REWRITE_TAC[FORALL_PAIR_THM; listseg; NOT_CONS_NIL] THEN MESON_TAC[]);;

let LISTSEG_UNFOLD = prove
 (`!m p q l.
        ~(p = q)
        ==> (listseg m p q l <=>
             ~(p = word 0) /\
             ?l'. l = CONS (p,val(read (bytes64 p) m)) l' /\
                  listseg m (read (bytes64 (word_add p (word 8))) m) q l')`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC list_INDUCT THEN
  REWRITE_TAC[FORALL_PAIR_THM; listseg; CONS_11; PAIR_EQ] THEN
  MESON_TAC[NOT_CONS_NIL]);;

let LISTSEG_NULL = prove
 (`!m p l.
        listseg m p (word 0) l <=>
        if p = word 0 then l = []
        else ?l'. l = CONS (p,val(read (bytes64 p) m)) l' /\
                  listseg m (read (bytes64 (word_add p (word 8))) m)
                          (word 0) l'`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[LISTSEG_FROM_NULL; LISTSEG_UNFOLD]);;

let LISTSEG_STEP = prove
 (`!m p r q l1 l2.
        listseg m p r l1 /\ listseg m r q l2 /\ ~(r = q)
        ==> ~(r = word 0) /\
            ?l2'. l2 = CONS (r,val(read (bytes64 r) m)) l2' /\
                  listseg m p (read (bytes64 (word_add r (word 8))) m)
                          (APPEND l1 [r,val(read (bytes64 r) m)]) /\
                  listseg m (read (bytes64 (word_add r (word 8))) m) q l2'`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `r:int64 = q` THEN
  ASM_SIMP_TAC[LISTSEG_UNFOLD; LISTSEG_SNOC] THEN MESON_TAC[]);;

let LISTSEG_MEM = prove
 (`!m p q l a n.
        listseg m p q l /\ MEM (a,n) l
        ==> ~(a = word 0) /\ val(read (bytes64 a) m) = n`,
  REPEAT GEN_TAC THEN SPEC_TAC(`p:int64`,`p:int64`) THEN
  SPEC_TAC(`l:(int64#num)list`,`l:(int64#num)list`) THEN
  MATCH_MP_TAC list_INDUCT THEN
  REWRITE_TAC[FORALL_PAIR_THM; listseg; MEM; PAIR_EQ] THEN
  MESON_TAC[]);;

let LISTSEG_NOT_MEM_NULL = prove
 (`!m p q l. listseg m p q l ==> ~MEM (word 0) (MAP FST l)`,
  REWRITE_TAC[MEM_MAP; EXISTS_PAIR_THM; NOT_EXISTS_THM] THEN
  MESON_TAC[LISTSEG_MEM]);;

let LISTSEG_EQ_NIL = prove
 (`!m p q l.
        listseg m p q l /\ ~MEM q (MAP FST l) ==> (l = [] <=> p = q)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC list_INDUCT THEN
  REWRITE_TAC[FORALL_PAIR_THM; listseg; MAP; MEM; NOT_CONS_NIL] THEN
  MESON_TAC[]);;

let LISTSEG_NULL_EQ_NIL = prove
 (`!m p l. listseg m p (word 0) l ==> (l = [] <=> p = word 0)`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC list_INDUCT THEN
  REWRITE_TAC[FORALL_PAIR_THM; listseg; NOT_CONS_NIL] THEN MESON_TAC[]);;

let LISTSEG_LAST = prove
 (`!m p q l.
        listseg m p q l /\ ~(l = [])
        ==> read (bytes64 (word_add (FST(LAST l)) (word 8))) m = q`,
  REPEAT GEN_TAC THEN SPEC_TAC(`p:int64`,`p:int64`) THEN
  SPEC_TAC(`l:(int64#num)list`,`l:(int64#num)list`) THEN
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM; NOT_CONS_NIL] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `n:num`; `t:(int64#num)list`] THEN
  DISCH_TAC THEN GEN_TAC THEN REWRITE_TAC[LAST; listseg] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[listseg] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The end pointer is determined by the list, and the list by the end        *)
(* pointer if that is not one of the nodes (as for NULL).                    *)
(* ------------------------------------------------------------------------- *)

let LISTSEG_END = prove
 (`!m p q q' l. listseg m p q l /\ listseg m p q' l ==> q = q'`,
  REPEAT GEN_TAC THEN SPEC_TAC(`p:int64`,`p:int64`) THEN
  SPEC_TAC(`l:(int64#num)list`,`l:(int64#num)list`) THEN
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM; listseg] THEN
  MESON_TAC[]);;

let LISTSEG_UNIQUE = prove
 (`!m p q l1 l2.
        listseg m p q l1 /\ listseg m p q l2 /\
        ~MEM q (MAP FST l1) /\ ~MEM q (MAP FST l2)
        ==> l1 = l2`,
  REPEAT GEN_TAC THEN MAP_EVERY (fun t -> SPEC_TAC(t,t))
   [`l2:(int64#num)list`; `p:int64`; `l1:(int64#num)list`] THEN
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC list_INDUCT THEN
    REWRITE_TAC[FORALL_PAIR_THM; listseg; MAP; MEM] THEN MESON_TAC[];
    MAP_EVERY X_GEN_TAC [`a:int64`; `n:num`; `t:(int64#num)list`] THEN
    DISCH_TAC THEN GEN_TAC THEN MATCH_MP_TAC list_INDUCT THEN
    REWRITE_TAC[FORALL_PAIR_THM; listseg; MAP; MEM; CONS_11; PAIR_EQ] THEN
    CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`b:int64`; `k:num`; `u:(int64#num)list`] THEN
    DISCH_THEN(K ALL_TAC) THEN STRIP_TAC THEN
    SUBGOAL_THEN `b:int64 = a` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_MESON_TAC[]]);;

let LISTSEG_NULL_UNIQUE = prove
 (`!m p l1 l2.
        listseg m p (word 0) l1 /\ listseg m p (word 0) l2 ==> l1 = l2`,
  MESON_TAC[LISTSEG_UNIQUE; LISTSEG_NOT_MEM_NULL]);;

(* ------------------------------------------------------------------------- *)
(* Indexed form, for loop invariants with an iteration count. listseg_ptr    *)
(* l q i is the address of node i, or the end pointer q once i reaches the   *)
(* length of l.                                                              *)
(* ------------------------------------------------------------------------- *)

let listseg_ptr = new_definition
 `listseg_ptr (l:(int64#num)list) (q:int64) i =
        if i < LENGTH l then FST(EL i l) else q`;;

let LISTSEG_PTR_CLAUSES = prove
 (`(!q i. listseg_ptr [] q i = q) /\
   (!a n l q. listseg_ptr (CONS (a,n) l) q 0 = a) /\
   (!x l q i. listseg_ptr (CONS x l) q (SUC i) = listseg_ptr l q i) /\
   (!x l q i. listseg_ptr (CONS x l) q (i + 1) = listseg_ptr l q i)`,
  REWRITE_TAC[listseg_ptr; GSYM ADD1; LENGTH; LT_0; LT_SUC; CONJUNCT1 LT;
              EL; HD; TL]);;

let LISTSEG_PTR_EL = prove
 (`!l q i. i < LENGTH l ==> listseg_ptr l q i = FST(EL i l)`,
  SIMP_TAC[listseg_ptr]);;

let LISTSEG_PTR_LENGTH = prove
 (`!l q i. LENGTH l <= i ==> listseg_ptr l q i = q`,
  SIMP_TAC[listseg_ptr; GSYM NOT_LE]);;

let LISTSEG_PTR_APPEND = prove
 (`!l1 l2 q i.
        listseg_ptr (APPEND l1 l2) q (LENGTH l1 + i) = listseg_ptr l2 q i`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[APPEND; LENGTH; ADD_CLAUSES; LISTSEG_PTR_CLAUSES]);;

let LISTSEG_HEAD = prove
 (`!m p q l. listseg m p q l ==> p = listseg_ptr l q 0`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC list_INDUCT THEN
  SIMP_TAC[FORALL_PAIR_THM; listseg; LISTSEG_PTR_CLAUSES]);;

let LISTSEG_EL = prove
 (`!m p q l.
        listseg m p q l <=>
        p = listseg_ptr l q 0 /\
        !i. i < LENGTH l
            ==> ~(listseg_ptr l q i = word 0) /\
                val(read (bytes64 (listseg_ptr l q i)) m) = SND(EL i l) /\
                read (bytes64 (word_add (listseg_ptr l q i) (word 8))) m =
                listseg_ptr l q (i + 1)`,
  let lemma = prove
   (`!P k. (!i. i < SUC k ==> P i) <=> P 0 /\ (!i. i < k ==> P(SUC i))`,
    REPEAT GEN_TAC THEN EQ_TAC THEN STRIP_TAC THENL
     [ASM_SIMP_TAC[LT_0; LT_SUC]; INDUCT_TAC THEN ASM_SIMP_TAC[LT_SUC]]) in
  REPEAT GEN_TAC THEN SPEC_TAC(`p:int64`,`p:int64`) THEN
  SPEC_TAC(`l:(int64#num)list`,`l:(int64#num)list`) THEN
  MATCH_MP_TAC list_INDUCT THEN
  REWRITE_TAC[FORALL_PAIR_THM; listseg; LENGTH; CONJUNCT1 LT;
              LISTSEG_PTR_CLAUSES] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `n:num`; `t:(int64#num)list`] THEN
  DISCH_TAC THEN GEN_TAC THEN ASM_REWRITE_TAC[lemma] THEN
  REWRITE_TAC[LISTSEG_PTR_CLAUSES; EL; HD; TL] THEN
  REWRITE_TAC[ADD1] THEN CONV_TAC TAUT);;

let LISTSEG_PTR_STEP = prove
 (`!m p q l i.
        listseg m p q l /\ i < LENGTH l
        ==> ~(listseg_ptr l q i = word 0) /\
            read (bytes64 (listseg_ptr l q i)) m = word(SND(EL i l)) /\
            read (bytes64 (word_add (listseg_ptr l q i) (word 8))) m =
            listseg_ptr l q (i + 1)`,
  REWRITE_TAC[LISTSEG_EL] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o CONJUNCT2) ASSUME_TAC) THEN
  DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[WORD_VAL]);;

let LISTSEG_PTR_EQ_NULL = prove
 (`!m p l i.
        listseg m p (word 0) l
        ==> (listseg_ptr l (word 0) i = word 0 <=> LENGTH l <= i)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `LENGTH(l:(int64#num)list) <= i` THEN
  ASM_SIMP_TAC[LISTSEG_PTR_LENGTH] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NOT_LE]) THEN
  ASM_MESON_TAC[LISTSEG_PTR_STEP]);;

let LISTSEG_SPLIT = prove
 (`!m p q l i.
        listseg m p q l /\ i <= LENGTH l
        ==> ?l1 l2. l = APPEND l1 l2 /\ LENGTH l1 = i /\
                    listseg m p (listseg_ptr l q i) l1 /\
                    listseg m (listseg_ptr l q i) q l2`,
  REPEAT GEN_TAC THEN MAP_EVERY (fun t -> SPEC_TAC(t,t))
   [`i:num`; `p:int64`; `l:(int64#num)list`] THEN
  MATCH_MP_TAC list_INDUCT THEN
  REWRITE_TAC[FORALL_PAIR_THM; LENGTH; CONJUNCT1 LE] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`[]:(int64#num)list`; `[]:(int64#num)list`] THEN
    ASM_REWRITE_TAC[APPEND; LENGTH; listseg; LISTSEG_PTR_CLAUSES] THEN
    ASM_MESON_TAC[listseg];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `n:num`; `t:(int64#num)list`] THEN
  DISCH_TAC THEN X_GEN_TAC `p:int64` THEN INDUCT_TAC THENL
   [STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`[]:(int64#num)list`; `CONS (a:int64,n:num) t`] THEN
    ASM_REWRITE_TAC[APPEND; LENGTH; listseg; LISTSEG_PTR_CLAUSES] THEN
    ASM_MESON_TAC[listseg];
    REWRITE_TAC[LE_SUC; listseg] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`read (bytes64 (word_add a (word 8))) m`; `i:num`]) THEN
    ASM_REWRITE_TAC[LISTSEG_PTR_CLAUSES] THEN
    DISCH_THEN(X_CHOOSE_THEN `t1:(int64#num)list`
     (X_CHOOSE_THEN `t2:(int64#num)list` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`CONS (a:int64,n:num) t1`; `t2:(int64#num)list`] THEN
    ASM_REWRITE_TAC[APPEND; LENGTH; listseg]]);;

let LISTSEG_SPLIT_NODE = prove
 (`!m p q l i.
        listseg m p q l /\ i < LENGTH l
        ==> ?l1 l2. l = APPEND l1 (CONS (listseg_ptr l q i,SND(EL i l)) l2) /\
                    LENGTH l1 = i /\
                    listseg m p (listseg_ptr l q i) l1 /\
                    listseg m (listseg_ptr l q i) q
                            (CONS (listseg_ptr l q i,SND(EL i l)) l2)`,
  REPEAT GEN_TAC THEN MAP_EVERY (fun t -> SPEC_TAC(t,t))
   [`i:num`; `p:int64`; `l:(int64#num)list`] THEN
  MATCH_MP_TAC list_INDUCT THEN
  REWRITE_TAC[FORALL_PAIR_THM; LENGTH; CONJUNCT1 LT] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `n:num`; `t:(int64#num)list`] THEN
  DISCH_TAC THEN X_GEN_TAC `p:int64` THEN INDUCT_TAC THENL
   [REWRITE_TAC[LISTSEG_PTR_CLAUSES; EL; HD; LISTSEG_CONS] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`[]:(int64#num)list`; `t:(int64#num)list`] THEN
    ASM_REWRITE_TAC[APPEND; LENGTH; LISTSEG_NIL];
    ALL_TAC] THEN
  REWRITE_TAC[LISTSEG_PTR_CLAUSES; EL; TL; LT_SUC; LISTSEG_CONS] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL
   [`read (bytes64 (word_add a (word 8))) m`; `i:num`] o
   check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:(int64#num)list`
   (X_CHOOSE_THEN `t2:(int64#num)list` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`CONS (a:int64,n:num) t1`; `t2:(int64#num)list`] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhs(concl th) = `t:(int64#num)list`
      then GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th] else NO_TAC) THEN
    REWRITE_TAC[APPEND];
    ASM_REWRITE_TAC[LENGTH; LISTSEG_CONS] THEN ASM_MESON_TAC[LISTSEG_CONS]]);;

(* ------------------------------------------------------------------------- *)
(* The two fields of a node header, and headers inside chunks.               *)
(* ------------------------------------------------------------------------- *)

let LISTSEG_HEADER_FIELDS = prove
 (`!a:int64.
        nonoverlapping (a,8) (word_add a (word 8),8) /\
        contained (a,8) (a,16) /\ contained (word_add a (word 8),8) (a,16)`,
  GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING_CLAUSES; contained] THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[NONOVERLAPPING_MODULO_RMOD; CONTAINED_MODULO_LMOD;
              CONTAINED_MODULO_REFL] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NONOVERLAPPING_MODULO_OFFSET_SIMPLE_RIGHT THEN ARITH_TAC;
    ARITH_TAC;
    MATCH_MP_TAC CONTAINED_MODULO_OFFSET_SIMPLE THEN ARITH_TAC]);;

let LISTSEG_HEADER_CONTAINED = prove
 (`!(a:int64) n. 16 <= n ==> contained (a,16) (a,n)`,
  SIMP_TAC[contained; CONTAINED_MODULO_REFL]);;

let LISTSEG_HEADER_NONOVERLAPPING = prove
 (`!(b:int64) k x.
        nonoverlapping (b,k) (x,16)
        ==> nonoverlapping (b,k) (x,8) /\
            nonoverlapping (b,k) (word_add x (word 8),8)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
  MAP_EVERY EXISTS_TAC [`b:int64`; `k:num`; `x:int64`; `16`] THEN
  ASM_REWRITE_TAC[LISTSEG_HEADER_FIELDS] THEN
  REWRITE_TAC[contained; CONTAINED_MODULO_REFL; LE_REFL]);;

let LISTSEG_HEADERS_NONOVERLAPPING = prove
 (`!(a:int64) n b k.
        nonoverlapping (a,n) (b,k) /\ 16 <= n /\ 16 <= k
        ==> nonoverlapping (a,16) (b,16)`,
  MESON_TAC[NONOVERLAPPING_SUBREGIONS; LISTSEG_HEADER_CONTAINED]);;

let LISTSEG_READ_WRITE_FIELDS = prove
 (`(!(a:int64) y m. read (bytes64 a) (write (bytes64 a) y m) = y) /\
   (!(a:int64) b y m.
        nonoverlapping (a,8) (b,8)
        ==> read (bytes64 a) (write (bytes64 b) y m) = read (bytes64 a) m) /\
   (!(a:int64) y m.
        read (bytes64 a) (write (bytes64 (word_add a (word 8))) y m) =
        read (bytes64 a) m) /\
   (!(a:int64) y m.
        read (bytes64 (word_add a (word 8))) (write (bytes64 a) y m) =
        read (bytes64 (word_add a (word 8))) m)`,
  MATCH_MP_TAC(TAUT `p /\ q /\ (q ==> r /\ s) ==> p /\ q /\ r /\ s`) THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[READ_WRITE_VALID_COMPONENT; VALID_COMPONENT_BYTES64];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC READ_WRITE_ORTHOGONAL_COMPONENTS THEN
    REWRITE_TAC[bytes64] THEN
    MATCH_MP_TAC ORTHOGONAL_COMPONENTS_COMPOSE_LEFT THEN
    ASM_REWRITE_TAC[ORTHOGONAL_COMPONENTS_BYTES; GSYM nonoverlapping];
    MESON_TAC[LISTSEG_HEADER_FIELDS; NONOVERLAPPING_SYM]]);;

(* ------------------------------------------------------------------------- *)
(* Framing: a segment only depends on the 16-byte headers of its nodes.      *)
(* ------------------------------------------------------------------------- *)

let LISTSEG_FRAME_FIELDS = prove
 (`!m m' p q l.
        (!a n. MEM (a,n) l
               ==> read (bytes64 a) m' = read (bytes64 a) m /\
                   read (bytes64 (word_add a (word 8))) m' =
                   read (bytes64 (word_add a (word 8))) m)
        ==> (listseg m' p q l <=> listseg m p q l)`,
  REPEAT GEN_TAC THEN SPEC_TAC(`p:int64`,`p:int64`) THEN
  SPEC_TAC(`l:(int64#num)list`,`l:(int64#num)list`) THEN
  MATCH_MP_TAC list_INDUCT THEN
  REWRITE_TAC[FORALL_PAIR_THM; listseg; MEM; PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `n:num`; `t:(int64#num)list`] THEN
  DISCH_TAC THEN X_GEN_TAC `p:int64` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`a:int64`; `n:num`]) THEN REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]);;

let LISTSEG_FRAME = prove
 (`!m m' p q l.
        (!a n. MEM (a,n) l ==> read (bytes(a,16)) m' = read (bytes(a,16)) m)
        ==> (listseg m' p q l <=> listseg m p q l)`,
  let lemma = prove
   (`!(a:int64) (m:int64->byte) m'.
        read (bytes(a,16)) m' = read (bytes(a,16)) m
        ==> read (bytes64 a) m' = read (bytes64 a) m /\
            read (bytes64 (word_add a (word 8))) m' =
            read (bytes64 (word_add a (word 8))) m`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[bytes64; asword; through; READ_COMPONENT_COMPOSE; read] THEN
    REWRITE_TAC[READ_BYTES_EQ] THEN DISCH_TAC THEN
    CONJ_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[READ_BYTES_EQ] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC) in
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LISTSEG_FRAME_FIELDS THEN
  ASM_MESON_TAC[lemma]);;

let LISTSEG_WRITE = prove
 (`!(c:(int64->byte,A)component) y m p q l.
        (!a n. MEM (a,n) l ==> orthogonal_components (bytes(a,16)) c)
        ==> (listseg (write c y m) p q l <=> listseg m p q l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LISTSEG_FRAME THEN
  ASM_MESON_TAC[READ_WRITE_ORTHOGONAL_COMPONENTS]);;

let LISTSEG_WRITE_BYTES = prove
 (`!(b:int64) k y m p q l.
        (!a n. MEM (a,n) l ==> nonoverlapping (a,16) (b,k))
        ==> (listseg (write (bytes(b,k)) y m) p q l <=> listseg m p q l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LISTSEG_WRITE THEN
  ASM_MESON_TAC[ORTHOGONAL_COMPONENTS_BYTES; nonoverlapping]);;

let LISTSEG_WRITE_BYTES64 = prove
 (`!(b:int64) y m p q l.
        (!a n. MEM (a,n) l ==> nonoverlapping (a,16) (b,8))
        ==> (listseg (write (bytes64 b) y m) p q l <=> listseg m p q l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LISTSEG_WRITE THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[bytes64] THEN
  MATCH_MP_TAC ORTHOGONAL_COMPONENTS_SUB_RIGHT THEN
  ASM_MESON_TAC[ORTHOGONAL_COMPONENTS_BYTES; nonoverlapping]);;

let LISTSEG_WRITE_BYTES_DISJOINT = prove
 (`!(b:int64) k y m p q l.
        (!a n. MEM (a,n) l ==> 16 <= n /\ nonoverlapping (a,n) (b,k))
        ==> (listseg (write (bytes(b,k)) y m) p q l <=> listseg m p q l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LISTSEG_WRITE_BYTES THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
  ASM_MESON_TAC[LISTSEG_HEADER_CONTAINED; CONTAINED_MODULO_REFL; contained;
                LE_REFL]);;

let LISTSEG_FRAME_COMPONENT = prove
 (`!(c:(S,int64->byte)component) s s' p q l.
        (!a n. MEM (a,n) l
               ==> read (c :> bytes(a,16)) s' = read (c :> bytes(a,16)) s)
        ==> (listseg (read c s') p q l <=> listseg (read c s) p q l)`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; LISTSEG_FRAME]);;

let LISTSEG_MAYCHANGE = prove
 (`!(c:(S,int64->byte)component) (cs:((S,A)component)list) s s' p q l.
        (!a n. MEM (a,n) l
               ==> ALL (orthogonal_components (c :> bytes(a,16))) cs) /\
        MAYCHANGE cs s s'
        ==> (listseg (read c s') p q l <=> listseg (read c s) p q l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LISTSEG_FRAME_COMPONENT THEN
  ASM_MESON_TAC[MAYCHANGE_PRESERVES_ORTHOGONAL_COMPONENT]);;

(* ------------------------------------------------------------------------- *)
(* Updating nodes: redirecting a link, unlinking, linking in and resizing.   *)
(* In each case the written fields must miss the other nodes' headers.       *)
(* ------------------------------------------------------------------------- *)

let LISTSEG_WRITE_NEXT = prove
 (`!m p q l1 a n r l2.
        listseg m p a l1 /\ ~(a = word 0) /\ val(read (bytes64 a) m) = n /\
        listseg m r q l2 /\
        (!b k. MEM (b,k) (APPEND l1 l2)
               ==> nonoverlapping (b,16) (word_add a (word 8),8))
        ==> listseg (write (bytes64 (word_add a (word 8))) r m) p q
                    (APPEND l1 (CONS (a,n) l2))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[LISTSEG_APPEND_CONS; LISTSEG_CONS] THEN
  REWRITE_TAC[LISTSEG_READ_WRITE_FIELDS] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) LISTSEG_WRITE_BYTES64 o snd) THEN
  ANTS_TAC THEN ASM_MESON_TAC[MEM_APPEND]);;

let LISTSEG_REMOVE = prove
 (`!m p q l1 a n b k l2.
        listseg m p q (APPEND l1 (CONS (a,n) (CONS (b,k) l2))) /\
        (!c j. MEM (c,j) (APPEND l1 l2)
               ==> nonoverlapping (c,16) (word_add a (word 8),8))
        ==> listseg (write (bytes64 (word_add a (word 8)))
                           (read (bytes64 (word_add b (word 8))) m) m)
                    p q (APPEND l1 (CONS (a,n) l2))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
   (STRIP_ASSUME_TAC o REWRITE_RULE[LISTSEG_APPEND_CONS; LISTSEG_CONS])
   ASSUME_TAC) THEN
  MATCH_MP_TAC LISTSEG_WRITE_NEXT THEN ASM_REWRITE_TAC[]);;

let LISTSEG_INSERT_HEAD = prove
 (`!m p q l x k.
        listseg m p q l /\ ~(x = word 0) /\ val(read (bytes64 x) m) = k /\
        (!b j. MEM (b,j) l ==> nonoverlapping (b,16) (x,16))
        ==> listseg (write (bytes64 (word_add x (word 8))) p m) x q
                    (CONS (x,k) l)`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[LISTSEG_CONS; LISTSEG_READ_WRITE_FIELDS] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) LISTSEG_WRITE_BYTES64 o snd) THEN
  ANTS_TAC THEN ASM_MESON_TAC[LISTSEG_HEADER_NONOVERLAPPING]);;

let LISTSEG_INSERT = prove
 (`!m p q l1 a n l2 x k.
        listseg m p q (APPEND l1 (CONS (a,n) l2)) /\
        ~(x = word 0) /\ val(read (bytes64 x) m) = k /\
        (!b j. MEM (b,j) (APPEND l1 (CONS (a,n) l2))
               ==> nonoverlapping (b,16) (x,16)) /\
        (!b j. MEM (b,j) (APPEND l1 l2)
               ==> nonoverlapping (b,16) (word_add a (word 8),8))
        ==> listseg (write (bytes64 (word_add a (word 8))) x
                      (write (bytes64 (word_add x (word 8)))
                             (read (bytes64 (word_add a (word 8))) m) m))
                    p q (APPEND l1 (CONS (a,n) (CONS (x,k) l2)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
   (STRIP_ASSUME_TAC o REWRITE_RULE[LISTSEG_APPEND_CONS; LISTSEG_CONS])
   STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `y = read (bytes64 (word_add a (word 8))) m` THEN
  MATCH_MP_TAC LISTSEG_WRITE_NEXT THEN REPEAT CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) LISTSEG_WRITE_BYTES64 o snd) THEN
    ANTS_TAC THEN ASM_MESON_TAC[LISTSEG_HEADER_NONOVERLAPPING; MEM_APPEND];
    ASM_REWRITE_TAC[];
    W(MP_TAC o PART_MATCH (lhand o rand)
       (CONJUNCT1(CONJUNCT2 LISTSEG_READ_WRITE_FIELDS)) o
       rand o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[LISTSEG_HEADER_NONOVERLAPPING; NONOVERLAPPING_SYM;
                    MEM_APPEND; MEM];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC LISTSEG_INSERT_HEAD THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[MEM_APPEND; MEM];
    REWRITE_TAC[MEM_APPEND; MEM; PAIR_EQ] THEN
    ASM_MESON_TAC[LISTSEG_HEADER_NONOVERLAPPING; NONOVERLAPPING_SYM;
                  MEM_APPEND; MEM]]);;

let LISTSEG_WRITE_SIZE = prove
 (`!m p q l1 a n l2 k.
        listseg m p q (APPEND l1 (CONS (a,n) l2)) /\ k < 2 EXP 64 /\
        (!b j. MEM (b,j) (APPEND l1 l2) ==> nonoverlapping (b,16) (a,8))
        ==> listseg (write (bytes64 a) (word k) m) p q
                    (APPEND l1 (CONS (a,k) l2))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
   (STRIP_ASSUME_TAC o REWRITE_RULE[LISTSEG_APPEND_CONS; LISTSEG_CONS])
   STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[LISTSEG_APPEND_CONS; LISTSEG_CONS] THEN
  REWRITE_TAC[LISTSEG_READ_WRITE_FIELDS] THEN
  ASM_SIMP_TAC[VAL_WORD_EQ; DIMINDEX_64] THEN CONJ_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) LISTSEG_WRITE_BYTES64 o snd) THEN
  ANTS_TAC THEN ASM_MESON_TAC[MEM_APPEND]);;

let LISTSEG_WRITE_NODE = prove
 (`!m r q l x k.
        listseg m r q l /\ ~(x = word 0) /\ k < 2 EXP 64 /\
        (!b j. MEM (b,j) l ==> nonoverlapping (b,16) (x,16))
        ==> listseg (write (bytes64 (word_add x (word 8))) r
                      (write (bytes64 x) (word k) m))
                    x q (CONS (x,k) l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LISTSEG_INSERT_HEAD THEN
  ASM_SIMP_TAC[LISTSEG_READ_WRITE_FIELDS; VAL_WORD_EQ; DIMINDEX_64] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) LISTSEG_WRITE_BYTES64 o snd) THEN
  ANTS_TAC THEN ASM_MESON_TAC[LISTSEG_HEADER_NONOVERLAPPING]);;

(* ------------------------------------------------------------------------- *)
(* Address-sorted lists of disjoint chunks.                                  *)
(* ------------------------------------------------------------------------- *)

let sorted_chunks = new_definition
 `sorted_chunks (l:(int64#num)list) <=>
        PAIRWISE (\x y. val(FST x) + SND x <= val(FST y)) l /\
        ALL (\x. val(FST x) + SND x <= 2 EXP 64) l`;;

let SORTED_CHUNKS_CLAUSES = prove
 (`sorted_chunks [] /\
   (!a n l. sorted_chunks (CONS (a,n) l) <=>
            val a + n <= 2 EXP 64 /\
            (!b k. MEM (b,k) l ==> val a + n <= val b) /\
            sorted_chunks l)`,
  REWRITE_TAC[sorted_chunks; PAIRWISE; ALL; GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  CONV_TAC TAUT);;

let SORTED_CHUNKS_APPEND = prove
 (`!l1 l2.
        sorted_chunks (APPEND l1 l2) <=>
        sorted_chunks l1 /\ sorted_chunks l2 /\
        (!a n b k. MEM (a,n) l1 /\ MEM (b,k) l2 ==> val a + n <= val b)`,
  REWRITE_TAC[sorted_chunks; PAIRWISE_APPEND; ALL_APPEND; FORALL_PAIR_THM] THEN
  CONV_TAC TAUT);;

let SORTED_CHUNKS_CONS_CONS = prove
 (`!a n b k l.
        sorted_chunks (CONS (a,n) (CONS (b,k) l)) <=>
        val(a:int64) + n <= val(b:int64) /\ sorted_chunks (CONS (b,k) l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SORTED_CHUNKS_CLAUSES; MEM; PAIR_EQ] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [ASM_MESON_TAC[];
    CONJ_TAC THENL
     [MP_TAC(ISPEC `b:int64` VAL_BOUND_64) THEN ASM_ARITH_TAC;
      MAP_EVERY X_GEN_TAC [`c:int64`; `j:num`] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`c:int64`; `j:num`]) THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]]);;

let SORTED_CHUNKS_INSERT = prove
 (`!l1 l2 a n.
        sorted_chunks (APPEND l1 (CONS (a,n) l2)) <=>
        sorted_chunks (APPEND l1 l2) /\ val a + n <= 2 EXP 64 /\
        (!b k. MEM (b,k) l1 ==> val b + k <= val a) /\
        (!b k. MEM (b,k) l2 ==> val a + n <= val b)`,
  REWRITE_TAC[SORTED_CHUNKS_APPEND; SORTED_CHUNKS_CLAUSES; MEM; PAIR_EQ] THEN
  MESON_TAC[]);;

let SORTED_CHUNKS_REMOVE = prove
 (`!l1 x l2.
        sorted_chunks (APPEND l1 (CONS x l2))
        ==> sorted_chunks (APPEND l1 l2)`,
  REWRITE_TAC[FORALL_PAIR_THM; SORTED_CHUNKS_INSERT] THEN MESON_TAC[]);;

let SORTED_CHUNKS_SUBCHUNK = prove
 (`!l1 a n l2 a' n'.
        sorted_chunks (APPEND l1 (CONS (a,n) l2)) /\
        val a <= val a' /\ val a' + n' <= val a + n
        ==> sorted_chunks (APPEND l1 (CONS (a',n') l2))`,
  REWRITE_TAC[SORTED_CHUNKS_INSERT] THEN MESON_TAC[LE_TRANS]);;

let SORTED_CHUNKS_MERGE = prove
 (`!l1 a n b k l2.
        sorted_chunks (APPEND l1 (CONS (a,n) (CONS (b,k) l2))) /\
        val a + n = val b
        ==> sorted_chunks (APPEND l1 (CONS (a,n + k) l2))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SORTED_CHUNKS_INSERT; MEM; PAIR_EQ] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ADD_ASSOC]);;

let SORTED_CHUNKS_MEM = prove
 (`!l a n. sorted_chunks l /\ MEM (a,n) l ==> val a + n <= 2 EXP 64`,
  REWRITE_TAC[sorted_chunks; GSYM ALL_MEM] THEN MESON_TAC[FST; SND]);;

let SORTED_CHUNKS_DISJOINT = prove
 (`!l1 a n l2 b k.
        sorted_chunks (APPEND l1 (CONS (a,n) l2)) /\ MEM (b,k) (APPEND l1 l2)
        ==> nonoverlapping (a:int64,n) (b,k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(b:int64) + k <= 2 EXP 64` ASSUME_TAC THENL
   [ASM_MESON_TAC[SORTED_CHUNKS_MEM; SORTED_CHUNKS_REMOVE]; ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[SORTED_CHUNKS_INSERT; MEM_APPEND] THEN STRIP_TAC THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; DIMINDEX_64] THEN DISCH_TAC THEN
  MATCH_MP_TAC NONOVERLAPPING_MODULO_SIMPLE THENL
   [SUBGOAL_THEN `val(b:int64) + k <= val(a:int64)` MP_TAC THENL
     [ASM_MESON_TAC[]; ASM_ARITH_TAC];
    SUBGOAL_THEN `val(a:int64) + n <= val(b:int64)` MP_TAC THENL
     [ASM_MESON_TAC[]; ASM_ARITH_TAC]]);;

let SORTED_CHUNKS_EL = prove
 (`!l i j.
        sorted_chunks l /\ i < j /\ j < LENGTH l
        ==> val(FST(EL i l)) + SND(EL i l) <= val(FST(EL j l))`,
  MATCH_MP_TAC list_INDUCT THEN
  REWRITE_TAC[FORALL_PAIR_THM; LENGTH; CONJUNCT1 LT] THEN
  REWRITE_TAC[SORTED_CHUNKS_CLAUSES] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `n:num`; `t:(int64#num)list`] THEN
  DISCH_TAC THEN MATCH_MP_TAC num_INDUCTION THEN CONJ_TAC THENL
   [ALL_TAC; X_GEN_TAC `i:num` THEN DISCH_THEN(K ALL_TAC)] THEN
  MATCH_MP_TAC num_INDUCTION THEN
  REWRITE_TAC[LT_REFL; CONJUNCT1 LT; LT_0; LT_SUC; EL; HD; TL] THEN
  X_GEN_TAC `j:num` THEN DISCH_THEN(K ALL_TAC) THENL
   [STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`FST(EL j (t:(int64#num)list))`; `SND(EL j (t:(int64#num)list))`] o
     check (is_forall o concl)) THEN
    ASM_SIMP_TAC[PAIR; MEM_EL];
    ASM_MESON_TAC[]]);;

let SORTED_CHUNKS_LT = prove
 (`!l i j.
        sorted_chunks l /\ (!a n. MEM (a,n) l ==> ~(n = 0)) /\
        i < j /\ j < LENGTH l
        ==> val(FST(EL i l)) < val(FST(EL j l))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`l:(int64#num)list`; `i:num`; `j:num`] SORTED_CHUNKS_EL) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`FST(EL i (l:(int64#num)list))`; `SND(EL i (l:(int64#num)list))`]) THEN
  ASM_SIMP_TAC[PAIR; MEM_EL; LT_TRANS] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Chunks that do not wrap around the address space, compared as intervals   *)
(* of addresses.                                                             *)
(* ------------------------------------------------------------------------- *)

let CONTAINED_CHUNKS = prove
 (`!(a:int64) n b m.
        val b <= val a /\ val a + n <= val b + m ==> contained (a,n) (b,m)`,
  REWRITE_TAC[contained; DIMINDEX_64] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONTAINED_MODULO_SIMPLE THEN ASM_REWRITE_TAC[]);;

let NONOVERLAPPING_CHUNKS = prove
 (`!(a:int64) n b m.
        (val a + n <= val b \/ val b + m <= val a) /\
        val a + n <= 2 EXP 64 /\ val b + m <= 2 EXP 64
        ==> nonoverlapping (a,n) (b,m)`,
  REWRITE_TAC[nonoverlapping; DIMINDEX_64] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NONOVERLAPPING_MODULO_SIMPLE THEN
  MP_TAC(ISPEC `a:int64` VAL_BOUND_64) THEN
  MP_TAC(ISPEC `b:int64` VAL_BOUND_64) THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* List facts that come up with lists of chunks. A list with an element      *)
(* satisfying P splits at the first one, which is where a walk testing P     *)
(* stops. Two members of a PAIRWISE list are equal or related one way round. *)
(* Filtering keeps PAIRWISE, and filtering with a predicate that holds       *)
(* throughout changes nothing.                                               *)
(* ------------------------------------------------------------------------- *)

let EX_SPLIT_FIRST = prove
 (`!P (l:A list).
        EX P l
        ==> ?l1 x l2. l = APPEND l1 (CONS x l2) /\ ALL (\y. ~P y) l1 /\ P x`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[EX] THEN STRIP_TAC THENL
   [MAP_EVERY EXISTS_TAC [`[]:A list`; `h:A`; `t:A list`] THEN
    ASM_REWRITE_TAC[APPEND; ALL];
    ASM_CASES_TAC `(P:A->bool) h` THENL
     [MAP_EVERY EXISTS_TAC [`[]:A list`; `h:A`; `t:A list`] THEN
      ASM_REWRITE_TAC[APPEND; ALL];
      FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `l1:A list` (X_CHOOSE_THEN `x:A`
       (X_CHOOSE_THEN `l2:A list` STRIP_ASSUME_TAC))) THEN
      MAP_EVERY EXISTS_TAC [`CONS (h:A) l1`; `x:A`; `l2:A list`] THEN
      ASM_REWRITE_TAC[APPEND; ALL]]]);;

let PAIRWISE_MEM = prove
 (`!R (l:A list) x y.
        PAIRWISE R l /\ MEM x l /\ MEM y l ==> x = y \/ R x y \/ R y x`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[PAIRWISE; MEM; GSYM ALL_MEM] THEN ASM_MESON_TAC[]);;

let PAIRWISE_FILTER = prove
 (`!R P (l:A list). PAIRWISE R l ==> PAIRWISE R (FILTER P l)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[PAIRWISE; FILTER] THEN
  STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[PAIRWISE; ALL_FILTER] THEN
  UNDISCH_TAC `ALL ((R:A->A->bool) h) t` THEN
  MATCH_MP_TAC MONO_ALL THEN SIMP_TAC[]);;

let FILTER_EQ_SELF = prove
 (`!P (l:A list). ALL P l ==> FILTER P l = l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_SIMP_TAC[FILTER; ALL]);;

(* ------------------------------------------------------------------------- *)
(* For chunks of nonzero size, a sorted list in which no chunk ends where    *)
(* another starts is one in which each chunk ends strictly before the later  *)
(* ones start. The strict form is the easier one to keep through updates.   *)
(* ------------------------------------------------------------------------- *)

let SORTED_CHUNKS_STRICT = prove
 (`!l:(int64#num)list.
        ALL (\(a,m). 0 < m) l
        ==> (sorted_chunks l /\
             (!a m c j. MEM (a,m) l /\ MEM (c,j) l ==> ~(val a + m = val c)) <=>
             PAIRWISE (\(c:int64,m:num) (d:int64,j:num). val c + m < val d) l /\
             ALL (\(a:int64,m). val a + m <= 2 EXP 64) l)`,
  let is_pairwise tm =
    try fst(dest_const(rator(rator tm))) = "PAIRWISE" with Failure _ -> false in
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[sorted_chunks] THEN
  MATCH_MP_TAC(TAUT `(r <=> r') /\ (r ==> (p /\ q <=> p'))
                     ==> ((p /\ r) /\ q <=> p' /\ r')`) THEN
  CONJ_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM];
    DISCH_TAC] THEN
  EQ_TAC THEN STRIP_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o
      MATCH_MP (REWRITE_RULE[IMP_CONJ] PAIRWISE_IMPLIES) o
      check (is_pairwise o concl)) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:int64`; `m:num`; `c:int64`; `j:num`] THEN
    REPEAT DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`a:int64`; `m:num`; `c:int64`; `j:num`] o
      check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o
      MATCH_MP (REWRITE_RULE[IMP_CONJ] PAIRWISE_IMPLIES) o
      check (is_pairwise o concl)) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `m:num`; `c:int64`; `j:num`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`(a:int64,m:num)`; `(c:int64,j:num)`] o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] PAIRWISE_MEM) o
    check (is_pairwise o concl)) THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN
  UNDISCH_TAC `ALL (\(a:int64,m). 0 < m) l` THEN
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  DISCH_THEN(MP_TAC o SPECL [`a:int64`; `m:num`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  DISCH_THEN(DISJ_CASES_THEN2 (CONJUNCTS_THEN SUBST_ALL_TAC) ASSUME_TAC) THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Node updates with the disjointness conditions read off sorted_chunks, for *)
(* chunks of at least 16 bytes so that each header lies in its own chunk.    *)
(* ------------------------------------------------------------------------- *)

let LISTSEG_REMOVE_SORTED = prove
 (`!m p q l1 a n b k l2.
        listseg m p q (APPEND l1 (CONS (a,n) (CONS (b,k) l2))) /\
        sorted_chunks (APPEND l1 (CONS (a,n) (CONS (b,k) l2))) /\
        (!c j. MEM (c,j) (APPEND l1 (CONS (a,n) (CONS (b,k) l2)))
               ==> 16 <= j)
        ==> listseg (write (bytes64 (word_add a (word 8)))
                           (read (bytes64 (word_add b (word 8))) m) m)
                    p q (APPEND l1 (CONS (a,n) l2))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LISTSEG_REMOVE THEN
  EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`c:int64`; `j:num`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l1:(int64#num)list`; `a:int64`; `n:num`;
                 `CONS (b:int64,k:num) l2`; `c:int64`; `j:num`]
         SORTED_CHUNKS_DISJOINT) THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[MEM_APPEND; MEM]) THEN
    ASM_REWRITE_TAC[MEM_APPEND; MEM] THEN ASM_MESON_TAC[];
    DISCH_TAC] THEN
  SUBGOAL_THEN `16 <= n /\ 16 <= j` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MEM_APPEND; MEM]) THEN
    ASM_MESON_TAC[MEM_APPEND; MEM];
    ASM_MESON_TAC[LISTSEG_HEADERS_NONOVERLAPPING;
                  LISTSEG_HEADER_NONOVERLAPPING; NONOVERLAPPING_SYM]]);;

let LISTSEG_INSERT_SORTED = prove
 (`!m p q l1 a n x k l2.
        listseg m p q (APPEND l1 (CONS (a,n) l2)) /\
        val(read (bytes64 x) m) = k /\
        sorted_chunks (APPEND l1 (CONS (a,n) (CONS (x,k) l2))) /\
        (!c j. MEM (c,j) (APPEND l1 (CONS (a,n) (CONS (x,k) l2)))
               ==> 16 <= j)
        ==> listseg (write (bytes64 (word_add a (word 8))) x
                      (write (bytes64 (word_add x (word 8)))
                             (read (bytes64 (word_add a (word 8))) m) m))
                    p q (APPEND l1 (CONS (a,n) (CONS (x,k) l2)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LISTSEG_INSERT THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `16 <= n /\ 16 <= k` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[MEM_APPEND; MEM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(a:int64) + n <= val(x:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `sorted_chunks (APPEND l1 (CONS (a:int64,n:num) (CONS (x,k) l2)))` THEN
    REWRITE_TAC[SORTED_CHUNKS_INSERT; MEM] THEN MESON_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ_0] THEN ASM_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`b:int64`; `j:num`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`APPEND l1 [a:int64,n:num]`; `x:int64`; `k:num`;
                   `l2:(int64#num)list`; `b:int64`; `j:num`]
           SORTED_CHUNKS_DISJOINT) THEN
    REWRITE_TAC[GSYM APPEND_ASSOC; APPEND] THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN SUBGOAL_THEN `16 <= j` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `b:int64` THEN
      UNDISCH_TAC `MEM (b:int64,j:num) (APPEND l1 (CONS (a,n) l2))` THEN
      REWRITE_TAC[MEM_APPEND; MEM] THEN MESON_TAC[];
      ASM_MESON_TAC[LISTSEG_HEADERS_NONOVERLAPPING; NONOVERLAPPING_SYM]];
    MAP_EVERY X_GEN_TAC [`b:int64`; `j:num`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l1:(int64#num)list`; `a:int64`; `n:num`;
                   `CONS (x:int64,k:num) l2`; `b:int64`; `j:num`]
           SORTED_CHUNKS_DISJOINT) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [UNDISCH_TAC `MEM (b:int64,j:num) (APPEND l1 l2)` THEN
      REWRITE_TAC[MEM_APPEND; MEM] THEN MESON_TAC[];
      DISCH_TAC] THEN
    SUBGOAL_THEN `16 <= j` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `b:int64` THEN
      UNDISCH_TAC `MEM (b:int64,j:num) (APPEND l1 l2)` THEN
      REWRITE_TAC[MEM_APPEND; MEM] THEN MESON_TAC[];
      ASM_MESON_TAC[LISTSEG_HEADERS_NONOVERLAPPING;
                    LISTSEG_HEADER_NONOVERLAPPING; NONOVERLAPPING_SYM]]]);;

let LISTSEG_INSERT_HEAD_SORTED = prove
 (`!m p q l x k.
        listseg m p q l /\ ~(x = word 0) /\ val(read (bytes64 x) m) = k /\
        sorted_chunks (CONS (x,k) l) /\
        (!c j. MEM (c,j) (CONS (x,k) l) ==> 16 <= j)
        ==> listseg (write (bytes64 (word_add x (word 8))) p m) x q
                    (CONS (x,k) l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LISTSEG_INSERT_HEAD THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`b:int64`; `j:num`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`[]:(int64#num)list`; `x:int64`; `k:num`;
                 `l:(int64#num)list`; `b:int64`; `j:num`]
         SORTED_CHUNKS_DISJOINT) THEN
  ASM_REWRITE_TAC[APPEND] THEN DISCH_TAC THEN
  SUBGOAL_THEN `16 <= k /\ 16 <= j` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MEM];
    ASM_MESON_TAC[LISTSEG_HEADERS_NONOVERLAPPING; NONOVERLAPPING_SYM]]);;

(* ------------------------------------------------------------------------- *)
(* Stepping a loop invariant over one node. LISTSEG_STEP_TAC `i` takes the   *)
(* first assumption listseg (read c s) p q l (or listseg m p q l) for which  *)
(* i < LENGTH l is an assumption or follows by ASM_ARITH_TAC, and adds       *)
(*                                                                           *)
(*   i < LENGTH l                                                            *)
(*   ~(listseg_ptr l q i = word 0)                                           *)
(*   read (c :> bytes64 (listseg_ptr l q i)) s = word(SND(EL i l))           *)
(*   read (c :> bytes64 (word_add (listseg_ptr l q i) (word 8))) s =         *)
(*   listseg_ptr l q (i + 1)                                                 *)
(*                                                                           *)
(* so that simulating the loads of the size and the next pointer of node i   *)
(* gives the values that the invariant at i + 1 needs. With many arithmetic  *)
(* assumptions it is quicker to establish i < LENGTH l first.                *)
(* ------------------------------------------------------------------------- *)

let LISTSEG_STEP_TAC =
  let pth = prove
   (`!(c:(S,int64->byte)component) s p q l i.
        listseg (read c s) p q l /\ i < LENGTH l
        ==> ~(listseg_ptr l q i = word 0) /\
            read (c :> bytes64 (listseg_ptr l q i)) s = word(SND(EL i l)) /\
            read (c :> bytes64 (word_add (listseg_ptr l q i) (word 8))) s =
            listseg_ptr l q (i + 1)`,
    REWRITE_TAC[READ_COMPONENT_COMPOSE; LISTSEG_PTR_STEP]) in
  let is_listseg tm =
    match strip_comb tm with
      Const("listseg",_),[_;_;_;_] -> true
    | _ -> false in
  let length_tm = `LENGTH:(int64#num)list->num` in
  fun itm (asl,w as gl) ->
    let tac th =
      let btm = mk_binary "<" (itm,mk_comb(length_tm,rand(concl th))) in
      SUBGOAL_THEN btm
       (fun bth -> let cth = CONJ th bth in
                   MAP_EVERY ASSUME_TAC
                    (bth::CONJUNCTS(try MATCH_MP pth cth
                                    with Failure _ ->
                                      MATCH_MP LISTSEG_PTR_STEP cth)))
      THENL [FIRST_ASSUM ACCEPT_TAC ORELSE ASM_ARITH_TAC; ALL_TAC] in
    let ths = filter (is_listseg o concl) (map snd asl) in
    if ths = [] then failwith "LISTSEG_STEP_TAC: no listseg assumption" else
    MAP_FIRST tac ths gl;;

(* ------------------------------------------------------------------------- *)
(* Carrying a segment across a frame. LISTSEG_FRAME_TAC proves a goal        *)
(* listseg (read c s') p q l from assumptions                                *)
(*                                                                           *)
(*   listseg (read c s) p q l                                                *)
(*   C s s'               where C is built from MAYCHANGE lists with ,,      *)
(*   !a n. MEM (a,n) l ==> ...   (optional) disjointness of each node        *)
(*                                                                           *)
(* by checking that every component written by C is orthogonal to the       *)
(* 16-byte header of each node, using the nonoverlapping facts that the      *)
(* last kind of assumption gives for a node. This is the side condition of   *)
(* ENSURES_FRAME_INVARIANT for an invariant listseg (read memory s) p q l,   *)
(* after REPEAT STRIP_TAC. Abbreviations such as SOME_FLAGS in C need to be  *)
(* expanded first.                                                           *)
(* ------------------------------------------------------------------------- *)

let LISTSEG_FRAME_TAC =
  let pth = prove
   (`!(c:(S,int64->byte)component) s s' p q l.
        listseg (read c s) p q l /\
        (!a n. MEM (a,n) l
               ==> read (c :> bytes(a,16)) s' = read (c :> bytes(a,16)) s)
        ==> listseg (read c s') p q l`,
    MESON_TAC[LISTSEG_FRAME_COMPONENT]) in
  let frame_tac =
    REWRITE_TAC[MAYCHANGE; SEQ_ID] THEN REWRITE_TAC[GSYM SEQ_ASSOC] THEN
    PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[ASSIGNS_THM] THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    READ_OVER_WRITE_ORTHOGONAL_TAC in
  let dest_listseg tm =
    match strip_comb tm with
      Const("listseg",_),[m;p;q;l] -> m,p,q,l
    | _ -> failwith "dest_listseg" in
  fun (asl,w as gl) ->
    let m',p,q,l = dest_listseg w in
    let rd,s' = dest_comb m' in
    let is_old th =
      try let m,p0,q0,l0 = dest_listseg(concl th) in
          p0 = p && q0 = q && l0 = l && is_comb m &&
          rator m = rd && not(rand m = s')
      with Failure _ -> false in
    let jth = try snd(find (is_old o snd) asl) with Failure _ ->
      failwith "LISTSEG_FRAME_TAC: no listseg assumption for the old state" in
    let s = let m,_,_,_ = dest_listseg(concl jth) in rand m in
    let is_frame th =
      let tm = concl th in
      is_comb tm && rand tm = s' && is_comb(rator tm) && rand(rator tm) = s in
    let fth = try snd(find (is_frame o snd) asl) with Failure _ ->
      failwith "LISTSEG_FRAME_TAC: no frame relating the two states" in
    (MATCH_MP_TAC pth THEN EXISTS_TAC s THEN
     CONJ_TAC THENL [ACCEPT_TAC jth; ALL_TAC] THEN
     GEN_TAC THEN GEN_TAC THEN
     DISCH_THEN(fun mth ->
       ASSUME_TAC mth THEN
       MAP_EVERY (fun th -> try STRIP_ASSUME_TAC(MATCH_MP th mth)
                            with Failure _ -> ALL_TAC) (map snd asl)) THEN
     MP_TAC fth THEN frame_tac) gl;;

(* ------------------------------------------------------------------------- *)
(* Framing by containment. Bytes inside a region are unchanged if the whole  *)
(* region is, so a segment whose nodes all lie in one region, such as a heap *)
(* that a free list lives in, is carried by that region alone.               *)
(* ------------------------------------------------------------------------- *)

let READ_BYTES_CONTAINED_EQ = prove
 (`!(c:(S,int64->byte)component) a n b m s s'.
        contained (a,n) (b,m) /\
        read (c :> bytes(b,m)) s' = read (c :> bytes(b,m)) s
        ==> read (c :> bytes(a,n)) s' = read (c :> bytes(a,n)) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_EQ] THEN
  REWRITE_TAC[CONTAINED] THEN MESON_TAC[]);;

let LISTSEG_FRAME_CONTAINED = prove
 (`!(c:(S,int64->byte)component) b m s s' p q l.
        (!a n. MEM (a,n) l ==> contained (a,16) (b,m)) /\
        read (c :> bytes(b,m)) s' = read (c :> bytes(b,m)) s
        ==> (listseg (read c s') p q l <=> listseg (read c s) p q l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LISTSEG_FRAME_COMPONENT THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC READ_BYTES_CONTAINED_EQ THEN
  MAP_EVERY EXISTS_TAC [`b:int64`; `m:num`] THEN ASM_MESON_TAC[]);;

(*** Every pointer of a segment that ends at a nonzero address is nonzero,
 *** so a walk that compares each pointer with the end never sees NULL.
 ***)

let LISTSEG_PTR_NONZERO = prove
 (`!m p q l i.
        listseg m p q l /\ ~(q = word 0) ==> ~(listseg_ptr l q i = word 0)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `i < LENGTH(l:(int64#num)list)` THENL
   [ASM_MESON_TAC[LISTSEG_PTR_STEP];
    ASM_MESON_TAC[LISTSEG_PTR_LENGTH; NOT_LT]]);;

(* ------------------------------------------------------------------------- *)
(* Framing by the bytes outside a list of regions W, such as the words that  *)
(* a piece of code writes. Facts about regions disjoint from all of W hold   *)
(* in any state that agrees on the bytes outside W.                          *)
(* ------------------------------------------------------------------------- *)

let READ_BYTES_EQ_BYTES8 = prove
 (`!(c:(S,int64->byte)component) a n s s'.
        read (c :> bytes(a,n)) s' = read (c :> bytes(a,n)) s <=>
        !i. i < n
            ==> read (c :> bytes8(word_add a (word i))) s' =
                read (c :> bytes8(word_add a (word i))) s`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_EQ; BYTES8_ELEMENT;
              READ_ELEMENT]);;

let BYTES_OUTSIDE_EQ = prove
 (`!(c:(S,int64->byte)component) a n W s s'.
        ALL (nonoverlapping (a,n)) W /\
        (!x. ALL (nonoverlapping (x,1)) W
             ==> read (c :> bytes8 x) s' = read (c :> bytes8 x) s)
        ==> read (c :> bytes(a,n)) s' = read (c :> bytes(a,n)) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[READ_BYTES_EQ_BYTES8] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  UNDISCH_TAC `ALL (nonoverlapping (a:int64,n)) W` THEN
  MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r1:int64`; `r2:num`] THEN DISCH_TAC THEN
  MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
  MAP_EVERY EXISTS_TAC [`a:int64`; `n:num`; `r1:int64`; `r2:num`] THEN
  ASM_REWRITE_TAC[contained; CONTAINED_MODULO_REFL; LE_REFL] THEN
  REWRITE_TAC[GSYM contained; CONTAINED] THEN X_GEN_TAC `j:num` THEN
  DISCH_TAC THEN EXISTS_TAC `i + j:num` THEN
  CONJ_TAC THENL
   [ASM_ARITH_TAC; REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]]);;

let BYTES64_OUTSIDE_EQ = prove
 (`!(c:(S,int64->byte)component) a W s s'.
        ALL (nonoverlapping (a,8)) W /\
        (!x. ALL (nonoverlapping (x,1)) W
             ==> read (c :> bytes8 x) s' = read (c :> bytes8 x) s)
        ==> read (c :> bytes64 a) s' = read (c :> bytes64 a) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:(S,int64->byte)component`; `a:int64`; `8`;
                 `W:(int64#num)list`; `s:S`; `s':S`] BYTES_OUTSIDE_EQ) THEN
  ASM_REWRITE_TAC[bytes64; READ_COMPONENT_COMPOSE] THEN SIMP_TAC[]);;

let LISTSEG_OUTSIDE = prove
 (`!(c:(S,int64->byte)component) W s s' p q l.
        (!a n. MEM (a,n) l ==> ALL (nonoverlapping (a,16)) W) /\
        (!x. ALL (nonoverlapping (x,1)) W
             ==> read (c :> bytes8 x) s' = read (c :> bytes8 x) s)
        ==> (listseg (read c s') p q l <=> listseg (read c s) p q l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LISTSEG_FRAME_COMPONENT THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BYTES_OUTSIDE_EQ THEN
  EXISTS_TAC `W:(int64#num)list` THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The pointers at the ends of the parts of an appended list.                *)
(* ------------------------------------------------------------------------- *)

let LISTSEG_PTR_APPEND_CONS = prove
 (`!l1 (a:int64) (n:num) l2 q.
        listseg_ptr (APPEND l1 (CONS (a,n) l2)) q (LENGTH l1) = a`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`l1:(int64#num)list`; `CONS (a:int64,n:num) l2`; `q:int64`;
                 `0`] LISTSEG_PTR_APPEND) THEN
  REWRITE_TAC[ADD_CLAUSES; LISTSEG_PTR_CLAUSES]);;

let LISTSEG_PTR_APPEND_LAST = prove
 (`!l1 l2 (q:int64).
        ~(l1 = [])
        ==> listseg_ptr (APPEND l1 l2) q (LENGTH l1 - 1) = FST(LAST l1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(l1:(int64#num)list) - 1 < LENGTH l1` ASSUME_TAC THENL
   [UNDISCH_TAC `~(l1:(int64#num)list = [])` THEN
    REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[listseg_ptr; LENGTH_APPEND; EL_APPEND; LAST_EL;
               ARITH_RULE `i < l ==> i < l + m`]);;

(* ------------------------------------------------------------------------- *)
(* The fields of a node of a segment as memory reads, in the form that the   *)
(* simulation tactics use for loads: the node (a,n) holds the size n and a   *)
(* pointer to the head of the segment after it, which is the end pointer if  *)
(* that segment is empty.                                                    *)
(* ------------------------------------------------------------------------- *)

let LISTSEG_NODE_READS = prove
 (`!(c:(S,int64->byte)component) s p q l1 a n l2.
        listseg (read c s) p q (APPEND l1 (CONS (a,n) l2))
        ==> ~(a = word 0) /\
            read (c :> bytes64 a) s = word n /\
            read (c :> bytes64 (word_add a (word 8))) s = listseg_ptr l2 q 0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[LISTSEG_APPEND_CONS; LISTSEG_CONS; READ_COMPONENT_COMPOSE] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[WORD_VAL]; ASM_MESON_TAC[LISTSEG_HEAD]]);;

(* ------------------------------------------------------------------------- *)
(* Walking a list to the last node that passes a test, as a loop such as     *)
(*                                                                           *)
(*      q = head; do { p = q; q = q->next; } while (q && test(q));           *)
(*                                                                           *)
(* does when the head passes the test. LIST_SPLIT_WALK splits the list at    *)
(* the node x where the loop stops, after the nodes l1, which all pass the   *)
(* test, and before l2, which is empty or starts with a node that fails it.  *)
(* For a segment through APPEND l1 (CONS x l2) the loop runs LENGTH l1 + 1   *)
(* times. In iteration i, p is node i, an element of APPEND l1 [x] by        *)
(* LISTSEG_PTR_PREFIX, so it passes the test by LISTSEG_PTR_PREFIX_ALL. When *)
(* the loop stops, p is x by LISTSEG_PTR_APPEND_CONS and q is the head of l2 *)
(* by LISTSEG_PTR_AFTER. LIST_PAIR_CASES is the case split on a list of      *)
(* pairs that goes with it, and MEM_HD says that the head of a nonempty l2   *)
(* is a node of the list.                                                    *)
(* ------------------------------------------------------------------------- *)

let LIST_SPLIT_WALK = prove
 (`!P (h:A) t.
        P h
        ==> ?l1 x l2. CONS h t = APPEND l1 (CONS x l2) /\
                      ALL P l1 /\ P x /\ (l2 = [] \/ ~P(HD l2))`,
  GEN_TAC THEN ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN LIST_INDUCT_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`[]:A list`; `x:A`; `[]:A list`] THEN
    ASM_REWRITE_TAC[APPEND; ALL];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN ASM_CASES_TAC `(P:A->bool) h` THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `h:A`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `l1:A list` (X_CHOOSE_THEN `y:A`
       (X_CHOOSE_THEN `l2:A list` STRIP_ASSUME_TAC))) THEN
      MAP_EVERY EXISTS_TAC [`CONS (x:A) l1`; `y:A`; `l2:A list`] THEN
      ASM_REWRITE_TAC[APPEND; ALL];
      MAP_EVERY EXISTS_TAC [`[]:A list`; `x:A`; `CONS (h:A) t`] THEN
      ASM_REWRITE_TAC[APPEND; ALL; HD; NOT_CONS_NIL]]]);;

let LIST_PAIR_CASES = prove
 (`!l:(A#B)list. l = [] \/ ?a n t. l = CONS (a,n) t`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[NOT_CONS_NIL; CONS_11; EXISTS_PAIR_THM] THEN
  MESON_TAC[PAIR]);;

let MEM_HD = prove
 (`!l:A list. ~(l = []) ==> MEM (HD l) l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[NOT_CONS_NIL; HD; MEM]);;

let LISTSEG_PTR_PREFIX = prove
 (`!l1 x l2 q i.
        i < LENGTH l1 + 1
        ==> listseg_ptr (APPEND l1 (CONS x l2)) q i =
            FST(EL i (APPEND l1 [x]))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `APPEND l1 (CONS x l2):(int64#num)list =
                APPEND (APPEND l1 [x]) l2` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM APPEND_ASSOC; APPEND]; ALL_TAC] THEN
  SUBGOAL_THEN `i < LENGTH(APPEND l1 [x:int64#num])` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH; ARITH_RULE `SUC 0 = 1`];
    ALL_TAC] THEN
  REWRITE_TAC[listseg_ptr; LENGTH_APPEND] THEN
  ASM_SIMP_TAC[EL_APPEND; ARITH_RULE `i < n ==> i < n + m`] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[LENGTH_APPEND]) THEN
  SIMP_TAC[ARITH_RULE `i < n ==> i < n + m`]);;

let LISTSEG_PTR_PREFIX_ALL = prove
 (`!P l1 x l2 q i.
        ALL (\y. P(FST y)) (APPEND l1 [x]) /\ i < LENGTH l1 + 1
        ==> P(listseg_ptr (APPEND l1 (CONS x l2)) q i)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LISTSEG_PTR_PREFIX] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM ALL_EL]) THEN
  DISCH_THEN(MP_TAC o SPEC `i:num`) THEN
  ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH; ARITH_RULE `SUC 0 = 1`]);;

let LISTSEG_PTR_AFTER = prove
 (`!l1 x l2 q.
        listseg_ptr (APPEND l1 (CONS x l2)) q (LENGTH l1 + 1) =
        listseg_ptr l2 q 0`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `APPEND l1 (CONS x l2):(int64#num)list =
                APPEND (APPEND l1 [x]) l2` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM APPEND_ASSOC; APPEND]; ALL_TAC] THEN
  MP_TAC(ISPECL [`APPEND l1 [x:int64#num]`; `l2:(int64#num)list`; `q:int64`;
                 `0`] LISTSEG_PTR_APPEND) THEN
  REWRITE_TAC[LENGTH_APPEND; LENGTH; ADD_CLAUSES; ARITH_RULE `SUC 0 = 1`]);;
