(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Tactics for the proofs of code that calls malloc and free through the     *)
(* contracts in alloc_contract.ml, and the lemmas that they use.             *)
(*                                                                           *)
(* The calls go through the PLT and GOT, as for the C library functions in   *)
(* mlkem_native_libc.ml, and are simulated in the same way, with one big     *)
(* step for each call. What is new is the frame of the contracts, which      *)
(* contains MAYCHANGE (MAP (\r. memory :> bytes r) regions) for the list of  *)
(* regions owned by the allocator. The list is a variable, so the usual      *)
(* tactics, which expect a list of components, cannot take that frame apart, *)
(* and the frame of the caller, which includes it, is not one they can       *)
(* subsume or compose. The other difference is the state of the allocator,   *)
(* heap_repr h s, which a call needs in its precondition and which depends   *)
(* on the memory at the time of the call: the caller has to show that what   *)
(* it did since the last call kept it.                                       *)
(*                                                                           *)
(* The proof of a caller goes as follows (see alloc_example/copy_sum.ml):    *)
(*                                                                           *)
(*  - The frame of the caller is concrete components followed by             *)
(*    MAYCHANGE [memory :> bytes stack] ,, MAYCHANGE (MAP ... regions),      *)
(*    where the stack region holds the frame of the caller and the stack     *)
(*    window of the allocator below it. ALLOC_PRESERVED_TAC and              *)
(*    ALLOC_EXISTING_PRESERVED_TAC are the versions of ENSURES_PRESERVED_TAC *)
(*    and ENSURES_EXISTING_PRESERVED_TAC for such a frame, and they add      *)
(*    their components in front of it. ALLOC_STACK_TAC splits the facts      *)
(*    about the stack region into facts about its parts.                     *)
(*                                                                           *)
(*  - After ENSURES_INIT_TAC, ALLOC_INIT_TAC records the state of the        *)
(*    allocator as an assumption alloc_snapshot heap_repr h blocks cont s0,  *)
(*    which says that s0 represents h and that each block b in blocks, the   *)
(*    blocks live at the start, has contents cont b. It has no read of the   *)
(*    state in it, so it stays when the simulation moves on.                 *)
(*                                                                           *)
(*  - The simulation goes on as usual, with ALLOC_PLT_TAC for the PLT entry  *)
(*    of a call and ALLOC_CALL_TAC for the call itself. ALLOC_CALL_TAC       *)
(*    shows that the frame since the last snapshot, which only has concrete  *)
(*    components, kept the snapshot, uses the contract with it, and carries  *)
(*    the facts about the state across the call. It then replaces the        *)
(*    snapshot by one for the state after the call, and it restarts the      *)
(*    frame of the goal at that state, which needs the frame of the caller   *)
(*    to absorb those of the code before the call and of the call (see       *)
(*    ALLOC_REBASE_TAC).                                                     *)
(*                                                                           *)
(*  - At the end, ALLOC_FINAL_STATE_TAC proves the frame of the caller and   *)
(*    adds the facts from the snapshot for the final state.                  *)
(*                                                                           *)
(* The memory that a caller may write between calls is that outside the      *)
(* owned regions, and blocks that are live, as long as they are not among    *)
(* the blocks whose contents the snapshot records. Lemmas about the model,   *)
(* such as ALLOCATOR_MODEL_ALLOC, give the facts that this needs about a     *)
(* block returned by malloc.                                                 *)
(* ========================================================================= *)

needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/utils/mlkem_native_image.ml";;

(* ------------------------------------------------------------------------- *)
(* Small lemmas about regions of memory.                                     *)
(* ------------------------------------------------------------------------- *)

let CONTAINED_REFL = prove
 (`!(a:N word) k. contained (a,k) (a,k)`,
  REWRITE_TAC[contained; CONTAINED_MODULO_REFL; LE_REFL]);;

let CONTAINED_TRANS = prove
 (`!(a:N word) m b n c k.
        contained (a,m) (b,n) /\ contained (b,n) (c,k)
        ==> contained (a,m) (c,k)`,
  REWRITE_TAC[contained] THEN MESON_TAC[CONTAINED_MODULO_TRANS]);;

let CONTAINED_BYTE = prove
 (`!(a:N word) k i. i < k ==> contained (word_add a (word i),1) (a,k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONTAINED] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN EXISTS_TAC `i + j:num` THEN
  CONJ_TAC THENL
   [ASM_ARITH_TAC; REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]]);;

let CONTAINED_VAL_SUB = prove
 (`!(a:N word) m b n. val(word_sub a b) + m <= n ==> contained (a,m) (b,n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONTAINED] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  EXISTS_TAC `val(word_sub a b:N word) + i` THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[WORD_ADD; WORD_VAL] THEN CONV_TAC WORD_RULE);;

let CONTAINED_NONOVERLAPPING = prove
 (`!(x:N word#num) y z.
        contained x z /\ nonoverlapping y z ==> nonoverlapping x y`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`a:N word`; `m:num`; `b:N word`; `n:num`; `c:N word`; `k:num`] THEN
  STRIP_TAC THEN MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
  MAP_EVERY EXISTS_TAC [`c:N word`; `k:num`; `b:N word`; `n:num`] THEN
  ASM_REWRITE_TAC[CONTAINED_REFL] THEN
  ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[]);;

let EX_CONTAINED_NONOVERLAPPING = prove
 (`!(x:N word#num) y l.
        EX (contained x) l /\ ALL (nonoverlapping y) l
        ==> nonoverlapping x y`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[EX; ALL] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  ASM_MESON_TAC[CONTAINED_NONOVERLAPPING]);;

let FILTER_ALL = prove
 (`!P (l:A list). ALL P l ==> FILTER P l = l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_SIMP_TAC[ALL; FILTER]);;

(* ------------------------------------------------------------------------- *)
(* The frame of the owned regions. It is reflexive and idempotent, it        *)
(* commutes with any component that is not part of memory and with any range *)
(* of memory, it includes any range contained in one of the regions, and it  *)
(* preserves any component that is not part of memory and any range of       *)
(* memory disjoint from all the regions.                                     *)
(* ------------------------------------------------------------------------- *)

let MAYCHANGE_REGIONS_ID = prove
 (`!regions. (=) subsumed MAYCHANGE (MAP (\r. memory :> bytes r) regions)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MAP; MAYCHANGE; SUBSUMED_REFL] THEN
  MATCH_MP_TAC SUBSUMED_ID_SEQ THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBSUMED_ID_EXTENSIONALLY_VALID_COMPONENT THEN
  SPEC_TAC(`h:int64#num`,`r:int64#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  CONV_TAC EXTENSIONALLY_VALID_COMPONENT_CONV);;

let ASSIGNS_MAYCHANGE_SWAP = prove
 (`!(c:(A,B)component) (l:((A,C)component)list).
        ALL (\d. ASSIGNS c ,, ASSIGNS d = ASSIGNS d ,, ASSIGNS c) l
        ==> ASSIGNS c ,, MAYCHANGE l = MAYCHANGE l ,, ASSIGNS c`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; MAYCHANGE; SEQ_ID] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[SEQ_ASSOC] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM SEQ_ASSOC] THEN ASM_REWRITE_TAC[]);;

let MAYCHANGE_REGIONS_SWAP = prove
 (`(!(c:(armstate,A)component) regions.
        orthogonal_components c memory
        ==> ASSIGNS c ,, MAYCHANGE (MAP (\r. memory :> bytes r) regions) =
            MAYCHANGE (MAP (\r. memory :> bytes r) regions) ,, ASSIGNS c) /\
   (!a k regions.
        ASSIGNS (memory :> bytes(a,k)) ,,
        MAYCHANGE (MAP (\r. memory :> bytes r) regions) =
        MAYCHANGE (MAP (\r. memory :> bytes r) regions) ,,
        ASSIGNS (memory :> bytes(a,k)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ASSIGNS_MAYCHANGE_SWAP THEN
  REWRITE_TAC[ALL_MAP; o_DEF; GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC ASSIGNS_SWAP_ORTHOGONAL_COMPONENTS THEN
    MATCH_MP_TAC ORTHOGONAL_COMPONENTS_SUB_RIGHT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ASSIGNS_SWAP_SUBCOMPONENTS THEN
    REWRITE_TAC[ASSIGNS_SWAP_BYTES] THEN CONV_TAC VALID_COMPONENT_CONV]);;

let MAYCHANGE_REGIONS_IDEMPOT = prove
 (`!regions. MAYCHANGE (MAP (\r. memory :> bytes r) regions) ,,
             MAYCHANGE (MAP (\r. memory :> bytes r) regions) =
             MAYCHANGE (MAP (\r. memory :> bytes r) regions)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MAP; MAYCHANGE; SEQ_ID] THEN
  SPEC_TAC(`h:int64#num`,`r:int64#num`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `k:num`] THEN
  REWRITE_TAC[GSYM SEQ_ASSOC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SEQ_ASSOC] THEN
  REWRITE_TAC[GSYM(CONJUNCT2 MAYCHANGE_REGIONS_SWAP)] THEN
  ASM_REWRITE_TAC[GSYM SEQ_ASSOC] THEN
  REWRITE_TAC[SEQ_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC ASSIGNS_ABSORB_SAME_COMPONENTS THEN
  CONV_TAC WEAKLY_VALID_COMPONENT_CONV);;

let MAYCHANGE_REGIONS_SUBSUMED = prove
 (`!a k regions.
        EX (contained (a,k)) regions
        ==> ASSIGNS (memory :> bytes(a,k)) subsumed
            MAYCHANGE (MAP (\r. memory :> bytes r) regions)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[EX; MAP; MAYCHANGE] THEN
  SPEC_TAC(`h:int64#num`,`r:int64#num`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`b:int64`; `j:num`] THEN STRIP_TAC THENL
   [MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN REWRITE_TAC[MAYCHANGE_REGIONS_ID] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    ASM_REWRITE_TAC[GSYM contained; DIMINDEX_64];
    MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC SUBSUMED_ID_EXTENSIONALLY_VALID_COMPONENT THEN
    CONV_TAC EXTENSIONALLY_VALID_COMPONENT_CONV]);;

let MAYCHANGE_REGIONS_PRESERVES = prove
 (`(!(c:(armstate,A)component) regions s s'.
        orthogonal_components c memory /\
        MAYCHANGE (MAP (\r. memory :> bytes r) regions) s s'
        ==> read c s' = read c s) /\
   (!a k regions s s'.
        ALL (nonoverlapping (a,k)) regions /\
        MAYCHANGE (MAP (\r. memory :> bytes r) regions) s s'
        ==> read (memory :> bytes(a,k)) s' = read (memory :> bytes(a,k)) s) /\
   (!a k (d:(num,A)component) regions s s'.
        ALL (nonoverlapping (a,k)) regions /\
        MAYCHANGE (MAP (\r. memory :> bytes r) regions) s s'
        ==> read (memory :> bytes(a,k) :> d) s' =
            read (memory :> bytes(a,k) :> d) s)`,
  MATCH_MP_TAC(TAUT `p /\ q /\ (q ==> r) ==> p /\ q /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC;
    REPEAT STRIP_TAC;
    DISCH_TAC THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN ASM_MESON_TAC[]] THEN
  MATCH_MP_TAC
   (INST_TYPE [`:num`,`:B`] MAYCHANGE_PRESERVES_ORTHOGONAL_COMPONENT) THEN
  EXISTS_TAC `MAP (\r. memory :> bytes r) (regions:(int64#num)list)` THEN
  ASM_REWRITE_TAC[ALL_MAP; o_DEF] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    match concl th with
      Comb(Comb(Const("ALL",_),_),_) -> true
    | _ -> false))) THEN
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC ORTHOGONAL_COMPONENTS_SUB_RIGHT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ORTHOGONAL_COMPONENTS_COMPOSE_RIGHT THEN
    CONJ_TAC THENL [CONV_TAC VALID_COMPONENT_CONV; ALL_TAC] THEN
    REWRITE_TAC[ORTHOGONAL_COMPONENTS_BYTES; DIMINDEX_64;
                GSYM nonoverlapping] THEN
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Consequences of the axioms of the model: the live blocks are in the owned *)
(* regions and not at 0, a block returned by alloc is new and disjoint from  *)
(* the others, and freeing the result of an alloc, which may be 0, gives the *)
(* live blocks from before the alloc back.                                   *)
(* ------------------------------------------------------------------------- *)

let ALLOCATOR_MODEL_LIVE = prove
 (`!regions align heap_repr live alloc free (h:H) s.
        allocator_model regions align heap_repr live alloc free /\
        heap_repr h s
        ==> ALL (\b. EX (contained b) regions) (live h) /\
            ALL (\(p,n). ~(p = word 0)) (live h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[allocator_model] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o CONJUNCT1) ASSUME_TAC) THEN
  DISCH_THEN(MP_TAC o SPECL [`h:H`; `s:armstate`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN MESON_TAC[]);;

let ALLOCATOR_MODEL_ALLOC = prove
 (`!regions align heap_repr live alloc free (h:H) s n p h'.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ alloc h n = (p,h')
     ==> (p = word 0 ==> live h' = live h) /\
         (~(p = word 0)
          ==> live h' = CONS (p,n) (live h) /\
              EX (contained (p,n)) regions /\
              ALL (nonoverlapping (p,n)) (live h) /\
              ALL (\(q,m). ~(q = p)) (live h))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[allocator_model] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2
       (MP_TAC o SPECL [`h:H`; `s:armstate`; `n:num`; `p:int64`; `h':H`])
       (CONJUNCTS_THEN2
         (MP_TAC o SPECL [`h:H`; `s:armstate`; `n:num`; `h':H`])
         (K ALL_TAC)))))
   STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && is_neg(lhand(concl th))
    then MP_TAC th else NO_TAC)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    match concl th with
      Comb(Comb(Const("ALL",_),_),_) -> true
    | _ -> false)) THEN
  MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN SIMP_TAC[]);;

let ALLOCATOR_MODEL_ALLOC_FREE = prove
 (`!regions align heap_repr live alloc free (h:H) s n p h' s'.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ alloc h n = (p,h') /\ heap_repr h' s'
     ==> (p = word 0 \/ (?m. MEM (p,m) (live h'))) /\
         live (free h' p) = live h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s:armstate`; `n:num`; `p:int64`; `h':H`]
               ALLOCATOR_MODEL_ALLOC) THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s:armstate`] ALLOCATOR_MODEL_LIVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
              REWRITE_RULE[allocator_model]) THEN
  DISCH_THEN(MP_TAC o SPECL [`h':H`; `s':armstate`; `p:int64`]) THEN
  ASM_CASES_TAC `p:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    MATCH_MP_TAC FILTER_ALL THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_imp(concl th) && is_neg(lhand(concl th)))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[MEM] THEN
    ANTS_TAC THENL [MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[FILTER] THEN CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC FILTER_ALL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Snapshots of the allocator. alloc_snapshot heap_repr h blocks cont s says *)
(* that s represents h and that each block b in blocks has contents cont b.  *)
(* It holds after anything that changes no byte of the owned regions         *)
(* outside the live blocks of h, nor any byte of blocks.                     *)
(* ALLOC_SNAPSHOT_ASSIGNS gives the cases used by the tactics: a write to a  *)
(* component that is not memory, and a write to a range of memory that is    *)
(* either disjoint from the regions, or a live block of h disjoint from      *)
(* blocks.                                                                   *)
(* ------------------------------------------------------------------------- *)

let alloc_snapshot = new_definition
 `alloc_snapshot (heap_repr:H->armstate->bool) (h:H)
                 (blocks:(int64#num)list) (cont:int64#num->num) s <=>
    heap_repr h s /\ ALL (\b. read (memory :> bytes b) s = cont b) blocks`;;

let ALLOC_SNAPSHOT_FRAME = prove
 (`!regions align heap_repr live alloc free (h:H) blocks cont s s'.
     allocator_model regions align heap_repr live alloc free /\
     ALL (\b. EX (contained b) regions) blocks /\
     alloc_snapshot heap_repr h blocks cont s /\
     (!x. EX (contained (x,1)) regions /\
          (ALL (nonoverlapping (x,1)) (live h) \/ EX (contained (x,1)) blocks)
          ==> read (memory :> bytes8 x) s' = read (memory :> bytes8 x) s)
     ==> alloc_snapshot heap_repr h blocks cont s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[alloc_snapshot; allocator_model] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC))) THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
    EXISTS_TAC `s:armstate` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `k:num`] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `(a:int64,k:num)` o REWRITE_RULE[GSYM ALL_MEM] o
    check (fun th -> can (term_match []
     `ALL (\b. read (memory :> bytes b) s = cont b) (blocks:(int64#num)list)`)
     (concl th))) THEN
  FIRST_ASSUM(MP_TAC o SPEC `(a:int64,k:num)` o REWRITE_RULE[GSYM ALL_MEM] o
    check (fun th -> can (term_match []
     `ALL (\b. EX (contained b) regions) (blocks:(int64#num)list)`)
     (concl th))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_MEMORY_BYTES_EQ_BYTES8] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  SUBGOAL_THEN `contained (word_add a (word i),1) (a:int64,k)` ASSUME_TAC THENL
   [MATCH_MP_TAC CONTAINED_BYTE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `EX (contained (a:int64,k)) regions` THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EX_IMP) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CONTAINED_TRANS THEN ASM_MESON_TAC[];
    DISJ2_TAC THEN REWRITE_TAC[GSYM EX_MEM] THEN
    EXISTS_TAC `(a:int64,k:num)` THEN ASM_REWRITE_TAC[]]);;

let ORTHOGONAL_MEMORY_BYTES = prove
 (`!(a:int64) m b n (d:(num,A)component).
        nonoverlapping (a,m) (b,n)
        ==> orthogonal_components (memory :> bytes(a,m) :> d)
                                  (memory :> bytes(b,n))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ORTHOGONAL_COMPONENTS_COMPOSE_RIGHT THEN
  CONJ_TAC THENL [CONV_TAC VALID_COMPONENT_CONV; ALL_TAC] THEN
  MATCH_MP_TAC ORTHOGONAL_COMPONENTS_SUB_LEFT THEN
  ASM_REWRITE_TAC[ORTHOGONAL_COMPONENTS_BYTES; DIMINDEX_64;
                  GSYM nonoverlapping]);;

let ALLOC_SNAPSHOT_ASSIGNS = prove
 (`!regions align heap_repr live alloc free (h:H) blocks cont.
     allocator_model regions align heap_repr live alloc free /\
     ALL (\b. EX (contained b) regions) blocks
     ==> (!c:(armstate,A)component.
            orthogonal_components c memory
            ==> !s s'. alloc_snapshot heap_repr h blocks cont s /\
                       ASSIGNS c s s'
                       ==> alloc_snapshot heap_repr h blocks cont s') /\
         (!a k. ALL (nonoverlapping (a,k)) regions \/
                MEM (a,k) (live h) /\ ALL (nonoverlapping (a,k)) blocks
                ==> !s s'. alloc_snapshot heap_repr h blocks cont s /\
                           ASSIGNS (memory :> bytes(a,k)) s s'
                           ==> alloc_snapshot heap_repr h blocks cont s')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[ASSIGNS_THM] THEN
  DISCH_THEN(CHOOSE_THEN (SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC ALLOC_SNAPSHOT_FRAME THEN
  MAP_EVERY EXISTS_TAC
   [`regions:(int64#num)list`; `align:num`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `s:armstate`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:int64` THEN STRIP_TAC THEN
  MATCH_MP_TAC READ_WRITE_ORTHOGONAL_COMPONENTS THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_disj(concl th) then DISJ_CASES_TAC th else NO_TAC)) THEN
  TRY(MATCH_MP_TAC ORTHOGONAL_COMPONENTS_SUB_LEFT THEN
      ONCE_REWRITE_TAC[ORTHOGONAL_COMPONENTS_SYM] THEN
      ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  REWRITE_TAC[bytes8] THEN MATCH_MP_TAC ORTHOGONAL_MEMORY_BYTES THEN
  REPEAT(FIRST_X_ASSUM
   (CONJUNCTS_THEN ASSUME_TAC o check (is_conj o concl))) THEN
  ASM_MESON_TAC[EX_CONTAINED_NONOVERLAPPING; ALL_MEM]);;

(* ------------------------------------------------------------------------- *)
(* The stack of a caller. Its region (word_sub sp (word sk),sk + k), where   *)
(* sp is the stack pointer at the calls, is the frame of k bytes of the      *)
(* caller at sp with the window of sk bytes for the allocator below it. A    *)
(* tail call, made after the caller pops its frame, has its window of sk     *)
(* bytes below sp + k, which is also in the region. ALLOC_STACK_SPLIT gives  *)
(* the facts about the frame and the two windows from those about the whole, *)
(* and that the frame and the first window do not overlap, which follows     *)
(* from any fact that the whole does not overlap some nonempty region.       *)
(* ------------------------------------------------------------------------- *)

let ALLOC_STACK_OFFSET = prove
 (`!(sp:int64) k sk.
        word_sub (word_add sp (word k)) (word(sk + k)) =
        word_sub sp (word sk)`,
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let ALLOC_STACK_CONTAINED = prove
 (`!sp:int64 sk k.
        contained (sp,k) (word_sub sp (word sk),sk + k) /\
        contained (word_sub sp (word sk),sk) (word_sub sp (word sk),sk + k) /\
        contained (word_sub (word_add sp (word k)) (word sk),sk)
                  (word_sub sp (word sk),sk + k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONTAINED] THEN REPEAT CONJ_TAC THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THENL
   [EXISTS_TAC `sk + i:num`; EXISTS_TAC `i:num`; EXISTS_TAC `k + i:num`] THEN
  (CONJ_TAC THENL
    [ASM_ARITH_TAC; REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE]));;

let ALLOC_STACK_DISJOINT = prove
 (`!sp:int64 sk k.
        sk + k <= 2 EXP 64
        ==> nonoverlapping (sp,k) (word_sub sp (word sk),sk)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  REWRITE_TAC[WORD_RULE
   `word_add sp (word i):int64 = word_add (word_sub sp (word sk)) (word j) <=>
    word(sk + i):int64 = word j`] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(sk + i) MOD 2 EXP 64 = sk + i /\ j MOD 2 EXP 64 = j`
   (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let ALLOC_STACK_SPLIT = prove
 (`(!sp:int64 sk k r.
        nonoverlapping (word_sub sp (word sk),sk + k) r
        ==> nonoverlapping (sp,k) r /\
            nonoverlapping (word_sub sp (word sk),sk) r /\
            nonoverlapping (word_sub (word_add sp (word k)) (word sk),sk) r) /\
   (!sp:int64 sk k l.
        ALL (nonoverlapping (word_sub sp (word sk),sk + k)) l
        ==> ALL (nonoverlapping (sp,k)) l /\
            ALL (nonoverlapping (word_sub sp (word sk),sk)) l /\
            ALL (nonoverlapping (word_sub (word_add sp (word k)) (word sk),sk))
                l) /\
   (!sp:int64 sk k a n.
        nonoverlapping (word_sub sp (word sk),sk + k) (a,n) /\ ~(n = 0)
        ==> nonoverlapping (sp,k) (word_sub sp (word sk),sk))`,
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ r ==> p /\ q /\ r`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(word_sub sp (word sk):int64,sk + k)` THEN
    REWRITE_TAC[ALLOC_STACK_CONTAINED] THEN
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN ASM_MESON_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ALLOC_STACK_DISJOINT THEN
    ASM_CASES_TAC `sk + k = 0` THEN ASM_REWRITE_TAC[LE_0] THEN
    MP_TAC(ISPECL [`2 EXP 64`; `val(word_sub sp (word sk):int64)`;
                   `sk + k:num`; `val(a:int64)`; `n:num`]
                  NONOVERLAPPING_IMP_SMALL_2) THEN
    ASM_REWRITE_TAC[GSYM DIMINDEX_64; GSYM nonoverlapping] THEN
    REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC]);;

(*** For each assumption about the region of the stack, add the facts about
 *** its parts, and that the frame and the first window do not overlap.
 ***)

let ALLOC_STACK_TAC =
  let split1,split2,split3 = match CONJUNCTS ALLOC_STACK_SPLIT with
      [a;b;c] -> a,b,c | _ -> failwith "ALLOC_STACK_TAC" in
  let is_stack tm =
    can (term_match [] `(word_sub sp (word sk):int64,sk + k)`) tm in
  W(fun (asl,w) ->
    let ths = map snd asl in
    let ones = mapfilter (fun th ->
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),a),_) when is_stack a ->
          MATCH_MP split1 th
      | _ -> fail()) ths
    and alls = mapfilter (fun th ->
      match concl th with
        Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),a)),_)
          when is_stack a -> MATCH_MP split2 th
      | _ -> fail()) ths
    and disj = mapfilter (fun th ->
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),a),Comb(Comb(Const(",",_),_),n))
          when is_stack a && is_numeral n && dest_numeral n <>/ num 0 ->
          MATCH_MP split3 (CONJ th (EQF_ELIM(NUM_EQ_CONV(mk_eq(n,`0`)))))
      | _ -> fail()) ths in
    MAP_EVERY STRIP_ASSUME_TAC (ones @ alls) THEN
    (if disj = [] then ALL_TAC else ASSUME_TAC (hd disj)));;

(*** Show ALL (nonoverlapping (a,k)) regions from the facts of that form for
 *** other ranges among the assumptions, by NONOVERLAPPING_TAC for an
 *** arbitrary member of the list.
 ***)

let ALL_NONOVERLAPPING_TAC =
  W(fun (asl,w) ->
    let l = rand w in
    let facts = filter (fun th ->
      match concl th with
        Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),l') ->
          l' = l
      | _ -> false) (map snd asl) in
    let rb = genvar `:int64` and rlen = genvar `:num` in
    let mem = mk_comb(mk_comb(`MEM:int64#num->(int64#num)list->bool`,
                              mk_pair(rb,rlen)),l) in
    REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [rb; rlen] THEN DISCH_TAC THEN
    MAP_EVERY (fun th ->
      ASSUME_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]
        (MP (SPEC (mk_pair(rb,rlen)) (REWRITE_RULE[GSYM ALL_MEM] th))
            (ASSUME mem)))) facts THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN NONOVERLAPPING_TAC);;

(*** For a block b with EX (contained b) regions among the assumptions, add
 *** that b does not overlap anything that does not overlap the regions.
 ***)

let ALLOC_BLOCK_NONOVERLAPPING_TAC tm =
  fun (asl,w as gl) ->
    let eth = snd(find (fun (_,th) -> aconv (concl th) tm) asl) in
    let regions = rand tm in
    let newths = mapfilter (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),l)
          when l = regions ->
          REWRITE_RULE[NONOVERLAPPING_CLAUSES]
            (MATCH_MP EX_CONTAINED_NONOVERLAPPING (CONJ eth th))
      | _ -> fail()) asl in
    MAP_EVERY ASSUME_TAC newths gl;;

(* ------------------------------------------------------------------------- *)
(* Components that a frame preserves, and the preserved registers of a       *)
(* caller. ENSURES_MAYCHANGE_PRESERVED_FRONT and its version for an existing *)
(* value are ENSURES_MAYCHANGE_PRESERVED and                                 *)
(* ENSURES_MAYCHANGE_EXISTING_PRESERVED with the component in front of the   *)
(* frame, which keeps the owned regions at its end.                          *)
(* ------------------------------------------------------------------------- *)

let SEQ_PRESERVES = prove
 (`!(c:(A,B)component) R1 R2.
        (!s s'. R1 s s' ==> read c s' = read c s) /\
        (!s s'. R2 s s' ==> read c s' = read c s)
        ==> !s s'. (R1 ,, R2) s s' ==> read c s' = read c s`,
  REWRITE_TAC[seq] THEN MESON_TAC[]);;

let MAYCHANGE_REGIONS_PRESERVES_ORTHOGONAL = prove
 (`!(c:(armstate,A)component) regions.
        orthogonal_components c memory
        ==> !s s'. MAYCHANGE (MAP (\r. memory :> bytes r) regions) s s'
                   ==> read c s' = read c s`,
  MESON_TAC[MAYCHANGE_REGIONS_PRESERVES]);;

let EXTENSIONALLY_VALID_WRITE_SAME = prove
 (`!(c:(A,B)component) y s.
        extensionally_valid_component c /\ read c (write c y s) = read c s
        ==> write c y s = s`,
  REWRITE_TAC[EXTENSIONALLY_VALID_COMPONENT] THEN REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `write (c:(A,B)component) (read c s) (write c y s)` THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [SYM th]) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

let ASSIGNS_SEQ_PRESERVED = prove
 (`!(c:(A,B)component) R s0 s2.
        extensionally_valid_component c /\
        (!s s'. R s s' ==> read c s' = read c s) /\
        (ASSIGNS c ,, R) s0 s2 /\ read c s2 = read c s0
        ==> R s0 s2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[seq; ASSIGNS_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `s1:A` (CONJUNCTS_THEN2
      (X_CHOOSE_TAC `y:B`) ASSUME_TAC)) ASSUME_TAC))) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `s1:A`)) THEN
  SUBGOAL_THEN `write (c:(A,B)component) y s0 = s0`
   (fun th -> SUBST_ALL_TAC th THEN ASM_REWRITE_TAC[]) THEN
  MATCH_MP_TAC EXTENSIONALLY_VALID_WRITE_SAME THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`write (c:(A,B)component) y s0`; `s2:A`] o
    check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]);;

let ENSURES_MAYCHANGE_PRESERVED_FRONT = prove
 (`!(c:(A,B)component) t P Q R.
        extensionally_valid_component c /\
        (!s s'. R s s' ==> read c s' = read c s) /\
        (!d. ensures t (\s. P s /\ read c s = d)
                       (\s. Q s /\ read c s = d)
                       (MAYCHANGE [c] ,, R))
        ==> ensures t P Q R`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN
  STRIP_TAC THEN X_GEN_TAC `s0:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`read (c:(A,B)component) s0`; `s0:A`]) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
  X_GEN_TAC `s2:A` THEN REWRITE_TAC[MAYCHANGE_SING] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ASSIGNS_SEQ_PRESERVED THEN
  EXISTS_TAC `c:(A,B)component` THEN ASM_REWRITE_TAC[]);;

let ENSURES_MAYCHANGE_EXISTING_PRESERVED_FRONT = prove
 (`!(c:(A,B)component) d t P Q R.
        extensionally_valid_component c /\
        (!s s'. R s s' ==> read c s' = read c s) /\
        (!s. P s ==> read c s = d) /\
        ensures t P (\s. Q s /\ read c s = d) (MAYCHANGE [c] ,, R)
        ==> ensures t P Q R`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ENSURES_MAYCHANGE_PRESERVED_FRONT THEN
  EXISTS_TAC `c:(A,B)component` THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[TAUT `p /\ q <=> ~(p ==> ~q)`] THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `e:B` THEN
  ASM_CASES_TAC `e:B = d` THEN
  ASM_REWRITE_TAC[NOT_IMP; ENSURES_TRIVIAL; ETA_AX]);;

(*** Prove !s s'. R s s' ==> read c s' = read c s for a frame R made of
 *** concrete components and owned regions, and c not in R.
 ***)

let ALLOC_FRAME_PRESERVES_TAC =
  let leaf_tac =
    (MATCH_MP_TAC MAYCHANGE_REGIONS_PRESERVES_ORTHOGONAL THEN
     CONV_TAC ORTHOGONAL_COMPONENTS_CONV) ORELSE
    (REWRITE_TAC[MAYCHANGE; SEQ_ID] THEN
     REWRITE_TAC[GSYM SEQ_ASSOC] THEN
     PURE_REWRITE_TAC[ASSIGNS_SEQ] THEN
     CONV_TAC (TOP_DEPTH_CONV BETA_CONV) THEN
     REWRITE_TAC[ASSIGNS_THM] THEN
     REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
     DISCH_THEN(SUBST1_TAC o SYM) THEN
     CONV_TAC(LAND_CONV(DEPTH_CONV
       COMPONENT_READ_OVER_WRITE_ORTHOGONAL_CONV)) THEN
     REFL_TAC) in
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT(MATCH_MP_TAC SEQ_PRESERVES THEN CONJ_TAC) THEN
  leaf_tac;;

let ALLOC_PRESERVED_TAC pname ctm =
  MATCH_MP_TAC(ISPEC ctm ENSURES_MAYCHANGE_PRESERVED_FRONT) THEN
  CONJ_TAC THENL [CONV_TAC EXTENSIONALLY_VALID_COMPONENT_CONV; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  CONJ_TAC THENL [ALLOC_FRAME_PRESERVES_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM CONJ_ASSOC] THEN
  W(fun (asl,w) -> X_GEN_TAC(mk_var(pname,type_of(fst(dest_forall w)))));;

let ALLOC_EXISTING_PRESERVED_TAC ctm =
  W(fun (asl,w) ->
        MATCH_MP_TAC(ISPEC ctm ENSURES_MAYCHANGE_EXISTING_PRESERVED_FRONT) THEN
        EXISTS_TAC(rand(find (fun e -> is_eq e && free_in ctm (lhand e))
                             (conjuncts(body(lhand(rator w))))))) THEN
  CONJ_TAC THENL [CONV_TAC EXTENSIONALLY_VALID_COMPONENT_CONV; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  CONJ_TAC THENL [ALLOC_FRAME_PRESERVES_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    REWRITE_TAC[GSYM CONJ_ASSOC]];;

(* ------------------------------------------------------------------------- *)
(* The frame of a caller absorbs itself. A frame R ,, M, where M is a frame  *)
(* of ranges of memory and the components of R are not part of memory,       *)
(* satisfies (R ,, M) ,, (R ,, M) = R ,, M when R and M do. For the frame of *)
(* a caller, M is MAYCHANGE [memory :> bytes stack] followed by the owned    *)
(* regions, which is MAYCHANGE (MAP (\r. memory :> bytes r) (CONS stack      *)
(* regions)). ALLOC_FRAME_IDEMPOT_RULE proves this for a frame, and keeps    *)
(* the results.                                                              *)
(* ------------------------------------------------------------------------- *)

let SEQ_SWAP_LEFT = prove
 (`!(A:S->S->bool) R M.
        A ,, M = M ,, A /\ R ,, M = M ,, R ==> (A ,, R) ,, M = M ,, (A ,, R)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SEQ_ASSOC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[SEQ_ASSOC] THEN ASM_REWRITE_TAC[]);;

let SEQ_IDEMPOT_SPLIT = prove
 (`!(R:S->S->bool) M.
        R ,, R = R /\ M ,, M = M /\ M ,, R = R ,, M
        ==> (R ,, M) ,, (R ,, M) = R ,, M`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `R ,, ((M:S->S->bool) ,, R) ,, M` THEN CONJ_TAC THENL
   [REWRITE_TAC[SEQ_ASSOC]; ASM_REWRITE_TAC[]] THEN
  TRANS_TAC EQ_TRANS `(R ,, R) ,, ((M:S->S->bool) ,, M)` THEN CONJ_TAC THENL
   [REWRITE_TAC[SEQ_ASSOC]; ASM_REWRITE_TAC[]]);;

let seq_armstate =
  `(,,):(armstate->armstate->bool)->(armstate->armstate->bool)->
        armstate->armstate->bool`;;

(*** |- R ,, M = M ,, R for R a chain of concrete components that are not
 *** part of memory and M = MAYCHANGE (MAP (\r. memory :> bytes r) rl).
 ***)

let REGIONS_SWAP_RULE =
  let swap_th = CONJUNCT1 MAYCHANGE_REGIONS_SWAP
  and seq_id =
    let m = `MAYCHANGE (MAP (\r. memory :> bytes r) rl)` in
    CONJ (ISPEC m (CONJUNCT1 SEQ_ID)) (ISPEC m (CONJUNCT2 SEQ_ID)) in
  let rec rule r m =
    match r with
      Comb(Comb(Const(",,",_),a),b) ->
        MATCH_MP SEQ_SWAP_LEFT (CONJ (rule a m) (rule b m))
    | Comb(Const("ASSIGNS",_),c) ->
        let rl = rand(rand m) in
        let th = ISPECL [c; rl] swap_th in
        MP th (ORTHOGONAL_COMPONENTS_CONV (lhand(concl th)))
    | Comb(Const("MAYCHANGE",_),_) ->
        let eth = REWRITE_CONV[MAYCHANGE; SEQ_ID] r in
        let th = rule (rhs(concl eth)) m in
        let op = rator(rator(lhs(concl th))) in
        let l1 = AP_THM (AP_TERM op eth) m
        and l2 = AP_TERM (mk_comb(op,m)) eth in
        TRANS (TRANS l1 th) (SYM l2)
    | Const("=",_) ->
        let th = INST [rand(rand m),`rl:(int64#num)list`] seq_id in
        TRANS (CONJUNCT1 th) (SYM(CONJUNCT2 th))
    | _ -> failwith "REGIONS_SWAP_RULE" in
  rule;;

(*** |- F = R ,, MAYCHANGE (MAP (\r. memory :> bytes r) rl) for a frame F
 *** that is a right-nested chain whose leaves up to the first one about
 *** memory make up R, followed by MAYCHANGE [memory :> bytes b] (if any)
 *** and the owned regions.
 ***)

let ALLOC_FRAME_SPLIT_CONV =
  let mem_tm = `memory:(armstate,int64->byte)component` in
  let rec leaves tm =
    match tm with
      Comb(Comb(Const(",,",_),a),b) -> a::leaves b
    | _ -> [tm] in
  let mk_seq a b = mk_binop seq_armstate a b in
  let rec rebuild l =
    match l with
      [a] -> a
    | a::t -> mk_seq a (rebuild t)
    | [] -> failwith "ALLOC_FRAME_SPLIT_CONV" in
  fun tm ->
    let rec split acc l =
      match l with
        h::t -> if free_in mem_tm h then rev acc,l else split (h::acc) t
      | [] -> failwith "ALLOC_FRAME_SPLIT_CONV: no memory in the frame" in
    let pre,suf = split [] (leaves tm) in
    if pre = [] then failwith "ALLOC_FRAME_SPLIT_CONV: no registers" else
    let r = rebuild pre and s = rebuild suf in
    let m = match suf with
        [d] -> d
      | [Comb(Const("MAYCHANGE",_),l1);
         Comb(Const("MAYCHANGE",_),Comb(Comb(Const("MAP",_),f),rl))] ->
          let b = rand(rand(hd(dest_list l1))) in
          mk_comb(`MAYCHANGE:((armstate,num)component)list->
                             armstate->armstate->bool`,
                  mk_icomb(mk_icomb(`MAP:(int64#num->(armstate,num)component)->
                                        (int64#num)list->
                                        ((armstate,num)component)list`,f),
                           mk_cons b rl))
      | _ -> failwith "ALLOC_FRAME_SPLIT_CONV: unexpected memory part" in
    let th_m =
      if m = s then REFL s else
      TRANS (REWRITE_CONV[MAP; MAYCHANGE; SEQ_ID] s)
            (SYM(REWRITE_CONV[MAP; MAYCHANGE; SEQ_ID] m)) in
    let th_split = SYM(REWRITE_CONV[GSYM SEQ_ASSOC] (mk_seq r s)) in
    if lhs(concl th_split) <> tm
    then failwith "ALLOC_FRAME_SPLIT_CONV: frame not right-nested" else
    TRANS th_split (AP_TERM (rator(mk_seq r s)) th_m);;

let alloc_frame_idempot_cache = ref ([]:(term*thm)list);;

let ALLOC_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = ALLOC_FRAME_SPLIT_CONV tm in
  let r,m = dest_binop seq_armstate (rhs(concl sth)) in
  let uth = REWRITE_CONV[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] r in
  let r' = rhs(concl uth) in
  let rr' =
    prove(mk_eq(mk_binop seq_armstate r' r',r'),MAYCHANGE_IDEMPOT_TAC) in
  let rr = SUBS[SYM uth] rr' in
  let mm = ISPEC (rand(rand m)) MAYCHANGE_REGIONS_IDEMPOT in
  let sw = SYM(SUBS[SYM uth] (REGIONS_SWAP_RULE r' m)) in
  let th = SUBS[SYM sth]
    (MATCH_MP SEQ_IDEMPOT_SPLIT (CONJ rr (CONJ mm sw))) in
  alloc_frame_idempot_cache := (tm,th)::(!alloc_frame_idempot_cache); th;;

(* ------------------------------------------------------------------------- *)
(* A frame that is subsumed by the frame of a caller. ALLOC_SUBSUMED_TAC     *)
(* proves C subsumed F, given |- F ,, F = F, as SUBSUMED_MAYCHANGE_TAC does, *)
(* but it also takes the owned regions as a component, includes the ranges   *)
(* of memory contained in one of them, and shows that a range is contained   *)
(* in the stack region with ALLOC_CONTAINED_TAC.                             *)
(* ------------------------------------------------------------------------- *)

(*** contained (a,m) (b,n) for a at a constant or variable offset from b,
 *** or from sp when b is word_sub sp (word sk), using that
 *** val(word_sub a b) + m <= n.
 ***)

let ALLOC_CONTAINED_TAC =
  let plus = `(+):num->num->num` in
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("contained",_),Comb(Comb(Const(",",_),a),m)),
           Comb(Comb(Const(",",_),b),n)) ->
        let t =
          if a = b then `0` else
          match a with
            Comb(Comb(Const("word_add",_),b'),Comb(Const("word",_),j))
              when b' = b -> j
          | _ ->
            let sp,wsk = (match b with
                Comb(Comb(Const("word_sub",_),sp),wsk) -> sp,wsk
              | _ -> failwith "ALLOC_CONTAINED_TAC") in
            let sk = rand wsk in
            match a with
              _ when a = sp -> sk
            | Comb(Comb(Const("word_add",_),sp'),Comb(Const("word",_),j))
                when sp' = sp -> mk_binop plus sk j
            | Comb(Comb(Const("word_sub",_),
                        Comb(Comb(Const("word_add",_),sp'),
                             Comb(Const("word",_),j))),wsk')
                when sp' = sp && wsk' = wsk -> j
            | _ -> failwith "ALLOC_CONTAINED_TAC" in
        let nty = hd(snd(dest_type(type_of a))) in
        let eth = prove(mk_eq(list_mk_icomb "word_sub" [a;b],
                              mk_comb(mk_const("word",[nty,`:N`]),t)),
                        REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE) in
        MATCH_MP_TAC CONTAINED_VAL_SUB THEN REWRITE_TAC[eth] THEN
        MP_TAC(REWRITE_RULE[LE_REFL]
          (ISPECL [t; t] (INST_TYPE [nty,`:N`] VAL_WORD_LE))) THEN
        (ARITH_TAC ORELSE
         (REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
            let c = concl th in
            (is_binary "<" c || is_binary "<=" c) &&
            type_of(lhand c) = `:num`))) THEN
          ARITH_TAC))
    | _ -> failwith "ALLOC_CONTAINED_TAC");;

let ALLOC_FRAME_CANON_CONV =
  REWRITE_CONV[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THENC
  MAYCHANGE_CANON_CONV;;

let ALLOC_SUBSUMED_ID_TAC =
  REPEAT(MATCH_MP_TAC SUBSUMED_ID_SEQ THEN CONJ_TAC) THEN
  (MATCH_ACCEPT_TAC MAYCHANGE_REGIONS_ID ORELSE
   MATCH_ACCEPT_TAC(ISPEC `(=):armstate->armstate->bool` SUBSUMED_REFL) ORELSE
   (MATCH_MP_TAC SUBSUMED_ID_EXTENSIONALLY_VALID_COMPONENT THEN
    CONV_TAC EXTENSIONALLY_VALID_COMPONENT_CONV));;

let ALLOC_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN ALLOC_CONTAINED_TAC in
  let base_tac =
    MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
    (MATCH_MP_TAC MAYCHANGE_REGIONS_SUBSUMED THEN
     ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
    (SUBSUMED_ASSIGNS_TAC THEN NO_TAC) ORELSE
    (mem_tac THEN NO_TAC) in
  let rec tac g =
   ((MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN CONJ_TAC THENL
      [tac; ALLOC_SUBSUMED_ID_TAC]) ORELSE
    (MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN CONJ_TAC THENL
      [ALLOC_SUBSUMED_ID_TAC; tac]) ORELSE
    base_tac) g in
  tac;;

let ALLOC_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> ALLOC_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

(*** Prove R s s' from an assumption R' s s' with R' subsumed by R, where
 *** idem_th is |- R ,, R = R. is_frame_between s s' th says whether th is
 *** such an assumption.
 ***)

let MONOTONE_FRAME = prove
 (`!(R:A->A->bool) R' s s'. R s s' /\ R subsumed R' ==> R' s s'`,
  REWRITE_TAC[subsumed] THEN MESON_TAC[]);;

let is_frame_between s s' th =
  maychange_term(concl th) &&
  (match concl th with
     Comb(Comb(_,a),b) -> a = s && b = s'
   | _ -> false);;

let ALLOC_MONOTONE_MAYCHANGE_TAC idem_th =
  W(fun (asl,w) ->
     let s = rand(rator w) and s' = rand w in
     let tr = snd(find (is_frame_between s s' o snd) asl) in
     MATCH_MP_TAC MONOTONE_FRAME THEN EXISTS_TAC (rator(rator(concl tr))) THEN
     CONJ_TAC THENL [ACCEPT_TAC tr; ALLOC_SUBSUMED_TAC idem_th]);;

(* ------------------------------------------------------------------------- *)
(* Keeping the snapshot. With alloc_snapshot hr h blocks cont sb and the     *)
(* frame T sb s since sb among the assumptions, ALLOC_SNAPSHOT_UPDATE_TAC s  *)
(* adds alloc_snapshot hr h blocks cont s and its two parts, showing that T  *)
(* keeps the snapshot component by component, with FRAME_INVARIANT_SEQ and   *)
(* ALLOC_SNAPSHOT_ASSIGNS.                                                   *)
(* ------------------------------------------------------------------------- *)

let FRAME_INVARIANT_SEQ = prove
 (`!(P:A->bool) R1 R2.
        (!s s'. P s /\ R1 s s' ==> P s') /\
        (!s s'. P s /\ R2 s s' ==> P s')
        ==> !s s'. P s /\ (R1 ,, R2) s s' ==> P s'`,
  REWRITE_TAC[seq] THEN MESON_TAC[]);;

let FRAME_INVARIANT_ID = prove
 (`!(P:A->bool) s s'. P s /\ s = s' ==> P s'`,
  MESON_TAC[]);;

let FRAME_INVARIANT_SUBSUMED = prove
 (`!(P:A->bool) R R'.
        R subsumed R' /\ (!s s'. P s /\ R' s s' ==> P s')
        ==> !s s'. P s /\ R s s' ==> P s'`,
  REWRITE_TAC[subsumed] THEN MESON_TAC[]);;

(*** The range (a,k) of memory :> bytesN a, memory :> bytes(a,k) or
 *** memory :> bytes(a,k) :> d.
 ***)

let memory_range_of c =
  let sizes = ["bytes8",1; "bytes16",2; "bytes32",4; "bytes64",8;
               "bytes128",16; "bytes256",32; "bytes512",64] in
  match c with
    Comb(Comb(Const(":>",_),Const("memory",_)),d) ->
      (match d with
         Comb(Const("bytes",_),r) -> r
       | Comb(Comb(Const(":>",_),Comb(Const("bytes",_),r)),_) -> r
       | Comb(Const(f,_),a) when can (assoc f) sizes ->
           mk_pair(a,mk_small_numeral(assoc f sizes))
       | _ -> failwith "memory_range_of")
  | _ -> failwith "memory_range_of";;

let is_alloc_snapshot tm =
  match tm with
    Comb(Comb(Comb(Comb(Comb(Const("alloc_snapshot",_),_),_),_),_),_) -> true
  | _ -> false;;

let is_allocator_model hr tm =
  match strip_comb tm with
    Const("allocator_model",_),[_;_;hr';_;_;_] -> hr' = hr
  | _ -> false;;

(*** Prove !s s'. alloc_snapshot hr h blocks cont s /\ R s s'
 ***              ==> alloc_snapshot hr h blocks cont s'
 *** for a concrete frame R, with allocator_model ... and
 *** ALL (\b. EX (contained b) regions) blocks among the assumptions.
 ***)

let ALLOC_SNAPSHOT_FRAME_TAC =
  let pat = `alloc_snapshot (heap_repr:H->armstate->bool) h blocks cont
                            (s:armstate)`
  and th0 = SPEC_ALL ALLOC_SNAPSHOT_ASSIGNS
  and bytes_comp rg =
    mk_binop `(:>):(armstate,int64->byte)component->
                   ((int64->byte),num)component->(armstate,num)component`
             `memory:(armstate,int64->byte)component`
             (mk_comb(`bytes:int64#num->((int64->byte),num)component`,rg)) in
  W(fun (asl,w) ->
    let s,bod = dest_forall w in
    let s',bod' = dest_forall bod in
    let snap = lhand(lhand bod') in
    let th1 = INSTANTIATE (term_match [] pat snap) th0 in
    let hr = rand(rator(rator(rator(rator snap)))) in
    let model_th = snd(find (is_allocator_model hr o concl o snd) asl) in
    let regions = rand(rator(rator(rator(rator(rator(concl model_th)))))) in
    let ant2 = vsubst [regions,`regions:(int64#num)list`]
                      (rand(lhand(concl th1))) in
    let blocks_th = snd(find (fun (_,th) -> aconv (concl th) ant2) asl) in
    let sth = MATCH_MP th1 (CONJ model_th blocks_th) in
    let orth_th = CONJUNCT1 sth and mem_th = CONJUNCT2 sth in
    let mem_side_tac =
      (DISJ2_TAC THEN ASM_REWRITE_TAC[MEM] THEN NO_TAC) ORELSE
      (DISJ1_TAC THEN ALL_NONOVERLAPPING_TAC) in
    let leaf_tac (asl,w as g) =
      match rator(rator(rand(lhand(snd(strip_forall w))))) with
        Const("=",_) -> MATCH_ACCEPT_TAC FRAME_INVARIANT_ID g
      | Comb(Const("ASSIGNS",_),c) ->
          (match (try Some(memory_range_of c) with Failure _ -> None) with
             Some rg ->
               (if c = bytes_comp rg
                then MATCH_MP_TAC mem_th THEN mem_side_tac
                else MATCH_MP_TAC FRAME_INVARIANT_SUBSUMED THEN
                     EXISTS_TAC
                      (mk_icomb(`ASSIGNS:(armstate,num)component->
                                         armstate->armstate->bool`,
                                bytes_comp rg)) THEN
                     REWRITE_TAC[ETA_AX] THEN
                     CONJ_TAC THENL
                      [SUBSUMED_ASSIGNS_TAC;
                       MATCH_MP_TAC mem_th THEN mem_side_tac]) g
           | None ->
             (MATCH_MP_TAC orth_th THEN
              CONV_TAC ORTHOGONAL_COMPONENTS_CONV) g)
      | _ -> failwith "ALLOC_SNAPSHOT_FRAME_TAC: unexpected frame" in
    let rec tac g =
      ((MATCH_MP_TAC FRAME_INVARIANT_SEQ THEN CONJ_TAC THEN tac) ORELSE
       leaf_tac) g in
    CONV_TAC(funpow 2 BINDER_CONV (LAND_CONV(RAND_CONV
      (RATOR_CONV(RATOR_CONV ALLOC_FRAME_CANON_CONV))))) THEN
    tac);;

let ALLOC_SNAPSHOT_UPDATE_TAC sv =
  fun (asl,w as gl) ->
    let snap_th = snd(find (is_alloc_snapshot o concl o snd) asl) in
    let sb = rand(concl snap_th) in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let p = rator(concl snap_th) and r = rator(rator(concl tr_th)) in
    let s = mk_var("s",`:armstate`) and s' = mk_var("s'",`:armstate`) in
    let fgoal = list_mk_forall([s;s'],
       mk_imp(mk_conj(mk_comb(p,s),list_mk_comb(r,[s;s'])),mk_comb(p,s'))) in
    let fth = TAC_PROOF((asl,fgoal),ALLOC_SNAPSHOT_FRAME_TAC) in
    let nth = MP (SPECL [sb; sv] fth) (CONJ snap_th tr_th) in
    (ASSUME_TAC nth THEN
     STRIP_ASSUME_TAC(REWRITE_RULE[alloc_snapshot] nth)) gl;;

(*** After ENSURES_INIT_TAC, record the snapshot of the initial state s from
 *** the assumptions heap_repr h s and ALL (\b. read (memory :> bytes b) s =
 *** cont b) (live h), and that the live blocks are in the owned regions.
 ***)

let ALLOC_INIT_TAC sv =
  fun (asl,w as gl) ->
    let ath = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("ALL",_),
                  Abs(b,Comb(Comb(Const("=",_),
                    Comb(Comb(Const("read",_),_),s)),Comb(_,b')))),_) ->
          s = sv && b' = b
      | _ -> false) asl) in
    let blocks = rand(concl ath) in
    let lv,h = dest_comb blocks in
    let model_th = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Comb(Comb(Comb(Comb(Const("allocator_model",_),_),_),_),
                  lv'),_),_) -> lv' = lv
      | _ -> false) asl) in
    let hr = rand(rator(rator(rator(concl model_th)))) in
    let hth = ASSUME(list_mk_comb(hr,[h;sv])) in
    let lth = MATCH_MP ALLOCATOR_MODEL_LIVE (CONJ model_th hth) in
    let nth = PURE_ONCE_REWRITE_RULE[GSYM alloc_snapshot] (CONJ hth ath) in
    (ASSUME_TAC nth THEN STRIP_ASSUME_TAC lth) gl;;

(*** For an assumption alloc h n = (p,h'), add what the model says about
 *** the result, using allocator_model ..., heap_repr h s and, if there is
 *** one, heap_repr h' s' among the assumptions (see ALLOCATOR_MODEL_ALLOC
 *** and ALLOCATOR_MODEL_ALLOC_FREE).
 ***)

let ALLOC_RESULT_TAC tm =
  fun (asl,w as gl) ->
    let eth = snd(find (fun (_,th) -> aconv (concl th) tm) asl) in
    let l,r = dest_eq tm in
    let alloc_h,_ = dest_comb l in
    let alloc,h = dest_comb alloc_h in
    let _,h' = dest_pair r in
    let model_th = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Comb(Comb(Comb(Comb(Const("allocator_model",_),_),_),_),_),
                  al),_) -> al = alloc
      | _ -> false) asl) in
    let hr = rand(rator(rator(rator(concl model_th)))) in
    let repr_th h0 = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(hr',h1),_) -> hr' = hr && h1 = h0
      | _ -> false) asl) in
    let th1 = MATCH_MP ALLOCATOR_MODEL_ALLOC
                (CONJ model_th (CONJ (repr_th h) eth)) in
    let ths2 =
      try CONJUNCTS(MATCH_MP ALLOCATOR_MODEL_ALLOC_FREE
             (CONJ model_th (CONJ (repr_th h) (CONJ eth (repr_th h')))))
      with Failure _ -> [] in
    MAP_EVERY ASSUME_TAC (CONJUNCTS th1 @ ths2) gl;;

(* ------------------------------------------------------------------------- *)
(* Restarting the frame of the goal. With the frames T sb sv and C sv sv'    *)
(* of the code before a call and of the call, ALLOC_REBASE_TAC changes the   *)
(* goal eventually step (\s. Q s /\ F sb s) sv' to the same with F sv' s,    *)
(* proving F sb sv' from T and C subsumed by F and F ,, F = F.               *)
(* ------------------------------------------------------------------------- *)

let EVENTUALLY_REBASE = prove
 (`!(step:S->S->bool) P R s0 s1.
        R s0 s1 /\ R ,, R = R /\ eventually step (\s. P s /\ R s1 s) s1
        ==> eventually step (\s. P s /\ R s0 s) s1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
  X_GEN_TAC `s:S` THEN REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th ->
    GEN_REWRITE_TAC (RATOR_CONV o RATOR_CONV) [SYM th]) THEN
  REWRITE_TAC[seq] THEN ASM_MESON_TAC[]);;

let SEQ_INTRO = prove
 (`!(R1:A->B->bool) (R2:B->C->bool) s0 s1 s2.
        R1 s0 s1 /\ R2 s1 s2 ==> (R1 ,, R2) s0 s2`,
  REWRITE_TAC[seq] THEN MESON_TAC[]);;

let goal_frame_of w =
  match w with
    Comb(Comb(Comb(Const("eventually",_),step),pred),_) ->
      let sp,bod = dest_abs pred in
      let q,fsb = dest_conj bod in
      step,sp,q,rator(rator fsb),rand(rator fsb)
  | _ -> failwith "goal_frame_of: not an eventually goal";;

let ALLOC_REBASE_TAC sv sv' =
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           ALLOC_SUBSUMED_TAC idem_th) in
    let tc_th = MATCH_MP SUBSUMED_FOR_SEQ
                  (CONJ idem_th (CONJ (sub t) (sub c))) in
    let seq_th = MATCH_MP SEQ_INTRO (CONJ tr_th c_th) in
    let fth = MP (SPECL [sb; sv'] (REWRITE_RULE[subsumed] tc_th)) seq_th in
    let lth = BETA_RULE(ISPECL [step; mk_abs(sp,q); f; sb; sv']
                               EVENTUALLY_REBASE) in
    (MATCH_MP_TAC lth THEN
     CONJ_TAC THENL [ACCEPT_TAC fth; ALL_TAC] THEN
     CONJ_TAC THENL [ACCEPT_TAC idem_th; ALL_TAC] THEN
     REPEAT(FIRST_X_ASSUM(K ALL_TAC o check
       (fun th -> concl th = concl tr_th)))) gl;;

(* ------------------------------------------------------------------------- *)
(* Carrying facts across a call. The frame of the call is concrete           *)
(* components followed by the owned regions. ALLOC_CALL_UPDATE_TAC expands   *)
(* the concrete part into writes leading to an intermediate state, to which  *)
(* the usual state update carries the facts, and ALLOC_REGIONS_UPDATE_TAC    *)
(* then carries those about components that are not memory, or about ranges  *)
(* disjoint from the regions, to the state after the call.                   *)
(* ------------------------------------------------------------------------- *)

let ALLOC_REGIONS_UPDATE_TAC lenths =
  let bytes_defs = [bytes8; bytes16; bytes32; bytes64; bytes128; bytes256;
                    bytes512; bytelist] in
  let lorth,lmem1,lmem2 = match CONJUNCTS MAYCHANGE_REGIONS_PRESERVES with
      [a;b;c] -> a,b,c | _ -> failwith "ALLOC_REGIONS_UPDATE_TAC" in
  fun (asl,w as gl) ->
    let is_d th = match concl th with
        Comb(Comb(Comb(Const("MAYCHANGE",_),
                       Comb(Comb(Const("MAP",_),_),_)),_),_) -> true
      | _ -> false in
    let dth = snd(find (is_d o snd) asl) in
    let regions = rand(rand(rator(rator(concl dth)))) in
    let t = rand(rator(concl dth)) and s' = rand(concl dth) in
    let side_tac =
      EXISTS_TAC regions THEN CONJ_TAC THENL [ALL_TAC; ACCEPT_TAC dth] in
    let read_eq_tac =
      (MATCH_MP_TAC lorth THEN side_tac THEN
       CONV_TAC ORTHOGONAL_COMPONENTS_CONV) ORELSE
      (REWRITE_TAC bytes_defs THEN
       (MATCH_MP_TAC lmem1 ORELSE MATCH_MP_TAC lmem2) THEN side_tac THEN
       ALL_NONOVERLAPPING_TAC) in
    let length_th l =
      try find (fun th -> lhand(concl th) =
                          mk_comb(`LENGTH:byte list->num`,l)) lenths
      with Failure _ -> LENGTH_CONV (mk_comb(`LENGTH:byte list->num`,l)) in
    let transfer th =
      match concl th with
        Comb(Comb(Const("=",_),(Comb(Comb(Const("read",_),c),t') as rd)),v)
          when t' = t ->
          let rd' = mk_comb(rator rd,s') in
          TAC_PROOF((asl,mk_eq(rd',v)),
            TRANS_TAC EQ_TRANS rd THEN CONJ_TAC THENL
             [read_eq_tac; ACCEPT_TAC th])
      | Comb(Comb(Comb(Const("aligned_bytes_loaded",_),t'),a),l) when t' = t ->
          let lth = length_th l in
          let n = rhs(concl lth) in
          let uth = MP (SPECL [t; a]
                     (MP (SPECL [l; n] aligned_bytes_loaded_update) lth)) th in
          let gth = SPEC s' uth in
          MP gth (TAC_PROOF((asl,lhand(concl gth)),read_eq_tac))
      | _ -> failwith "transfer" in
    MAP_EVERY ASSUME_TAC (mapfilter (transfer o snd) asl) gl;;

let ALLOC_CALL_UPDATE_TAC execth sv sv' =
  let tv = mk_var(fst(dest_var sv')^"_call",`:armstate`) in
  let is_d th =
    match concl th with
      Comb(Comb(Comb(Const("MAYCHANGE",_),Comb(Comb(Const("MAP",_),_),_)),a),b)
        -> a = tv && b = sv'
    | _ -> false in
  FIRST_X_ASSUM(MP_TAC o check (is_frame_between sv sv')) THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [MAYCHANGE; SEQ_ID] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [GSYM SEQ_ASSOC] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ASSIGNS_SEQ] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ASSIGNS_THM] THEN
  CONV_TAC(LAND_CONV(TOP_DEPTH_CONV BETA_CONV)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT_GEN_ALPHA_TAC THEN
  W(fun (asl,w) -> ABBREV_TAC(mk_eq(tv,rand(rator(lhand w))))) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && rhs(concl th) = tv)) THEN
  NONSELFMODIFYING_STATE_UPDATE_TAC
    (MATCH_MP aligned_bytes_loaded_update (fst execth)) THEN
  ASSUMPTION_STATE_UPDATE_TAC THEN
  DISCH_THEN(K ALL_TAC) THEN DISCH_TAC THEN
  ALLOC_REGIONS_UPDATE_TAC [fst execth] THEN
  FIRST_X_ASSUM(K ALL_TAC o check is_d);;

(*** Replace the snapshots by alloc_snapshot hr h' blocks cont sv', from the
 *** assumptions hr h' sv' and ALL (\b. read (memory :> bytes b) sv' =
 *** cont b) blocks that the contract gives.
 ***)

let ALLOC_NEW_SNAPSHOT_TAC sv' =
  fun (asl,w as gl) ->
    let snap_th = snd(find (is_alloc_snapshot o concl o snd) asl) in
    let hr,cont = match concl snap_th with
        Comb(Comb(Comb(Comb(Comb(Const("alloc_snapshot",_),hr),_),_),c),_) ->
          hr,c
      | _ -> failwith "ALLOC_NEW_SNAPSHOT_TAC" in
    let hth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(hr',_),s) -> hr' = hr && s = sv' | _ -> false) asl) in
    let ath = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("ALL",_),
                  Abs(b,Comb(Comb(Const("=",_),
                    Comb(Comb(Const("read",_),_),s)),Comb(c,b')))),_) ->
          s = sv' && c = cont && b' = b
      | _ -> false) asl) in
    let nth = PURE_ONCE_REWRITE_RULE[GSYM alloc_snapshot] (CONJ hth ath) in
    (REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
     ASSUME_TAC nth) gl;;

(* ------------------------------------------------------------------------- *)
(* The calls. ALLOC_PLT_TAC execth k does the four steps of the PLT entry    *)
(* after the branch at step k, as LIBC_PLT_TAC does, after which the PC is   *)
(* the address of the function, read from the GOT. Then                      *)
(* ALLOC_CALL_TAC name execth ilist n uses the contract with the given label *)
(* (malloc_contract or free_contract, unfolded) with the arguments ilist,    *)
(* where s is the state before the call, to reach state n after it, and      *)
(* updates the snapshot, the frame of the goal and the facts about the       *)
(* state. ALLOC_FINAL_STATE_TAC sv, at the final state, adds the facts that  *)
(* the snapshot gives about it and leaves the postcondition without the      *)
(* frame.                                                                    *)
(* ------------------------------------------------------------------------- *)

let ALLOC_BIGSTEP = prove
 (`P s /\ (!s':S. Q s' /\ C s s' ==> eventually step R s')
   ==> ensures step P Q C ==> eventually step R s`,
  STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [ensures] THEN
  DISCH_THEN(MP_TAC o SPEC `s:S`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(MESON[]
   `(!s:S. eventually step P s ==> eventually step Q s)
    ==> eventually step P s ==> eventually step Q s`) THEN
  GEN_REWRITE_TAC I [EVENTUALLY_IMP_EVENTUALLY] THEN
  ASM_REWRITE_TAC[]);;

let ALLOC_PLT_TAC execth k =
  ARM_STEPS_TAC execth [k + 1] THEN MLKEM_NATIVE_ADRP_TAC THEN
  ARM_STEPS_TAC execth ((k + 2)--(k + 4));;

let ALLOC_CALL_TAC name execth ilist0 n =
  let sv = mk_var("s"^string_of_int(n-1),`:armstate`)
  and sv' = mk_var("s"^string_of_int n,`:armstate`) in
  let tv = mk_var(fst(dest_var sv')^"_call",`:armstate`) in
  let ilist = map (vsubst[sv,`s:armstate`]) ilist0 in
  let side_tac =
    REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
     ASM_MESON_TAC[] ORELSE
     FAIL_TAC "ALLOC_CALL_TAC: could not prove a condition of the contract") in
  let is_contract th =
    let bod = snd(strip_forall(concl th)) in
    is_imp bod &&
    (match fst(strip_comb(rand bod)) with
       Const("ensures",_) -> true
     | _ -> false) in
  let contract_tac cth =
    W(fun (asl,w) ->
      MP_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]
              (REWRITE_RULE(filter (not o is_contract) (map snd asl) @
                 [C_ARGUMENTS; C_RETURN; SOME_FLAGS; FST; SND;
                  MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS; fst execth])
                (SPECL ilist cth)))) THEN
    W(fun (asl,w) ->
      if is_imp(lhand w) then ANTS_TAC THENL [side_tac; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      FAIL_TAC "ALLOC_CALL_TAC: could not prove the precondition";
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    ALLOC_NEW_SNAPSHOT_TAC sv' THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th)))) in
  ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
  REMOVE_THEN name (fun cth -> contract_tac cth THEN LABEL_TAC name cth);;

let ALLOC_FINAL_STATE_TAC sv =
  ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        ALLOC_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;
