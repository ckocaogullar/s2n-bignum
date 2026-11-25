(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Tools for simulating calls of functions whose contracts have owned        *)
(* regions in their frame, such as the contracts in                          *)
(* utils/alloc_contract.ml, in proofs whose own frame has them too.          *)
(*                                                                           *)
(* The frame of such a contract ends with                                    *)
(*                                                                           *)
(*   MAYCHANGE (MAP (\r. memory :> bytes r) regions)                         *)
(*                                                                           *)
(* where the list of regions is a variable. The existing tactics need frames *)
(* of known components: ARM_BIGSTEP_TAC, and so LIBC_CALL_TAC, stops at this *)
(* one because it cannot be written as writes of components, and             *)
(* SUBSUMED_MAYCHANGE_TAC and MAYCHANGE_IDEMPOT_TAC fail on a frame that     *)
(* contains it. The precondition of such a contract also has an abstract     *)
(* predicate of the state, such as brk_repr b s, which the simulation does   *)
(* not carry from one state to the next, even across writes outside the      *)
(* regions.                                                                  *)
(*                                                                           *)
(* The first part of the file is the algebra of the frame of the regions, R  *)
(* below: it contains the identity, R ,, R = R, R commutes with the          *)
(* assignment of any component that commutes with every byte range of        *)
(* memory, and it preserves the components orthogonal to the regions.        *)
(*                                                                           *)
(* The second part is the call tactic REGIONS_CALL_TAC and the tactics it    *)
(* uses. The proof must have a frame F0 ,, R, with F0 made of known          *)
(* components, which REGIONS_FRAME_NORM_CONV gives. After each call the      *)
(* tactic starts the frame again from the state after the call, so that the  *)
(* MAYCHANGE assumption of the simulation relates that state to the current  *)
(* one with known components only. That is what lets the tactic carry an     *)
(* abstract predicate to the next call, with the frame property of the       *)
(* predicate. newlib_nano/nano_sbrk_aligned.ml is an example.                *)
(*                                                                           *)
(* utils/alloc_call.ml, written separately, has the call tactics for the     *)
(* callers of malloc and free, with its own versions of some of the lemmas   *)
(* of the first part. The names here that would clash with those are         *)
(* REGIONS_ASSIGNS_SWAP, REGIONS_IDEMPOT, REGIONS_PRESERVES and              *)
(* ALL_NONOVERLAPPING_SUB_TAC. Merging the two files is left for later.      *)
(* ========================================================================= *)

needs "arm/proofs/utils/alloc_contract.ml";;

(* ------------------------------------------------------------------------- *)
(* The frame of the owned regions.                                           *)
(* ------------------------------------------------------------------------- *)

(*** The frame of an appended list of components, for example the fixed
 *** regions of an allocator followed by the regions of its sbrk, in two
 *** parts.
 ***)

let MAYCHANGE_APPEND = prove
 (`!(l1:((A,B)component)list) l2.
        MAYCHANGE (APPEND l1 l2) = MAYCHANGE l1 ,, MAYCHANGE l2`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND; MAYCHANGE; SEQ_ID; SEQ_ASSOC]);;

let MAYCHANGE_REGIONS_REFL = prove
 (`!regions. (=) subsumed MAYCHANGE (MAP (\r. memory :> bytes r) regions)`,
  MATCH_MP_TAC list_INDUCT THEN
  REWRITE_TAC[FORALL_PAIR_THM; MAP; MAYCHANGE; SUBSUMED_REFL] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSUMED_ID_SEQ THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBSUMED_ID_EXTENSIONALLY_VALID_COMPONENT THEN
  CONV_TAC EXTENSIONALLY_VALID_COMPONENT_CONV);;

let REGIONS_ASSIGNS_SWAP = prove
 (`!(c:(armstate,A)component) regions.
     (!a n. ASSIGNS (memory :> bytes(a,n)) ,, ASSIGNS c =
            ASSIGNS c ,, ASSIGNS (memory :> bytes(a,n)))
     ==> MAYCHANGE (MAP (\r. memory :> bytes r) regions) ,, ASSIGNS c =
         ASSIGNS c ,, MAYCHANGE (MAP (\r. memory :> bytes r) regions)`,
  GEN_TAC THEN MATCH_MP_TAC list_INDUCT THEN
  REWRITE_TAC[FORALL_PAIR_THM; MAP; MAYCHANGE; SEQ_ID] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `n:num`; `t:(int64#num)list`] THEN
  REPEAT DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SEQ_ASSOC] THEN ASM_REWRITE_TAC[]);;

let REGIONS_IDEMPOT = prove
 (`!regions.
     MAYCHANGE (MAP (\r. memory :> bytes r) regions) ,,
     MAYCHANGE (MAP (\r. memory :> bytes r) regions) =
     MAYCHANGE (MAP (\r. memory :> bytes r) regions)`,
  MATCH_MP_TAC list_INDUCT THEN
  REWRITE_TAC[FORALL_PAIR_THM; MAP; MAYCHANGE; SEQ_ID] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `n:num`; `t:(int64#num)list`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`memory :> bytes(a:int64,n)`; `t:(int64#num)list`]
         REGIONS_ASSIGNS_SWAP) THEN
  ANTS_TAC THENL
   [REPEAT GEN_TAC THEN CONV_TAC(LAND_CONV ASSIGNS_SWAP_CONV) THEN REFL_TAC;
    DISCH_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM SEQ_ASSOC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SEQ_ASSOC] THEN
  FIRST_X_ASSUM(fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV) [th]) THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM SEQ_ASSOC] THEN
  FIRST_X_ASSUM(fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [th]) THEN
  GEN_REWRITE_TAC LAND_CONV [SEQ_ASSOC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC(LAND_CONV ASSIGNS_IDEMPOT_CONV) THEN
  REFL_TAC);;

let REGIONS_PRESERVES = prove
 (`!(c:(armstate,A)component) regions s s'.
        ALL (\r. orthogonal_components c (memory :> bytes r)) regions /\
        MAYCHANGE (MAP (\r. memory :> bytes r) regions) s s'
        ==> read c s' = read c s`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:num`,`:B`]
    MAYCHANGE_PRESERVES_ORTHOGONAL_COMPONENT) THEN
  EXISTS_TAC `MAP (\r. memory :> bytes r) (regions:(int64#num)list)` THEN
  ASM_REWRITE_TAC[ALL_MAP; o_DEF]);;

(*** A frame F0 ,, R with R the frame of the regions is idempotent if F0 is
 *** and commutes with R, and a frame W ,, R is subsumed by it if W is
 *** subsumed by F0.
 ***)

let REGIONS_FRAME_IDEMPOT = prove
 (`!(F0:armstate->armstate->bool) regions.
      F0 ,, F0 = F0 /\
      MAYCHANGE (MAP (\r. memory :> bytes r) regions) ,, F0 =
      F0 ,, MAYCHANGE (MAP (\r. memory :> bytes r) regions)
      ==> (F0 ,, MAYCHANGE (MAP (\r. memory :> bytes r) regions)) ,,
          (F0 ,, MAYCHANGE (MAP (\r. memory :> bytes r) regions)) =
          F0 ,, MAYCHANGE (MAP (\r. memory :> bytes r) regions)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ABBREV_TAC `R = MAYCHANGE (MAP (\r. memory :> bytes r)
                                 (regions:(int64#num)list))` THEN
  SUBGOAL_THEN `(R:armstate->armstate->bool) ,, R = R` MP_TAC THENL
   [EXPAND_TAC "R" THEN REWRITE_TAC[REGIONS_IDEMPOT];
    POP_ASSUM(K ALL_TAC)] THEN
  REPEAT DISCH_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM SEQ_ASSOC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SEQ_ASSOC] THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM SEQ_ASSOC] THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [SEQ_ASSOC] THEN ASM_REWRITE_TAC[]);;

let REGIONS_FRAME_SUBSUMED = prove
 (`!(W:armstate->armstate->bool) F0 regions.
     W subsumed F0
     ==> (W ,, MAYCHANGE (MAP (\r. memory :> bytes r) regions)) subsumed
         (F0 ,, MAYCHANGE (MAP (\r. memory :> bytes r) regions))`,
  MESON_TAC[SUBSUMED_SEQ; SUBSUMED_REFL]);;

let REGIONS_FRAME_FINAL = prove
 (`!(W:armstate->armstate->bool) F0 regions s s'.
     W s s' /\ W subsumed F0
     ==> (F0 ,, MAYCHANGE (MAP (\r. memory :> bytes r) regions)) s s'`,
  REWRITE_TAC[subsumed; seq] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `s':armstate` THEN ASM_SIMP_TAC[] THEN
  MP_TAC(SPEC `regions:(int64#num)list` MAYCHANGE_REGIONS_REFL) THEN
  REWRITE_TAC[subsumed] THEN DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[]);;

(*** A byte in one of the regions is outside a region disjoint from all ***)

let EX_CONTAINED_ALL_NONOVERLAPPING = prove
 (`!regions (x:int64) n y m.
        EX (contained (x,n)) regions /\ ALL (nonoverlapping (y,m)) regions
        ==> nonoverlapping (x,n) (y,m)`,
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[EX; ALL; FORALL_PAIR_THM] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
  MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
  MAP_EVERY EXISTS_TAC [`y:int64`; `m:num`; `p1:int64`; `p2:num`] THEN
  ASM_REWRITE_TAC[contained; CONTAINED_MODULO_REFL; LE_REFL]);;

(*** A frame of known components is subsumed by an idempotent frame that
 *** contains the identity and each component, for example the memory of a
 *** heap that contains each word a store writes.
 ***)

let MAYCHANGE_SUBSUMED_ALL = prove
 (`!(cs:((A,B)component)list) (D:A->A->bool).
        D ,, D = D /\ (=) subsumed D /\ ALL (\c. ASSIGNS c subsumed D) cs
        ==> MAYCHANGE cs subsumed D`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MAYCHANGE; ALL] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(MESON[SUBSUMED_FOR_SEQ]
   `D ,, D = D /\ (A1:A->A->bool) subsumed D /\ A2 subsumed D
    ==> (A1 ,, A2) subsumed D`) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The components that a frame preserves. FRAME_PRESERVES_TAC proves a goal  *)
(* !s s'. C s s' ==> read c s' = read c s, for a frame C made of MAYCHANGE   *)
(* lists, assignments and the frame of the regions, by showing c orthogonal *)
(* to each of their components. For the regions, c must be orthogonal to    *)
(* all memory, or lie in a region (a,n) with ALL (nonoverlapping (a,n))      *)
(* regions an assumption.                                                    *)
(* ------------------------------------------------------------------------- *)

let FRAME_PRESERVES_SEQ = prove
 (`!(c:(S,A)component) R T.
        (!s s'. R s s' ==> read c s' = read c s) /\
        (!s s'. T s s' ==> read c s' = read c s)
        ==> (!s s'. (R ,, T) s s' ==> read c s' = read c s)`,
  REWRITE_TAC[seq] THEN MESON_TAC[]);;

let FRAME_PRESERVES_MAYCHANGE = prove
 (`!(c:(S,A)component) (cs:((S,B)component)list).
        ALL (orthogonal_components c) cs
        ==> (!s s'. MAYCHANGE cs s s' ==> read c s' = read c s)`,
  MESON_TAC[MAYCHANGE_PRESERVES_ORTHOGONAL_COMPONENT]);;

let FRAME_PRESERVES_ASSIGNS = prove
 (`!(c:(S,A)component) (d:(S,B)component).
        orthogonal_components c d
        ==> (!s s'. ASSIGNS d s s' ==> read c s' = read c s)`,
  REWRITE_TAC[ASSIGNS_THM] THEN MESON_TAC[READ_WRITE_ORTHOGONAL_COMPONENTS]);;

let FRAME_PRESERVES_REGIONS = prove
 (`!(c:(armstate,A)component) regions.
        ALL (\r. orthogonal_components c (memory :> bytes r)) regions
        ==> (!s s'. MAYCHANGE (MAP (\r. memory :> bytes r) regions) s s'
                    ==> read c s' = read c s)`,
  MESON_TAC[REGIONS_PRESERVES]);;

let FRAME_PRESERVES_EQ = prove
 (`!(c:(S,A)component). !s s'. (=) s s' ==> read c s' = read c s`,
  MESON_TAC[]);;

let ALL_ORTHOGONAL_REGIONS_TAC =
  let is_all_nonoverlapping l tm =
    match tm with
      Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),l') ->
        l' = l
    | _ -> false in
  fun (asl,w) ->
    let l = rand w in
    ((REWRITE_TAC[GSYM ALL_MEM] THEN BETA_TAC THEN
      GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN
      CONV_TAC ORTHOGONAL_COMPONENTS_CONV) ORELSE
     FIRST_ASSUM(fun th ->
       if is_all_nonoverlapping l (concl th) then
         MP_TAC th THEN MATCH_MP_TAC MONO_ALL THEN
         REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
         ORTHOGONAL_COMPONENTS_TAC
       else NO_TAC)) (asl,w);;

let rec FRAME_PRESERVES_TAC g =
  ((MATCH_MP_TAC FRAME_PRESERVES_SEQ THEN CONJ_TAC THEN
    FRAME_PRESERVES_TAC) ORELSE
   (MATCH_MP_TAC FRAME_PRESERVES_REGIONS THEN ALL_ORTHOGONAL_REGIONS_TAC) ORELSE
   (MATCH_MP_TAC FRAME_PRESERVES_MAYCHANGE THEN REWRITE_TAC[ALL] THEN
    REPEAT CONJ_TAC THEN ORTHOGONAL_COMPONENTS_TAC) ORELSE
   (MATCH_MP_TAC FRAME_PRESERVES_ASSIGNS THEN ORTHOGONAL_COMPONENTS_TAC) ORELSE
   MATCH_ACCEPT_TAC FRAME_PRESERVES_EQ) g;;

(*** A region disjoint from all the regions, from a larger one that is ***)

let ALL_NONOVERLAPPING_SUB_TAC (asl,w) =
  match w with
    Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),l) ->
      (FIRST_ASSUM ACCEPT_TAC ORELSE
       FIRST_ASSUM(fun th ->
         match concl th with
           Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),l')
           when l' = l ->
             MP_TAC th THEN MATCH_MP_TAC MONO_ALL THEN
             REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
             NONOVERLAPPING_TAC
         | _ -> NO_TAC)) (asl,w)
  | _ -> failwith "ALL_NONOVERLAPPING_SUB_TAC";;

(* ------------------------------------------------------------------------- *)
(* Putting a frame in the form F0 ,, R, with R the frame of the regions,     *)
(* given that it contains R once. REGIONS_SWAP_CONV proves R ,, C = C ,, R   *)
(* for a frame C of known components, and REGIONS_FRAME_IDEMPOT_RULE proves  *)
(* (F0 ,, R) ,, (F0 ,, R) = F0 ,, R, which REGIONS_CALL_TAC needs.           *)
(* MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI must be expanded first.         *)
(* ------------------------------------------------------------------------- *)

let is_regions_frame_term tm =
  can (find_term (fun t -> match t with
         Comb(Const("MAYCHANGE",_),Comb(Comb(Const("MAP",_),_),_)) -> true
       | _ -> false)) tm;;

let REGIONS_SWAP_CONV =
  let is_seq tm =
    match tm with Comb(Comb(Const(",,",_),_),_) -> true | _ -> false in
  let dest_seq tm =
    match tm with Comb(Comb(Const(",,",_),l),r) -> l,r
                | _ -> failwith "dest_seq" in
  let sth1,sth2 = CONJ_PAIR SEQ_ID in
  let rec swap rtm ctm =
    if is_seq ctm then
      let a,b = dest_seq ctm in
      let tha = swap rtm a and thb = swap rtm b in
      let th1 = ISPECL [rtm;a;b] SEQ_ASSOC in
      let th2 = AP_THM (AP_TERM (rator(rator(rand(concl th1)))) tha) b in
      let th3 = SYM(ISPECL [a;rtm;b] SEQ_ASSOC) in
      let th4 = AP_TERM (rator(rand(concl th3))) thb in
      let th5 = ISPECL [a;b;rtm] SEQ_ASSOC in
      end_itlist TRANS [th1;th2;th3;th4;th5]
    else match ctm with
      Comb(Const("ASSIGNS",_),c) ->
        let regions = rand(rand rtm) in
        let th = ISPECL [c;regions] REGIONS_ASSIGNS_SWAP in
        let side = lhand(concl th) in
        MP th (prove(side,
          REPEAT GEN_TAC THEN CONV_TAC(LAND_CONV ASSIGNS_SWAP_CONV) THEN
          REFL_TAC))
    | Const("=",_) ->
        TRANS (ISPEC rtm sth2) (SYM(ISPEC rtm sth1))
    | _ -> failwith "REGIONS_SWAP_CONV" in
  fun tm ->
    let rtm,ctm = dest_seq tm in
    let cth = MAYCHANGE_CANON_CONV ctm in
    let ctm' = rand(concl cth) in
    let th = swap rtm ctm' in
    let lth = AP_TERM (rator tm) cth in
    let rth = AP_THM (AP_TERM (rator(rator(rand(concl th)))) (SYM cth)) rtm in
    TRANS lth (TRANS th rth);;

let REGIONS_FRAME_NORM_CONV =
  let is_regions tm =
    match tm with
      Comb(Const("MAYCHANGE",_),Comb(Comb(Const("MAP",_),_),_)) -> true
    | _ -> false in
  let dest_seq tm =
    match tm with Comb(Comb(Const(",,",_),l),r) -> l,r
                | _ -> failwith "dest_seq" in
  let rec rnorm tm =
    if is_regions tm then SYM(ISPEC tm (CONJUNCT1 SEQ_ID)) else
    let x,rest = dest_seq tm in
    if is_regions x then REGIONS_SWAP_CONV tm
    else if is_regions rest then REFL tm
    else
      let th = rnorm rest in
      let f0,r = dest_seq(rand(concl th)) in
      TRANS (AP_TERM (rator tm) th) (ISPECL [x;f0;r] SEQ_ASSOC) in
  fun tm ->
    let th0 = GEN_REWRITE_CONV TOP_DEPTH_CONV [GSYM SEQ_ASSOC] tm in
    TRANS th0 (rnorm(rand(concl th0)));;

let REGIONS_FRAME_IDEMPOT_RULE ftm =
  let f0,r = dest_binop
   `(,,):(armstate->armstate->bool)->(armstate->armstate->bool)->
         (armstate->armstate->bool)` ftm in
  let regions = rand(rand r) in
  let th = ISPECL [f0;regions] REGIONS_FRAME_IDEMPOT in
  let c1tm,c2tm = dest_conj(lhand(concl th)) in
  let c1 = prove(c1tm,MAYCHANGE_IDEMPOT_TAC)
  and c2 = REGIONS_SWAP_CONV(lhs c2tm) in
  MP th (CONJ c1 c2);;

(* ------------------------------------------------------------------------- *)
(* Versions of ENSURES_PRESERVED_TAC and ENSURES_EXISTING_PRESERVED_TAC for  *)
(* a frame that contains the regions.                                        *)
(* ------------------------------------------------------------------------- *)

let REGIONS_PRESERVED_TAC pname ctm =
  MATCH_MP_TAC(ISPEC ctm ENSURES_MAYCHANGE_PRESERVED) THEN
  CONJ_TAC THENL [CONV_TAC EXTENSIONALLY_VALID_COMPONENT_CONV; ALL_TAC] THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    FRAME_PRESERVES_TAC;
    REWRITE_TAC[GSYM CONJ_ASSOC] THEN
    W(fun (asl,w) -> X_GEN_TAC(mk_var(pname,type_of(fst(dest_forall w)))))];;

let REGIONS_EXISTING_PRESERVED_TAC ctm =
  W(fun (asl,w) ->
        MATCH_MP_TAC(ISPEC ctm ENSURES_MAYCHANGE_EXISTING_PRESERVED) THEN
        EXISTS_TAC(rand(find (fun e -> is_eq e && free_in ctm (lhand e))
                             (conjuncts(body(lhand(rator w))))))) THEN
  CONJ_TAC THENL [CONV_TAC EXTENSIONALLY_VALID_COMPONENT_CONV; ALL_TAC] THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    FRAME_PRESERVES_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    REWRITE_TAC[GSYM CONJ_ASSOC]];;

(* ------------------------------------------------------------------------- *)
(* Starting the frame again. In a simulation of a goal                       *)
(*                                                                           *)
(*   eventually arm (\s. Q s /\ F s0 s) s1                                   *)
(*                                                                           *)
(* with F = F0 ,, R idempotent and an assumption G s0 s1 where G is W ,, R,  *)
(* REGIONS_RESTART_TAC changes the goal to the same one with s1 for s0, if   *)
(* W is subsumed by F0, and starts a new MAYCHANGE assumption at s1.         *)
(* ------------------------------------------------------------------------- *)

let EVENTUALLY_FRAME_RESTART = prove
 (`!(step:S->S->bool) Q F G s0 s1.
      G s0 s1 /\ G subsumed F /\ F ,, F = F /\
      eventually step (\s. Q s /\ F s1 s) s1
      ==> eventually step (\s. Q s /\ F s0 s) s1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[subsumed] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
  X_GEN_TAC `t:S` THEN REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[seq] THEN ASM_MESON_TAC[]);;

let REGIONS_RESTART_TAC fidem svar (asl,w) =
  let is_regions tm =
    match tm with
      Comb(Const("MAYCHANGE",_),Comb(Comb(Const("MAP",_),_),_)) -> true
    | _ -> false in
  let gth = snd(find (fun (_,th) ->
    let c = concl th in
    is_comb c && rand c = svar && is_comb(rator c) &&
    (match rator(rator c) with
       Comb(Comb(Const(",,",_),_),r) -> is_regions r
     | _ -> false)) asl) in
  let gtm = rator(rator(concl gth)) and sjv = rand(rator(concl gth)) in
  (MATCH_MP_TAC EVENTUALLY_FRAME_RESTART THEN EXISTS_TAC gtm THEN
   REPEAT CONJ_TAC THENL
    [ACCEPT_TAC gth;
     MATCH_MP_TAC REGIONS_FRAME_SUBSUMED THEN SUBSUMED_MAYCHANGE_TAC;
     ACCEPT_TAC fidem;
     BETA_TAC THEN
     DISCARD_ASSUMPTIONS_TAC(vfree_in sjv o concl) THEN
     ASSUME_TAC(ISPEC svar MAYCHANGE_STARTER)]) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* Carrying an abstract predicate to the current state. For a goal P s with  *)
(* P s0 an assumption, where s0 is the state at which the current MAYCHANGE  *)
(* assumption W s0 s starts, ABSTRACT_TRANSFER_TAC uses a frame property     *)
(*                                                                           *)
(*   |- !b s s'. P b s /\                                                    *)
(*               (!x. EX (contained (x,1)) regions /\ ...                    *)
(*                    ==> read (memory :> bytes8 x) s' =                     *)
(*                        read (memory :> bytes8 x) s)                       *)
(*               ==> P b s'                                                  *)
(*                                                                           *)
(* such as those in sbrk_model and allocator_model, and shows that W         *)
(* preserves the bytes of the regions: each assumption                       *)
(* ALL (nonoverlapping (a,n)) regions gives nonoverlapping (x,1) (a,n).      *)
(* ------------------------------------------------------------------------- *)

let ABSTRACT_TRANSFER_TAC frame_ths (asl,w) =
  let skv = rand w in
  let gth = snd(find (fun (_,th) ->
     let c = concl th in maychange_term c && is_comb c && rand c = skv &&
     is_comb(rator c) && not(is_regions_frame_term c)) asl) in
  let sjv = rand(rator(concl gth)) in
  let wj = mk_comb(rator w,sjv) in
  let pth = snd(find (fun (_,th) -> concl th = wj) asl) in
  let xv = variant (itlist (union o thm_frees o snd) asl (frees w))
                   `x:int64` in
  let byte_tac =
    X_GEN_TAC xv THEN STRIP_TAC THEN
    FIRST_X_ASSUM(fun exth ->
      if can (term_match [] `EX (contained (x:int64,1)) l`) (concl exth) then
        ASSUME_TAC exth THEN
        MAP_EVERY (fun (_,th) ->
          try ASSUME_TAC(MATCH_MP EX_CONTAINED_ALL_NONOVERLAPPING
                                  (CONJ exth th))
          with Failure _ -> ALL_TAC) asl
      else failwith "ABSTRACT_TRANSFER_TAC") THEN
    W(fun (_,w') ->
       let c = rator(lhs w') in
       let gtm = mk_forall(`s:armstate`,mk_forall(`s':armstate`,
                  mk_imp(list_mk_comb(rator(rator(concl gth)),
                                      [`s:armstate`; `s':armstate`]),
                         mk_eq(mk_comb(c,`s':armstate`),
                               mk_comb(c,`s:armstate`))))) in
       SUBGOAL_THEN gtm (fun th -> MATCH_MP_TAC th THEN ACCEPT_TAC gth) THEN
       REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
       FRAME_PRESERVES_TAC) in
  MAP_FIRST (fun fth ->
    MATCH_MP_TAC fth THEN EXISTS_TAC sjv THEN CONJ_TAC THENL
     [ACCEPT_TAC pth; byte_tac]) frame_ths (asl,w);;

(* ------------------------------------------------------------------------- *)
(* Carrying the facts about a state across the frame of the regions,         *)
(* MAYCHANGE (MAP (\r. memory :> bytes r) regions) u s, which must be an     *)
(* assumption: the reads of components orthogonal to the regions, the code   *)
(* being loaded, and the MAYCHANGE assumption, which becomes W ,, R.         *)
(* ------------------------------------------------------------------------- *)

let REGIONS_TRANSFER_TAC execth uvar svar =
  let sth = prove
   (`!(r1:A->B->bool) (r2:B->C->bool) s0 s1 s2.
        r1 s0 s1 /\ r2 s1 s2 ==> (r1 ,, r2) s0 s2`,
    REWRITE_TAC[seq] THEN MESON_TAC[]) in
  let lth = MATCH_MP aligned_bytes_loaded_update (fst execth) in
  let is_regions_frame tm =
    match tm with
      Comb(Comb(Comb(Const("MAYCHANGE",_),Comb(Comb(Const("MAP",_),_),_)),u),s)
        -> u = uvar && s = svar
    | _ -> false in
  let preserve_tac rth =
    MATCH_MP_TAC REGIONS_PRESERVES THEN
    EXISTS_TAC(rand(rand(rator(rator(concl rth))))) THEN
    CONJ_TAC THENL [ALL_ORTHOGONAL_REGIONS_TAC; ACCEPT_TAC rth] in
  fun (asl,w) ->
    let rth = snd(find (fun (_,th) -> is_regions_frame(concl th)) asl) in
    let transfer th =
      let c = concl th in
      if maychange_term c then ASSUME_TAC(MATCH_MP sth (CONJ th rth)) else
      match c with
        Comb(Comb(Comb(Const("aligned_bytes_loaded",_),_),_),_) ->
          let th1 = SPEC svar (MATCH_MP lth th) in
          let etm = lhand(concl th1) in
          SUBGOAL_THEN etm (fun eth -> ASSUME_TAC(MP th1 eth)) THENL
           [preserve_tac rth; ALL_TAC]
      | Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),comp),u)),_)
          when u = uvar ->
          let etm = mk_eq(mk_comb(rator(lhs c),svar),lhs c) in
          SUBGOAL_THEN etm (fun eth -> ASSUME_TAC(TRANS eth th)) THENL
           [preserve_tac rth; ALL_TAC]
      | _ -> ALL_TAC in
    MAP_EVERY (fun (_,th) ->
        let c = concl th in
        if vfree_in uvar c && not(vfree_in svar c) then
          (try TRY(transfer th) with Failure _ -> ALL_TAC)
        else ALL_TAC) asl (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The call tactic. REGIONS_CALL_TAC name execth frame_ths fidem ilist n is  *)
(* used like LIBC_CALL_TAC, at the state s(n-1) whose PC is the address of   *)
(* the callee, with the contract an assumption with label name, unfolded to  *)
(* |- !args. P ==> ensures arm Pre Post C, where C ends with the frame of    *)
(* the regions. It instantiates the contract with ilist, proves its          *)
(* hypotheses, proves its precondition, carrying abstract predicates with    *)
(* ABSTRACT_TRANSFER_TAC and frame_ths, and then reaches the state sn after  *)
(* the call: the known components of C as writes, and the regions by        *)
(* REGIONS_TRANSFER_TAC. Then it starts the frame again from sn with         *)
(* REGIONS_RESTART_TAC, given fidem, the idempotence of the frame of the     *)
(* goal from REGIONS_FRAME_IDEMPOT_RULE.                                     *)
(* ------------------------------------------------------------------------- *)

let SEQ_SPLIT = prove
 (`!(r1:A->B->bool) (r2:B->C->bool) s s'.
        (r1 ,, r2) s s' <=> ?u. r1 s u /\ r2 u s'`,
  REWRITE_TAC[seq]);;

let ENSURES_BIGSTEP_LEMMA = prove
 (`!(step:S->S->bool) P Q C R s.
        P s /\ (!s'. Q s' /\ C s s' ==> eventually step R s')
        ==> ensures step P Q C ==> eventually step R s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [ensures] THEN
  DISCH_THEN(MP_TAC o SPEC `s:S`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(MESON[]
   `(!s:S. eventually step P s ==> eventually step Q s)
    ==> eventually step P s ==> eventually step Q s`) THEN
  GEN_REWRITE_TAC I [EVENTUALLY_IMP_EVENTUALLY] THEN
  ASM_REWRITE_TAC[]);;

let REGIONS_CALL_TAC name execth frame_ths fidem ilist0 n =
  let sname = "s"^string_of_int(n-1) and sname' = "s"^string_of_int n in
  let svar = mk_var(sname,`:armstate`)
  and svar' = mk_var(sname',`:armstate`)
  and uvar = mk_var(sname'^"_call",`:armstate`)
  and svar0 = mk_var("s",`:armstate`) in
  let ilist = map (vsubst[svar,svar0]) ilist0 in
  let discharge_tac =
    REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC;
           ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;
           ALL_NONOVERLAPPING_SUB_TAC;
           NONOVERLAPPING_TAC] in
  let call_tac cth =
    MP_TAC(SPECL ilist cth) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS; fst execth] THEN
    REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
    CONV_TAC(DEPTH_CONV VAL_WORD_NUMERAL_CONV) THEN
    W(fun (_,w) ->
      if is_imp(lhand w) then
        ANTS_TAC THENL
         [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
          discharge_tac;
          ALL_TAC]
      else ALL_TAC) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV)
      (!simulation_precanon_thms) THEN
    MATCH_MP_TAC ENSURES_BIGSTEP_LEMMA THEN CONJ_TAC THENL
     [BETA_TAC THEN REPEAT CONJ_TAC THEN
      FIRST [ASM_REWRITE_TAC[] THEN NO_TAC; ABSTRACT_TRANSFER_TAC frame_ths];
      BETA_TAC THEN X_GEN_TAC svar' THEN
      REPEAT(DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC)) THEN
      CONV_TAC(LAND_CONV(RATOR_CONV(RATOR_CONV REGIONS_FRAME_NORM_CONV))) THEN
      GEN_REWRITE_TAC LAND_CONV [SEQ_SPLIT] THEN
      GEN_REWRITE_TAC I [LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC uvar THEN
      GEN_REWRITE_TAC I [IMP_CONJ] THEN
      GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [MAYCHANGE; SEQ_ID] THEN
      GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [GSYM SEQ_ASSOC] THEN
      GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ASSIGNS_SEQ] THEN
      GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ASSIGNS_THM] THEN
      CONV_TAC(LAND_CONV(TOP_DEPTH_CONV BETA_CONV)) THEN
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT_GEN_ALPHA_TAC THEN
      NONSELFMODIFYING_STATE_UPDATE_TAC
       (MATCH_MP aligned_bytes_loaded_update (fst execth)) THEN
      ASSUMPTION_STATE_UPDATE_TAC THEN
      MAYCHANGE_STATE_UPDATE_TAC THEN
      DISCH_THEN(K ALL_TAC) THEN
      DISCARD_ASSUMPTIONS_TAC(vfree_in svar o concl) THEN
      DISCH_TAC THEN
      REGIONS_TRANSFER_TAC execth uvar svar' THEN
      DISCARD_ASSUMPTIONS_TAC(vfree_in uvar o concl) THEN
      REGIONS_RESTART_TAC fidem svar'] in
  REMOVE_THEN name (fun cth -> call_tac cth THEN LABEL_TAC name cth);;

(* ------------------------------------------------------------------------- *)
(* The final state, after a call. ENSURES_FINAL_STATE_TAC leaves the frame   *)
(* F0 ,, R, which follows from the MAYCHANGE assumption W, with W subsumed   *)
(* by F0.                                                                    *)
(* ------------------------------------------------------------------------- *)

let REGIONS_FINAL_STATE_TAC (asl,w) =
  let is_regions_seq tm =
    match tm with
      Comb(Comb(Comb(Comb(Const(",,",_),_),
                     Comb(Const("MAYCHANGE",_),Comb(Comb(Const("MAP",_),_),_))),
                _),_) -> true
    | _ -> false in
  (ENSURES_FINAL_STATE_TAC THEN
   W(fun (asl,w) ->
     let cjs = conjuncts w in
     if not(exists is_regions_seq cjs) then ALL_TAC else
     let ftm = find is_regions_seq cjs in
     let sf = rand ftm in
     let gth = snd(find (fun (_,th) ->
       let c = concl th in
       maychange_term c && is_comb c && rand c = sf &&
       not(is_regions_frame_term c)) asl) in
     let wtm = rator(rator(concl gth)) in
     SUBGOAL_THEN ftm (fun th -> REWRITE_TAC[th]) THENL
      [MATCH_MP_TAC REGIONS_FRAME_FINAL THEN EXISTS_TAC wtm THEN
       CONJ_TAC THENL [ACCEPT_TAC gth; SUBSUMED_MAYCHANGE_TAC];
       ASM_REWRITE_TAC[]])) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* Case splits during a simulation. CASE_SPLIT_TAC tm splits on tm and       *)
(* simplifies the other assumptions with the case. PC_CASES_TAC splits on   *)
(* the condition of a conditional PC, after a conditional branch, and        *)
(* CALL_COND_TAC k on the condition of an assumption about state sk such as  *)
(* the postcondition of sbrk_contract, splitting the conjunctions in it.     *)
(* ------------------------------------------------------------------------- *)

let CASE_SPLIT_TAC tm =
  ASM_CASES_TAC tm THEN
  FIRST_ASSUM(fun th ->
    if concl th = tm || concl th = mk_neg tm then
      RULE_ASSUM_TAC(fun th' ->
        if concl th' = concl th then th' else REWRITE_RULE[th] th')
    else NO_TAC);;

let PC_CASES_TAC (asl,w) =
  let pth = snd(find (fun (_,th) ->
    let c = concl th in
    is_eq c && is_read_pc(lhs c) && is_cond(rhs c)) asl) in
  let c = rand(rator(rator(rhs(concl pth)))) in
  CASE_SPLIT_TAC c (asl,w);;

let CALL_COND_TAC k (asl,w) =
  let sv = mk_var("s"^string_of_int k,`:armstate`) in
  let cth = snd(find (fun (_,th) ->
    let c = concl th in is_cond c && vfree_in sv c) asl) in
  let c = rand(rator(rator(concl cth))) in
  (CASE_SPLIT_TAC c THEN
   REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o
     check (fun th -> is_conj(concl th) && vfree_in sv (concl th))))) (asl,w);;
