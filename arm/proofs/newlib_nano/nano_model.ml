(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* newlib-nano's malloc and free as an instance of allocator_model.          *)
(*                                                                           *)
(* The source is newlib/libc/stdlib/nano-mallocr.c at newlib-cygwin commit   *)
(* 51fc50b510990e2196ecf77e0652057ac668ec79, built standalone (no _LIBC)     *)
(* for AArch64. There MALLOC_ALIGN and CHUNK_ALIGN are 8, MALLOC_PADDING is  *)
(* 0, CHUNK_OFFSET is 8 and MALLOC_MINCHUNK is 16. A chunk starts with a     *)
(* 64-bit size header, and malloc hands out the address 8 bytes in. The free *)
(* chunks form a list through memory, headed by the global free_list and     *)
(* sorted by address, with the next pointer at offset 8, which is the node   *)
(* layout of common/listseg.ml. malloc takes the first free chunk that is    *)
(* big enough, splitting it if at least MALLOC_MINCHUNK bytes would be left, *)
(* and otherwise extends the heap with sbrk_aligned. free puts a chunk back  *)
(* in address order and merges it with the free chunks next to it.          *)
(*                                                                           *)
(* The abstract state is a tuple (fl,al,ss,b):                               *)
(*                                                                           *)
(*  - fl is the free list, as (address,size) chunks in list order;           *)
(*  - al is the list of allocated chunks, as (address,size,n) with n the     *)
(*    size that malloc was asked for, the most recent first;                 *)
(*  - ss is the value of the global sbrk_start, which is 0 until malloc      *)
(*    first calls sbrk;                                                      *)
(*  - b is the break, the abstract state of sbrk_contract.                   *)
(*                                                                           *)
(* nano_alloc and nano_free follow malloc and free step by step. nano_repr   *)
(* is heap_repr: the free list in memory, the value of sbrk_start, the break *)
(* as brk_repr gives it, the size headers of the allocated chunks, and the   *)
(* invariant nano_inv. The model takes the addresses of the globals          *)
(* free_list, sbrk_start and errno and the sbrk region [start,limit) as      *)
(* parameters, so it does not depend on where the image is loaded.           *)
(* NANO_ALLOCATOR_MODEL proves that it is an instance of allocator_model     *)
(* with alignment 8, and NANO_INV_ALLOC and NANO_INV_FREE that nano_alloc    *)
(* and nano_free keep nano_inv.                                              *)
(*                                                                           *)
(* malloc compares sizes through int rem = r->size - alloc_size, a 32-bit    *)
(* difference. nano_alloc compares them exactly, which agrees with the code  *)
(* for free chunks below 2^31 bytes. free can merge chunks into larger ones, *)
(* so the proof of the code will need a bound, for example on the size of    *)
(* the sbrk region.                                                          *)
(* ========================================================================= *)

needs "arm/proofs/utils/alloc_contract.ml";;
needs "common/listseg.ml";;

(* ------------------------------------------------------------------------- *)
(* _sbrk_r as sbrk_contract describes it: from break b, an increment that    *)
(* fits below limit returns b and moves the break, and any other returns -1. *)
(* nano_sbrk_aligned follows sbrk_aligned. It sets sbrk_start to the break   *)
(* on the first call, asks for s bytes, and if the old break was not         *)
(* 8-aligned asks for the bytes up to the next multiple of 8 and returns     *)
(* that. The result is the pointer returned, or -1, with the new values of   *)
(* sbrk_start and the break. sbrk_aligned reads the break with _sbrk_r(0),   *)
(* which always succeeds, so the model uses b itself.                        *)
(* ------------------------------------------------------------------------- *)

let nano_sbrk = new_definition
 `nano_sbrk (limit:int64) (b:int64) (incr:int64) =
    if val b + val incr <= val limit then b,word_add b incr
    else word_neg(word 1),b`;;

let nano_sbrk_aligned = new_definition
 `nano_sbrk_aligned (limit:int64) ((ss:int64),(b:int64)) (s:int64) =
    let ss' = if ss = word 0 then b else ss in
    let p,b1 = nano_sbrk limit b s in
    if p = word_neg(word 1) then p,ss',b1 else
    let q = word_and (word_add p (word 7)) (word_not(word 7)) in
    if q = p then q,ss',b1 else
    let p',b2 = nano_sbrk limit b1 (word_sub q p) in
    if p' = word_neg(word 1) then p',ss',b2 else q,ss',b2`;;

(* ------------------------------------------------------------------------- *)
(* First fit. nano_fit k l finds the first chunk of l with at least k bytes  *)
(* and returns its address, the size of the chunk handed out and the free    *)
(* list as malloc's loop leaves it: the chunk is split if at least           *)
(* MALLOC_MINCHUNK bytes would be left, and otherwise taken whole.           *)
(* ------------------------------------------------------------------------- *)

let nano_fit = define
 `(nano_fit (k:num) ([]:(int64#num)list) = word 0:int64,0,[]:(int64#num)list) /\
  (nano_fit k (CONS (a,m) l) =
        if k <= m then
          if 16 <= m - k then a,k,CONS (word_add a (word k),m - k) l
          else a,m,l
        else let c,j,l' = nano_fit k l in c,j,CONS (a,m) l')`;;

(* ------------------------------------------------------------------------- *)
(* malloc(n). The chunk size k is n rounded up to a multiple of 8, plus the  *)
(* 8-byte header, and at least MALLOC_MINCHUNK. A request with k >= 2^31     *)
(* (MAX_ALLOC_SIZE) fails at once. Otherwise malloc hands out the first fit  *)
(* if there is one. If not, it gets k bytes from sbrk_aligned, and if that   *)
(* fails while the last free chunk ends at the break, it asks only for the   *)
(* bytes missing from that chunk and hands it out grown to k bytes. The      *)
(* result is the address after the header, or 0 if malloc fails, in which    *)
(* case it sets errno.                                                       *)
(* ------------------------------------------------------------------------- *)

let nano_alloc = new_definition
 `nano_alloc (limit:int64)
             ((fl:(int64#num)list),(al:(int64#num#num)list),
              (ss:int64),(b:int64))
             (n:num) =
    let k = MAX (8 * ((n + 7) DIV 8) + 8) 16 in
    if 2 EXP 31 <= k then word 0,(fl,al,ss,b)
    else if EX (\(a,m). k <= m) fl then
      let a,j,fl' = nano_fit k fl in
      word_add a (word 8),(fl',CONS (a,j,n) al,ss,b)
    else
      let r,ss',b' = nano_sbrk_aligned limit (ss,b) (word k) in
      if ~(r = word_neg(word 1)) then
        word_add r (word 8),(fl,CONS (r,k,n) al,ss',b')
      else if ~(fl = []) /\
              word_add (FST(LAST fl)) (word(SND(LAST fl))) = b' then
        let r',ss'',b'' =
          nano_sbrk_aligned limit (ss',b') (word(k - SND(LAST fl))) in
        if ~(r' = word_neg(word 1)) then
          word_add (FST(LAST fl)) (word 8),
          (BUTLAST fl,CONS (FST(LAST fl),k,n) al,ss'',b'')
        else word 0,(fl,al,ss'',b'')
      else word 0,(fl,al,ss',b')`;;

(* ------------------------------------------------------------------------- *)
(* free(p), for the chunk (a,k) with a = p - 8, puts it in the free list as  *)
(* nano_insert says. nano_link (a,k) l puts the chunk in front of l, merged  *)
(* with the first chunk of l if that starts where it ends. If the list is    *)
(* empty or a is below its head, free does just that. Otherwise it walks to  *)
(* the last chunk (c,m) at or below a, and nano_place merges the chunk into  *)
(* (c,m) if that ends at a, finds a double free if (c,m) overlaps it, and    *)
(* otherwise links it after (c,m). Either way the result is then merged with *)
(* the chunk after it if they are adjacent. nano_free leaves the state as it *)
(* is for p = 0 and for an address that is not a live block, which          *)
(* free_contract excludes.                                                   *)
(* ------------------------------------------------------------------------- *)

let nano_link = define
 `(nano_link (a:int64,k:num) [] = [a,k]) /\
  (nano_link (a,k) (CONS (c,m) l) =
        if val a + k = val c then CONS (a,k + m) l
        else CONS (a,k) (CONS (c,m) l))`;;

let nano_place = new_definition
 `nano_place (c:int64,m:num) (a:int64,k:num) l =
        if val c + m = val a then nano_link (c,m + k) l
        else if val a < val c + m then CONS (c,m) l
        else CONS (c,m) (nano_link (a,k) l)`;;

let nano_insert_after = define
 `(nano_insert_after (c:int64,m:num) (a:int64,k:num) [] =
        nano_place (c,m) (a,k) []) /\
  (nano_insert_after (c,m) (a,k) (CONS (d,j) l) =
        if val d <= val a then CONS (c,m) (nano_insert_after (d,j) (a,k) l)
        else nano_place (c,m) (a,k) (CONS (d,j) l))`;;

let nano_insert = define
 `(nano_insert (a:int64,k:num) [] = [a,k]) /\
  (nano_insert (a,k) (CONS (c,m) l) =
        if val a < val c then nano_link (a,k) (CONS (c,m) l)
        else nano_insert_after (c,m) (a,k) l)`;;

let nano_free = new_definition
 `nano_free ((fl:(int64#num)list),(al:(int64#num#num)list),(ss:int64),(b:int64))
            (p:int64) =
    let a = word_sub p (word 8) in
    if ~(p = word 0) /\ MEM a (MAP FST al)
    then nano_insert (a,FST(ASSOC a al)) fl,FILTER (\(c,k,n). ~(c = a)) al,ss,b
    else fl,al,ss,b`;;

(* ------------------------------------------------------------------------- *)
(* The live blocks are the allocated chunks without their headers, with the  *)
(* sizes that malloc was asked for.                                          *)
(* ------------------------------------------------------------------------- *)

let nano_live = new_definition
 `nano_live ((fl:(int64#num)list),(al:(int64#num#num)list),
             (ss:int64),(b:int64)) =
    MAP (\(a,k,n). word_add a (word 8),n) al`;;

(* ------------------------------------------------------------------------- *)
(* The invariant on the abstract state:                                      *)
(*                                                                           *)
(*  - the free list is sorted by address, and its chunks are 8-aligned with  *)
(*    sizes that are multiples of 8 and at least MALLOC_MINCHUNK;            *)
(*  - no two free chunks are adjacent;                                       *)
(*  - the allocated chunks are 8-aligned with sizes that are multiples of 8, *)
(*    at least 16 and below 2^63, so that free reads the header as a size    *)
(*    and not as a padding offset, and each has room for the n bytes asked   *)
(*    for after its header;                                                  *)
(*  - no two chunks, free or allocated, overlap;                             *)
(*  - every chunk lies in [ss,b), between sbrk_start and the break;          *)
(*  - there are no chunks before sbrk_start is set, and once it is set it    *)
(*    lies in the sbrk region at or below the break.                         *)
(* ------------------------------------------------------------------------- *)

let nano_inv = new_definition
 `nano_inv (start:int64)
           ((fl:(int64#num)list),(al:(int64#num#num)list),
            (ss:int64),(b:int64)) <=>
    sorted_chunks fl /\
    ALL (\(a,m). 8 divides val a /\ 8 divides m /\ 16 <= m) fl /\
    (!a m c j. MEM (a,m) fl /\ MEM (c,j) fl ==> ~(val a + m = val c)) /\
    ALL (\(a,k,n). 8 divides val a /\ 8 divides k /\ 16 <= k /\
                   n + 8 <= k /\ k < 2 EXP 63) al /\
    PAIRWISE (\(a,m) (c,j). val a + m <= val c \/ val c + j <= val a)
             (APPEND fl (MAP (\(a,k,n). a,k) al)) /\
    ALL (\(a,m). val ss <= val a /\ val a + m <= val b)
        (APPEND fl (MAP (\(a,k,n). a,k) al)) /\
    (ss = word 0 /\ fl = [] /\ al = [] \/
     ~(ss = word 0) /\ val start <= val ss /\ val ss <= val b)`;;

(* ------------------------------------------------------------------------- *)
(* heap_repr for newlib-nano: the free list in memory from the head pointer  *)
(* in free_list, the value of sbrk_start, the break b in the sense of the    *)
(* brk_repr of sbrk_contract, the size headers of the allocated chunks, and  *)
(* nano_inv. The allocator owns its three globals, the regions of sbrk and   *)
(* the sbrk region itself.                                                   *)
(* ------------------------------------------------------------------------- *)

let nano_repr = new_definition
 `nano_repr (free_list:int64) (sbrk_start:int64) (start:int64)
            (brk_repr:int64->armstate->bool)
            ((fl:(int64#num)list),(al:(int64#num#num)list),(ss:int64),(b:int64))
            (s:armstate) <=>
    listseg (read memory s) (read (memory :> bytes64 free_list) s)
            (word 0) fl /\
    read (memory :> bytes64 sbrk_start) s = ss /\
    brk_repr b s /\
    ALL (\(a,k,n). read (memory :> bytes64 a) s = word k) al /\
    nano_inv start (fl,al,ss,b)`;;

let nano_regions = new_definition
 `nano_regions (free_list:int64) (sbrk_start:int64) (errno:int64)
               (sregions:(int64#num)list) (start:int64) (limit:int64) =
    APPEND [free_list,8; sbrk_start,8; errno,4; start,val limit - val start]
           sregions`;;

(* ------------------------------------------------------------------------- *)
(* sbrk_aligned. Rounding up to a multiple of 8 is an and with ~7, and when  *)
(* the call succeeds it returns an 8-aligned pointer with s bytes after it   *)
(* below the new break. The break never goes down, and does not go past      *)
(* limit if it started at or below it.                                       *)
(* ------------------------------------------------------------------------- *)

let VAL_WORD_ALIGN8 = prove
 (`!x:int64. val(word_and x (word_not(word 7))) = 8 * val x DIV 8`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`x:int64`; `3`] VAL_WORD_AND_NOT_MASK_WORD) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let NANO_SBRK_ALIGNED = prove
 (`!limit ss b s r ss' b'.
        nano_sbrk_aligned limit (ss,b) s = (r,ss',b')
        ==> ss' = (if ss = word 0 then b else ss) /\
            val b <= val b' /\
            (val b <= val limit ==> val b' <= val limit) /\
            (~(r = word_neg(word 1))
             ==> 8 divides val r /\ val b <= val r /\
                 val r + val s <= val b' /\ val b' <= val limit)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nano_sbrk_aligned; nano_sbrk] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_CASES_TAC `val(b:int64) + val(s:int64) <= val(limit:int64)` THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THENL
   [ALL_TAC;
    REWRITE_TAC[PAIR_EQ] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC o GSYM) THEN
    REWRITE_TAC[LE_REFL]] THEN
  ABBREV_TAC `q = word_and (word_add b (word 7)) (word_not (word 7)):int64` THEN
  SUBGOAL_THEN `val(word_add b s:int64) = val b + val s` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ADD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `limit:int64` VAL_BOUND_64) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `8 divides val(q:int64)` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN REWRITE_TAC[VAL_WORD_ALIGN8] THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN

  (*** _sbrk_r returned the break, but it was -1 ***)

  ASM_CASES_TAC `b = word_neg(word 1):int64` THENL
   [FIRST_ASSUM(fun th -> REWRITE_TAC[EQT_INTRO th; PAIR_EQ]) THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC o GSYM) THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ASM_MESON_TAC[]];
    ASM_REWRITE_TAC[]] THEN

  (*** The break was aligned ***)

  ASM_CASES_TAC `q:int64 = b` THENL
   [FIRST_ASSUM(fun th -> REWRITE_TAC[EQT_INTRO th; PAIR_EQ]) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o
      check (fun th -> concl th = `q:int64 = b`)) THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC o GSYM) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[]] THEN

  (*** The second _sbrk_r, for the bytes up to q ***)

  MP_TAC(ISPECL [`q:int64`; `b:int64`] VAL_WORD_SUB_CASES) THEN
  REWRITE_TAC[DIMINDEX_64] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `limit:int64` VAL_BOUND_64) THEN DISCH_TAC THEN
  ASM_CASES_TAC
   `(val(b:int64) + val(s:int64)) + val(word_sub q b:int64) <=
    val(limit:int64)` THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THENL
   [ALL_TAC;
    REWRITE_TAC[PAIR_EQ] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC o GSYM) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC] THEN
  SUBGOAL_THEN `val(b:int64) <= val(q:int64)` ASSUME_TAC THENL
   [ASM_CASES_TAC `val(b:int64) <= val(q:int64)` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(val(b:int64) + val(s:int64)) + val(word_sub q b:int64) <=
      val(limit:int64)` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `val(word_add (word_add b s) (word_sub q b):int64) = val q + val s`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[VAL_WORD_ADD] THEN ASM_REWRITE_TAC[DIMINDEX_64] THEN
    SUBGOAL_THEN
     `(val(b:int64) + val(s:int64)) + val(q:int64) - val b = val q + val s`
    SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC
     `(val(b:int64) + val(s:int64)) + val(word_sub q b:int64) <=
      val(limit:int64)` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `word_add b s:int64 = word_neg(word 1)` THENL
   [FIRST_ASSUM(fun th -> REWRITE_TAC[EQT_INTRO th; PAIR_EQ]);
    ASM_REWRITE_TAC[PAIR_EQ]] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC o GSYM) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* First fit, in the form a proof of malloc's loop can use: if the loop      *)
(* stops at the chunk (a,m) after the chunks l1, all too small, nano_fit     *)
(* returns that chunk and the list with it split or removed.                 *)
(* ------------------------------------------------------------------------- *)

let NANO_FIT_SPLIT = prove
 (`!k l1 a m l2.
        ALL (\(c,j). j < k) l1 /\ k <= m
        ==> nano_fit k (APPEND l1 (CONS (a,m) l2)) =
            if 16 <= m - k
            then a,k,APPEND l1 (CONS (word_add a (word k),m - k) l2)
            else a,m,APPEND l1 l2`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; APPEND; nano_fit] THEN
  REPEAT GEN_TAC THENL [DISCH_THEN(fun th -> REWRITE_TAC[th]); ALL_TAC] THEN
  SPEC_TAC(`h:int64#num`,`h:int64#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; nano_fit] THEN
  MAP_EVERY X_GEN_TAC [`c:int64`; `j:num`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM NOT_LT] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`a:int64`; `m:num`; `l2:(int64#num)list`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  COND_CASES_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The cases of nano_alloc. When it succeeds the new chunk (a,k) has room    *)
(* for the n bytes after its header and lies in a free chunk (first fit),    *)
(* at or above the old break (fresh memory from sbrk), or in the last free   *)
(* chunk, which ended at the break, and the bytes sbrk added after it.       *)
(* ------------------------------------------------------------------------- *)

let NANO_ALLOC_CASES = prove
 (`!limit fl al ss b n p fl' al' ss' b'.
        ALL (\(a,m). val a + m <= val b) fl /\
        nano_alloc limit (fl,al,ss,b) n = (p,(fl',al',ss',b'))
        ==> p = word 0 /\ al' = al \/
            ?a k. p = word_add a (word 8) /\ al' = CONS (a,k,n) al /\
                  n + 8 <= k /\
                  ((?m. MEM (a,m) fl /\ k <= m) \/
                   8 divides val a /\ val b <= val a /\
                   val a + k <= val limit \/
                   (?m. MEM (a,m) fl /\ val a + m = val b /\
                        val a + k <= val limit))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[nano_alloc] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC `k = MAX (8 * (n + 7) DIV 8 + 8) 16` THEN
  SUBGOAL_THEN `n + 8 <= k` ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN MP_TAC(SPECL [`n + 7`; `8`] DIVISION) THEN ARITH_TAC;
    ALL_TAC] THEN
  COND_CASES_TAC THENL [REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[]; ALL_TAC] THEN
  COND_CASES_TAC THENL
   [(*** First fit ***)

    FIRST_X_ASSUM(MP_TAC o MATCH_MP EX_SPLIT_FIRST) THEN
    REWRITE_TAC[EXISTS_PAIR_THM] THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`l1:(int64#num)list`; `c:int64`; `j:num`; `l2:(int64#num)list`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC
     (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `ALL (\y. ~(\(a:int64,m). k <= m) y) l1 ==> ALL (\(c:int64,j). j < k) l1`
    (fun th -> DISCH_THEN(ASSUME_TAC o MATCH_MP th)) THENL
     [MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM; NOT_LE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[NANO_FIT_SPLIT] THEN COND_CASES_TAC THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) THEN
    DISJ2_TAC THEN
    REWRITE_TAC[MEM_APPEND; MEM; PAIR_EQ; CONS_11; RIGHT_EXISTS_AND_THM;
                UNWIND_THM1] THEN
    ASM_MESON_TAC[LE_REFL; LE_TRANS];
    ALL_TAC] THEN

  (*** No chunk fits, so malloc calls sbrk_aligned ***)

  SUBGOAL_THEN
   `?r ss1 b1. nano_sbrk_aligned limit (ss,b) (word k) = (r,ss1,b1)`
  (REPEAT_TCL CHOOSE_THEN (fun th ->
     MP_TAC(MATCH_MP NANO_SBRK_ALIGNED th) THEN REWRITE_TAC[th])) THENL
   [MESON_TAC[PAIR]; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN `val(word k:int64) = k` SUBST1_TAC THENL
   [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_CASES_TAC `r = word_neg(word 1):int64` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[PAIR_EQ] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) THEN
    DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`r:int64`; `k:num`] THEN
    ASM_MESON_TAC[LE_TRANS]] THEN
  ASM_REWRITE_TAC[] THEN

  (*** sbrk_aligned failed; the last free chunk may end at the break ***)

  ASM_CASES_TAC
   `~(fl:(int64#num)list = []) /\
    word_add (FST (LAST fl)) (word (SND (LAST fl))) = b1` THENL
   [ALL_TAC; ASM_REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[]] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SUBGOAL_THEN `MEM (LAST fl) (fl:(int64#num)list)` MP_TAC THENL
   [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV)
      [GSYM(MATCH_MP APPEND_BUTLAST_LAST th)]) THEN
    REWRITE_TAC[MEM_APPEND; MEM];
    ALL_TAC] THEN
  SPEC_TAC(`LAST fl:int64#num`,`x:int64#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `m:num`] THEN
  DISCH_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `?r2 ss2 b2. nano_sbrk_aligned limit ((if ss = word 0 then b else ss),b1)
                                  (word(k - m)) = (r2,ss2,b2)`
  (REPEAT_TCL CHOOSE_THEN (fun th ->
     MP_TAC(MATCH_MP NANO_SBRK_ALIGNED th) THEN REWRITE_TAC[th])) THENL
   [MESON_TAC[PAIR]; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN `val(a:int64) + m <= val(b:int64) /\ m < k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `ALL (\(a,m). val(a:int64) + m <= val(b:int64)) fl` THEN
      REWRITE_TAC[GSYM ALL_MEM] THEN
      DISCH_THEN(MP_TAC o SPEC `(a:int64,m:num)`) THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `~EX (\(a:int64,m). k <= m) fl` THEN
      REWRITE_TAC[GSYM EX_MEM; NOT_EXISTS_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `(a:int64,m:num)`) THEN
      ASM_REWRITE_TAC[NOT_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(b1:int64) = val(a:int64) + m` ASSUME_TAC THENL
   [EXPAND_TAC "b1" THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC MOD_DOWN_CONV THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `b:int64` VAL_BOUND_64) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word(k - m):int64) = k - m` SUBST1_TAC THENL
   [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_CASES_TAC `r2 = word_neg(word 1):int64` THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) THEN
  REWRITE_TAC[] THEN DISJ2_TAC THEN
  MAP_EVERY EXISTS_TAC [`a:int64`; `k:num`] THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN DISJ2_TAC THEN EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `val(b1:int64) = val(a:int64) + m` THEN
  UNDISCH_TAC `val(b:int64) <= val(b1:int64)` THEN
  UNDISCH_TAC `val(a:int64) + m <= val(b:int64)` THEN
  UNDISCH_TAC `m:num < k` THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* What nano_inv says about one chunk or a pair of chunks. MEM_FACTS_TAC     *)
(* `MEM x l` adds the conclusions of the assumptions !y. MEM y l ==> P y,    *)
(* split into conjuncts, for the given member x of l.                        *)
(* ------------------------------------------------------------------------- *)

let NANO_INV_MEM = prove
 (`!start fl al ss b.
        nano_inv start (fl,al,ss,b)
        ==> (!a m. MEM (a,m) fl
                   ==> 8 divides val a /\ 8 divides m /\ 16 <= m /\
                       val start <= val a /\ val a + m <= val b) /\
            (!a k n. MEM (a,k,n) al
                     ==> 8 divides val a /\ 8 divides k /\ 16 <= k /\
                         n + 8 <= k /\ k < 2 EXP 63 /\
                         val start <= val a /\ val a + k <= val b) /\
            (!a k n c m. MEM (a,k,n) al /\ MEM (c,m) fl
                         ==> val a + k <= val c \/ val c + m <= val a) /\
            (!a k n c j n'. MEM (a,k,n) al /\ MEM (c,j,n') al
                            ==> (a,k,n) = (c,j,n') \/
                                val a + k <= val c \/ val c + j <= val a)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[nano_inv; PAIRWISE_APPEND; ALL_APPEND; ALL_MAP; PAIRWISE_MAP] THEN
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM; MEM_MAP; EXISTS_PAIR_THM; o_THM;
              PAIR_EQ] THEN
  STRIP_TAC THENL [ASM_REWRITE_TAC[MEM]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[LE_TRANS]; ASM_MESON_TAC[LE_TRANS]; ASM_MESON_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o
    SPECL [`(a:int64,k:num,n:num)`; `(c:int64,j:num,n':num)`] o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] PAIRWISE_MEM) o
    check (is_comb o concl)) THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
  MESON_TAC[]);;

let NANO_INV_PAIRWISE = prove
 (`!start fl al ss b.
        nano_inv start (fl,al,ss,b)
        ==> PAIRWISE
             (\(a,k,n) (c,j,n'). val a + k <= val c \/ val c + j <= val a) al`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nano_inv; PAIRWISE_APPEND; PAIRWISE_MAP] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] PAIRWISE_IMPLIES) o
    check (fun th -> rand(concl th) = `al:(int64#num#num)list`)) THEN
  REWRITE_TAC[FORALL_PAIR_THM]);;

let MEM_FACTS_TAC tm =
  let mth = ASSUME tm in
  ASSUM_LIST(fun ths ->
    MAP_EVERY (fun th -> try MAP_EVERY ASSUME_TAC (CONJUNCTS(MATCH_MP th mth))
                         with Failure _ -> ALL_TAC) ths);;

let VAL_WORD_ADD_LT = prove
 (`!(a:int64) n. val a + n < 2 EXP 64 ==> val(word_add a (word n)) = val a + n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC MOD_DOWN_CONV THEN MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Well-formedness: the live blocks lie in the sbrk region after their       *)
(* headers, and they are disjoint because the chunks are.                    *)
(* ------------------------------------------------------------------------- *)

let NANO_LIVE_WELLFORMED = prove
 (`!free_list sbrk_start errno sregions start limit brk_repr fl al ss b s.
        sbrk_model sregions start limit brk_repr /\
        nano_repr free_list sbrk_start start brk_repr (fl,al,ss,b) s
        ==> ALL (\(p,n). ~(p = word 0) /\ aligned 8 p /\
                         EX (contained (p,n))
                            (nano_regions free_list sbrk_start errno sregions
                                          start limit))
                (nano_live (fl,al,ss,b)) /\
            PAIRWISE nonoverlapping (nano_live (fl,al,ss,b)) /\
            PAIRWISE (\(p,m) (q,n). ~(p = q)) (nano_live (fl,al,ss,b))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sbrk_model; nano_repr; nano_live] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `val(b:int64) <= val(limit:int64)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NANO_INV_PAIRWISE) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NANO_INV_MEM) THEN
  MP_TAC(ISPEC `limit:int64` VAL_BOUND_64) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!a k n. MEM (a,k,n) (al:(int64#num#num)list)
            ==> val(word_add a (word 8):int64) = val a + 8 /\
                val a + 8 + n <= val(limit:int64)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MEM_FACTS_TAC `MEM (a:int64,k:num,n:num) al` THEN
    CONJ_TAC THENL [MATCH_MP_TAC VAL_WORD_ADD_LT; ALL_TAC] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ALL_MAP; GSYM ALL_MEM; FORALL_PAIR_THM; o_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:int64`; `k:num`; `n:num`] THEN DISCH_TAC THEN
    MEM_FACTS_TAC `MEM (a:int64,k:num,n:num) al` THEN
    REWRITE_TAC[GSYM VAL_EQ_0; aligned; DIMINDEX_64; nano_regions; APPEND;
                EX] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ARITH_TAC;
      CONV_TAC(ONCE_DEPTH_CONV NUM_EXP_CONV THENC DIVIDES_CONV);
      ASM_SIMP_TAC[DIVIDES_ADD; DIVIDES_REFL];
      DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN
      MATCH_MP_TAC CONTAINED_CHUNKS THEN ASM_ARITH_TAC];
    REWRITE_TAC[PAIRWISE_MAP] THEN
    FIRST_ASSUM(fun th -> MATCH_MP_TAC
     (MATCH_MP (REWRITE_RULE[IMP_CONJ] PAIRWISE_IMPLIES) th)) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`a:int64`; `k:num`; `n:num`; `c:int64`; `j:num`; `n':num`] THEN
    REPEAT DISCH_TAC THEN
    MEM_FACTS_TAC `MEM (a:int64,k:num,n:num) al` THEN
    MEM_FACTS_TAC `MEM (c:int64,j:num,n':num) al` THEN
    MATCH_MP_TAC NONOVERLAPPING_CHUNKS THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    REWRITE_TAC[PAIRWISE_MAP] THEN
    FIRST_ASSUM(fun th -> MATCH_MP_TAC
     (MATCH_MP (REWRITE_RULE[IMP_CONJ] PAIRWISE_IMPLIES) th)) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`a:int64`; `k:num`; `n:num`; `c:int64`; `j:num`; `n':num`] THEN
    DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
    MEM_FACTS_TAC `MEM (a:int64,k:num,n:num) al` THEN
    MEM_FACTS_TAC `MEM (c:int64,j:num,n':num) al` THEN
    DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The frame property. nano_repr reads the two globals, the regions of sbrk  *)
(* and the chunk headers, all of them owned and outside the live blocks:     *)
(* the globals and the regions of sbrk are outside the sbrk region, a free   *)
(* chunk is disjoint from the allocated ones, and an allocated chunk's       *)
(* header is just before its live block.                                     *)
(* ------------------------------------------------------------------------- *)

let READ_MEMORY_BYTES64_EQ = prove
 (`!(a:int64) (s:armstate) s'.
        read (memory :> bytes(a,8)) s' = read (memory :> bytes(a,8)) s
        ==> read (memory :> bytes64 a) s' = read (memory :> bytes64 a) s`,
  REWRITE_TAC[bytes64; READ_COMPONENT_COMPOSE] THEN SIMP_TAC[]);;

let NANO_FRAME_BYTES = prove
 (`!regions live (s:armstate) s' r len.
        (!x. EX (contained (x,1)) regions /\ ALL (nonoverlapping (x,1)) live
             ==> read (memory :> bytes8 x) s' = read (memory :> bytes8 x) s) /\
        EX (contained (r,len)) regions /\ ALL (nonoverlapping (r,len)) live
        ==> read (memory :> bytes(r,len)) s' = read (memory :> bytes(r,len)) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[READ_MEMORY_BYTES_EQ_BYTES8] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  SUBGOAL_THEN `contained (word_add r (word i),1) (r:int64,len)`
  ASSUME_TAC THENL
   [REWRITE_TAC[CONTAINED] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    EXISTS_TAC `i + j:num` THEN CONJ_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] EX_IMP) o
      check (fun th -> rator(concl th) = `EX (contained (r:int64,len))`)) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
    UNDISCH_TAC `contained (word_add r (word i),1) (r:int64,len)` THEN
    UNDISCH_TAC `contained (r:int64,len) (p1,p2)` THEN
    REWRITE_TAC[contained] THEN MESON_TAC[CONTAINED_MODULO_TRANS];
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] ALL_IMP) o
      check (fun th ->
        rator(concl th) = `ALL (nonoverlapping (r:int64,len))`)) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
    MAP_EVERY EXISTS_TAC [`r:int64`; `len:num`; `p1:int64`; `p2:num`] THEN
    ASM_REWRITE_TAC[contained; CONTAINED_MODULO_REFL; LE_REFL]]);;

let NANO_REPR_FRAME = prove
 (`!free_list sbrk_start errno sregions start limit brk_repr fl al ss b s s'.
        sbrk_model sregions start limit brk_repr /\
        nonoverlapping (free_list,8) (start,val limit - val start) /\
        nonoverlapping (sbrk_start,8) (start,val limit - val start) /\
        nano_repr free_list sbrk_start start brk_repr (fl,al,ss,b) s /\
        (!x. EX (contained (x,1))
                (nano_regions free_list sbrk_start errno sregions
                              start limit) /\
             ALL (nonoverlapping (x,1)) (nano_live (fl,al,ss,b))
             ==> read (memory :> bytes8 x) s' = read (memory :> bytes8 x) s)
        ==> nano_repr free_list sbrk_start start brk_repr (fl,al,ss,b) s'`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `regions = nano_regions free_list sbrk_start errno sregions start limit` THEN
  ABBREV_TAC `live = nano_live (fl,al,ss,b)` THEN
  REWRITE_TAC[sbrk_model] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!r len. EX (contained (r,len)) regions /\ ALL (nonoverlapping (r,len)) live
            ==> read (memory :> bytes(r,len)) s' =
                read (memory :> bytes(r,len)) s`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NANO_FRAME_BYTES THEN
    MAP_EVERY EXISTS_TAC
     [`regions:(int64#num)list`; `live:(int64#num)list`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `nano_repr free_list sbrk_start start brk_repr (fl,al,ss,b) s` THEN
  REWRITE_TAC[nano_repr] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `val(b:int64) <= val(limit:int64)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NANO_INV_MEM) THEN
  MP_TAC(ISPEC `limit:int64` VAL_BOUND_64) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!c j n'. MEM (c,j,n') (al:(int64#num#num)list)
             ==> val(word_add c (word 8):int64) = val c + 8 /\
                 contained (word_add c (word 8),n')
                           (start:int64,val(limit:int64) - val start)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MEM_FACTS_TAC `MEM (c:int64,j:num,n':num) al` THEN
    SUBGOAL_THEN `val(word_add c (word 8):int64) = val c + 8` ASSUME_TAC THENL
     [MATCH_MP_TAC VAL_WORD_ADD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTAINED_CHUNKS THEN ASM_ARITH_TAC;
    ALL_TAC] THEN

  (*** The globals are outside the sbrk region and so the live blocks ***)

  SUBGOAL_THEN
   `!x:int64 len.
        EX (contained (x,len)) regions /\
        nonoverlapping (x,len) (start:int64,val(limit:int64) - val start)
        ==> read (memory :> bytes(x,len)) s' = read (memory :> bytes(x,len)) s`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "live" THEN REWRITE_TAC[nano_live; ALL_MAP] THEN
    REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM; o_THM] THEN
    MAP_EVERY X_GEN_TAC [`c:int64`; `j:num`; `n':num`] THEN DISCH_TAC THEN
    MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
    MAP_EVERY EXISTS_TAC
     [`x:int64`; `len:num`; `start:int64`;
      `val(limit:int64) - val(start:int64)`] THEN
    ASM_SIMP_TAC[contained; CONTAINED_MODULO_REFL; LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes64 free_list) s' =
    read (memory :> bytes64 free_list) s /\
    read (memory :> bytes64 sbrk_start) s' =
    read (memory :> bytes64 sbrk_start) s`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC READ_MEMORY_BYTES64_EQ THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "regions" THEN
    REWRITE_TAC[nano_regions; APPEND; EX; contained; CONTAINED_MODULO_REFL;
                LE_REFL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [(*** The free list: its node headers lie in free chunks ***)

    UNDISCH_TAC
     `listseg (read memory s) (read (memory :> bytes64 free_list) s)
              (word 0) fl` THEN
    MATCH_MP_TAC(TAUT `(q <=> p) ==> p ==> q`) THEN
    MATCH_MP_TAC LISTSEG_FRAME THEN
    MAP_EVERY X_GEN_TAC [`a:int64`; `m:num`] THEN DISCH_TAC THEN
    MEM_FACTS_TAC `MEM (a:int64,m:num) fl` THEN
    REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `live:(int64#num)list`)) (concl th) &&
      can (find_term ((=) `len:num`)) (concl th))) THEN
    CONJ_TAC THENL
     [EXPAND_TAC "regions" THEN REWRITE_TAC[nano_regions; APPEND; EX] THEN
      DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN
      MATCH_MP_TAC CONTAINED_CHUNKS THEN ASM_ARITH_TAC;
      EXPAND_TAC "live" THEN REWRITE_TAC[nano_live; ALL_MAP] THEN
      REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM; o_THM] THEN
      MAP_EVERY X_GEN_TAC [`c:int64`; `j:num`; `n':num`] THEN DISCH_TAC THEN
      MEM_FACTS_TAC `MEM (c:int64,j:num,n':num) al` THEN
      MATCH_MP_TAC NONOVERLAPPING_CHUNKS THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
        [`c:int64`; `j:num`; `n':num`; `a:int64`; `m:num`] o
        check (fun th -> is_forall(concl th) &&
                         length(fst(strip_forall(concl th))) = 5)) THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];

    (*** The break: the regions of sbrk are outside the sbrk region ***)

    FIRST_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `s:armstate` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:int64` THEN DISCH_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `live:(int64#num)list`)) (concl th) &&
      not(can (find_term ((=) `len:num`)) (concl th)))) THEN
    CONJ_TAC THENL
     [EXPAND_TAC "regions" THEN REWRITE_TAC[nano_regions; APPEND; EX] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `EX (contained (x:int64,1)) sregions` THEN
    UNDISCH_TAC
     `ALL (nonoverlapping (start:int64,val(limit:int64) - val start))
          sregions` THEN
    REWRITE_TAC[GSYM ALL_MEM; GSYM EX_MEM; FORALL_PAIR_THM;
                EXISTS_PAIR_THM] THEN
    DISCH_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `r:int64`
     (X_CHOOSE_THEN `rl:num` STRIP_ASSUME_TAC)) THEN
    EXPAND_TAC "live" THEN
    REWRITE_TAC[nano_live; MEM_MAP; EXISTS_PAIR_THM; PAIR_EQ] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
    MAP_EVERY EXISTS_TAC
     [`r:int64`; `rl:num`; `start:int64`;
      `val(limit:int64) - val(start:int64)`] THEN
    ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_SIMP_TAC[];

    (*** The size headers of the allocated chunks ***)

    UNDISCH_TAC
     `ALL (\(a,k,n). read (memory :> bytes64 a) s = word k)
          (al:(int64#num#num)list)` THEN
    REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`a:int64`; `k:num`; `n:num`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`a:int64`; `k:num`; `n:num`] o
      check (fun th -> is_forall(concl th) &&
                       can (find_term ((=) `s:armstate`)) (concl th) &&
                       length(fst(strip_forall(concl th))) = 3)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC READ_MEMORY_BYTES64_EQ THEN
    MEM_FACTS_TAC `MEM (a:int64,k:num,n:num) al` THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `live:(int64#num)list`)) (concl th) &&
      can (find_term ((=) `len:num`)) (concl th))) THEN
    CONJ_TAC THENL
     [EXPAND_TAC "regions" THEN REWRITE_TAC[nano_regions; APPEND; EX] THEN
      DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN
      MATCH_MP_TAC CONTAINED_CHUNKS THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    EXPAND_TAC "live" THEN REWRITE_TAC[nano_live; ALL_MAP] THEN
    REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM; o_THM] THEN
    MAP_EVERY X_GEN_TAC [`c:int64`; `j:num`; `n':num`] THEN DISCH_TAC THEN
    MEM_FACTS_TAC `MEM (c:int64,j:num,n':num) al` THEN
    MATCH_MP_TAC NONOVERLAPPING_CHUNKS THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
      [`a:int64`; `k:num`; `n:num`; `c:int64`; `j:num`; `n':num`] o
      check (fun th -> is_forall(concl th) &&
                       length(fst(strip_forall(concl th))) = 6)) THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN
    DISCH_THEN(DISJ_CASES_THEN2 (CONJUNCTS_THEN2 SUBST_ALL_TAC (K ALL_TAC))
      ASSUME_TAC) THEN
    ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A chunk that nano_alloc hands out is 8-aligned, lies in the sbrk region   *)
(* and is disjoint from the allocated chunks.                                *)
(* ------------------------------------------------------------------------- *)

let NANO_ALLOC_NEW_CHUNK = prove
 (`!sregions start limit brk_repr free_list sbrk_start fl al ss b s n
    p fl' al' ss' b'.
        sbrk_model sregions start limit brk_repr /\
        nano_repr free_list sbrk_start start brk_repr (fl,al,ss,b) s /\
        nano_alloc limit (fl,al,ss,b) n = (p,(fl',al',ss',b'))
        ==> p = word 0 /\ al' = al \/
            ?a k. p = word_add a (word 8) /\ al' = CONS (a,k,n) al /\
                  n + 8 <= k /\ 8 divides val a /\
                  val start <= val a /\ val a + k <= val limit /\
                  (!c j n'. MEM (c,j,n') al
                            ==> val a + k <= val c \/ val c + j <= val a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[sbrk_model; nano_repr] THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(start:int64) <= val(b:int64) /\ val b <= val(limit:int64)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NANO_INV_MEM) THEN
  MP_TAC(ISPECL
   [`limit:int64`; `fl:(int64#num)list`; `al:(int64#num#num)list`; `ss:int64`;
    `b:int64`; `n:num`; `p:int64`; `fl':(int64#num)list`;
    `al':(int64#num#num)list`; `ss':int64`; `b':int64`] NANO_ALLOC_CASES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(q ==> r) ==> (p \/ q ==> p \/ r)`) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int64`
   (X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`a:int64`; `k:num`] THEN ASM_REWRITE_TAC[] THENL
   [(*** First fit: the chunk is part of a free chunk ***)

    MEM_FACTS_TAC `MEM (a:int64,m:num) fl` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`c:int64`; `j:num`; `n':num`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
      [`c:int64`; `j:num`; `n':num`; `a:int64`; `m:num`] o
      check (fun th -> is_forall(concl th) &&
                       length(fst(strip_forall(concl th))) = 5)) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;

    (*** Fresh memory from sbrk, above every chunk ***)

    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`c:int64`; `j:num`; `n':num`] THEN DISCH_TAC THEN
    MEM_FACTS_TAC `MEM (c:int64,j:num,n':num) al` THEN ASM_ARITH_TAC;

    (*** The last free chunk, which ends at the break, grown ***)

    MEM_FACTS_TAC `MEM (a:int64,m:num) fl` THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`c:int64`; `j:num`; `n':num`] THEN DISCH_TAC THEN
    MEM_FACTS_TAC `MEM (c:int64,j:num,n':num) al` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
      [`c:int64`; `j:num`; `n':num`; `a:int64`; `m:num`] o
      check (fun th -> is_forall(concl th) &&
                       length(fst(strip_forall(concl th))) = 5)) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* free removes exactly the block it is given, since live blocks are not at  *)
(* 0 and have distinct addresses.                                            *)
(* ------------------------------------------------------------------------- *)

let NANO_FREE_LIVE = prove
 (`!sregions start limit brk_repr free_list sbrk_start fl al ss b s p.
        sbrk_model sregions start limit brk_repr /\
        nano_repr free_list sbrk_start start brk_repr (fl,al,ss,b) s /\
        (p = word 0 \/ ?n. MEM (p,n) (nano_live (fl,al,ss,b)))
        ==> nano_live (nano_free (fl,al,ss,b) p) =
            FILTER (\(q,n). ~(q = p)) (nano_live (fl,al,ss,b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`free_list:int64`; `sbrk_start:int64`; `word 0:int64`;
    `sregions:(int64#num)list`; `start:int64`; `limit:int64`;
    `brk_repr:int64->armstate->bool`; `fl:(int64#num)list`;
    `al:(int64#num#num)list`; `ss:int64`; `b:int64`; `s:armstate`]
    NANO_LIVE_WELLFORMED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THENL
   [ASM_REWRITE_TAC[nano_free] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC FILTER_EQ_SELF THEN
    FIRST_X_ASSUM(MP_TAC o check (is_comb o concl)) THEN
    MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(p:int64 = word 0) /\
    MEM (word_sub p (word 8)) (MAP FST (al:(int64#num#num)list))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `MEM (p:int64,n:num) (nano_live (fl,al,ss,b))` THEN
    FIRST_X_ASSUM(MP_TAC o check (is_comb o concl)) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN
    DISCH_THEN(fun th -> DISCH_THEN(fun mth ->
      MP_TAC(MATCH_MP th mth) THEN MP_TAC mth)) THEN
    REWRITE_TAC[nano_live; MEM_MAP; EXISTS_PAIR_THM; PAIR_EQ] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`p1:int64`; `p1':num`; `p2:num`] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[nano_free] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[nano_live; FILTER_MAP] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; o_THM] THEN
  REWRITE_TAC[WORD_RULE
   `word_add (c:int64) (word 8) = p <=> c = word_sub p (word 8)`]);;

(* ------------------------------------------------------------------------- *)
(* The main theorem: for an sbrk that satisfies sbrk_model and globals       *)
(* outside the sbrk region, newlib-nano's model satisfies allocator_model    *)
(* with alignment 8.                                                         *)
(* ------------------------------------------------------------------------- *)

let NANO_ALLOCATOR_MODEL = prove
 (`!free_list sbrk_start errno sregions start limit brk_repr.
        sbrk_model sregions start limit brk_repr /\
        nonoverlapping (free_list,8) (start,val limit - val start) /\
        nonoverlapping (sbrk_start,8) (start,val limit - val start)
        ==> allocator_model
             (nano_regions free_list sbrk_start errno sregions start limit) 8
             (nano_repr free_list sbrk_start start brk_repr) nano_live
             (nano_alloc limit) nano_free`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[allocator_model; FORALL_PAIR_THM] THEN REPEAT CONJ_TAC THENL
   [(*** Well-formedness ***)

    MAP_EVERY X_GEN_TAC
     [`fl:(int64#num)list`; `al:(int64#num#num)list`; `ss:int64`; `b:int64`;
      `s:armstate`] THEN
    DISCH_TAC THEN MATCH_MP_TAC NANO_LIVE_WELLFORMED THEN
    MAP_EVERY EXISTS_TAC [`brk_repr:int64->armstate->bool`; `s:armstate`] THEN
    ASM_REWRITE_TAC[];

    (*** The frame property ***)

    MAP_EVERY X_GEN_TAC
     [`fl:(int64#num)list`; `al:(int64#num#num)list`; `ss:int64`; `b:int64`;
      `s:armstate`; `s':armstate`] THEN
    STRIP_TAC THEN MATCH_MP_TAC NANO_REPR_FRAME THEN
    MAP_EVERY EXISTS_TAC
     [`errno:int64`; `sregions:(int64#num)list`; `limit:int64`;
      `s:armstate`] THEN
    ASM_REWRITE_TAC[];

    (*** Successful alloc ***)

    MAP_EVERY X_GEN_TAC
     [`fl:(int64#num)list`; `al:(int64#num#num)list`; `ss:int64`; `b:int64`;
      `s:armstate`; `n:num`; `p:int64`; `fl':(int64#num)list`;
      `al':(int64#num#num)list`; `ss':int64`; `b':int64`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`sregions:(int64#num)list`; `start:int64`; `limit:int64`;
      `brk_repr:int64->armstate->bool`; `free_list:int64`; `sbrk_start:int64`;
      `fl:(int64#num)list`; `al:(int64#num#num)list`; `ss:int64`; `b:int64`;
      `s:armstate`; `n:num`; `p:int64`; `fl':(int64#num)list`;
      `al':(int64#num#num)list`; `ss':int64`; `b':int64`]
     NANO_ALLOC_NEW_CHUNK) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:int64` (X_CHOOSE_THEN `k:num`
      STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[nano_live; MAP] THEN
    MP_TAC(ISPEC `limit:int64` VAL_BOUND_64) THEN DISCH_TAC THEN
    SUBGOAL_THEN `val(word_add a (word 8):int64) = val a + 8` ASSUME_TAC THENL
     [MATCH_MP_TAC VAL_WORD_ADD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC
     `nano_repr free_list sbrk_start start brk_repr (fl,al,ss,b) s` THEN
    REWRITE_TAC[nano_repr] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NANO_INV_MEM) THEN
    SUBGOAL_THEN `val(b:int64) <= val(limit:int64)` ASSUME_TAC THENL
     [ASM_MESON_TAC[sbrk_model]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[aligned; DIMINDEX_64] THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [CONV_TAC(ONCE_DEPTH_CONV NUM_EXP_CONV THENC DIVIDES_CONV);
        ASM_SIMP_TAC[DIVIDES_ADD; DIVIDES_REFL]];
      REWRITE_TAC[nano_regions; APPEND; EX] THEN
      DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN
      MATCH_MP_TAC CONTAINED_CHUNKS THEN ASM_ARITH_TAC;
      REWRITE_TAC[ALL_MAP] THEN
      REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM; o_THM] THEN
      MAP_EVERY X_GEN_TAC [`c:int64`; `j:num`; `n':num`] THEN DISCH_TAC THEN
      MEM_FACTS_TAC `MEM (c:int64,j:num,n':num) al` THEN
      SUBGOAL_THEN `val(word_add c (word 8):int64) = val c + 8` ASSUME_TAC THENL
       [MATCH_MP_TAC VAL_WORD_ADD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
      CONJ_TAC THENL
       [DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
        MATCH_MP_TAC NONOVERLAPPING_CHUNKS THEN ASM_REWRITE_TAC[] THEN
        ASM_ARITH_TAC]];

    (*** Failed alloc: a block handed out would not be at 0 ***)

    MAP_EVERY X_GEN_TAC
     [`fl:(int64#num)list`; `al:(int64#num#num)list`; `ss:int64`; `b:int64`;
      `s:armstate`; `n:num`; `fl':(int64#num)list`; `al':(int64#num#num)list`;
      `ss':int64`; `b':int64`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`sregions:(int64#num)list`; `start:int64`; `limit:int64`;
      `brk_repr:int64->armstate->bool`; `free_list:int64`; `sbrk_start:int64`;
      `fl:(int64#num)list`; `al:(int64#num#num)list`; `ss:int64`; `b:int64`;
      `s:armstate`; `n:num`; `word 0:int64`; `fl':(int64#num)list`;
      `al':(int64#num#num)list`; `ss':int64`; `b':int64`]
     NANO_ALLOC_NEW_CHUNK) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[nano_live] THEN
    UNDISCH_TAC `word 0:int64 = word_add a (word 8)` THEN
    REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0] THEN
    MP_TAC(ISPEC `limit:int64` VAL_BOUND_64) THEN DISCH_TAC THEN
    SUBGOAL_THEN `val(word_add a (word 8):int64) = val a + 8` SUBST1_TAC THENL
     [MATCH_MP_TAC VAL_WORD_ADD_LT THEN ASM_ARITH_TAC; ARITH_TAC];

    (*** free ***)

    MAP_EVERY X_GEN_TAC
     [`fl:(int64#num)list`; `al:(int64#num#num)list`; `ss:int64`; `b:int64`;
      `s:armstate`; `p:int64`] THEN
    DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN MATCH_MP_TAC NANO_FREE_LIVE THEN
    MAP_EVERY EXISTS_TAC
     [`sregions:(int64#num)list`; `start:int64`; `limit:int64`;
      `brk_repr:int64->armstate->bool`; `free_list:int64`; `sbrk_start:int64`;
      `s:armstate`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* nano_alloc and nano_free preserve nano_inv. allocator_model does not ask  *)
(* for this, but the proofs that malloc and free meet their contracts need   *)
(* it to show heap_repr afterwards, so it checks that nano_inv is the right  *)
(* invariant.                                                                *)
(*                                                                           *)
(* For free, NANO_INSERT_ALL says that nano_insert keeps any property of     *)
(* chunks that survives merging two adjacent chunks: alignment, lying in     *)
(* [ss,b), and being disjoint from a given allocated chunk. The order of the *)
(* free list is easier to follow in a strict form, each chunk ending before  *)
(* the next starts, which says both that the list is sorted and that no two  *)
(* chunks are adjacent.                                                      *)
(* ------------------------------------------------------------------------- *)

let NANO_INSERT_ALL = prove
 (`!Q a k l.
        (!c m d j. Q (c,m) /\ Q (d,j) /\ val(c:int64) + m = val(d:int64)
                   ==> Q (c,m + j)) /\
        Q (a,k) /\ ALL Q l
        ==> ALL Q (nano_insert (a,k) l)`,
  let lemma_link = prove
   (`!Q a k l.
        (!c m d j. Q (c,m) /\ Q (d,j) /\ val(c:int64) + m = val(d:int64)
                   ==> Q (c,m + j)) /\
        Q (a,k) /\ ALL Q l
        ==> ALL Q (nano_link (a,k) l)`,
    GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
    REWRITE_TAC[nano_link; ALL] THEN SIMP_TAC[] THEN
    SPEC_TAC(`h:int64#num`,`h:int64#num`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; nano_link] THEN REPEAT STRIP_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[ALL] THEN ASM_MESON_TAC[]) in
  let lemma_place = prove
   (`!Q c m a k l.
        (!c m d j. Q (c,m) /\ Q (d,j) /\ val(c:int64) + m = val(d:int64)
                   ==> Q (c,m + j)) /\
        Q (c,m) /\ Q (a,k) /\ ALL Q l
        ==> ALL Q (nano_place (c,m) (a,k) l)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[nano_place] THEN
    REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[ALL] THEN
    MATCH_MP_TAC lemma_link THEN ASM_MESON_TAC[]) in
  let lemma_after = prove
   (`!Q l c m a k.
        (!c m d j. Q (c,m) /\ Q (d,j) /\ val(c:int64) + m = val(d:int64)
                   ==> Q (c,m + j)) /\
        Q (c,m) /\ Q (a,k) /\ ALL Q l
        ==> ALL Q (nano_insert_after (c,m) (a,k) l)`,
    GEN_TAC THEN LIST_INDUCT_TAC THEN
    REWRITE_TAC[nano_insert_after; ALL] THEN
    ASM_SIMP_TAC[lemma_place; ALL] THEN
    SPEC_TAC(`h:int64#num`,`h:int64#num`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; nano_insert_after] THEN REPEAT STRIP_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[ALL] THEN
    TRY(MATCH_MP_TAC lemma_place THEN ASM_REWRITE_TAC[ALL] THEN NO_TAC) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]) in
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[nano_insert; ALL] THEN SIMP_TAC[] THEN
  SPEC_TAC(`h:int64#num`,`h:int64#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; nano_insert] THEN REPEAT STRIP_TAC THEN
  COND_CASES_TAC THENL
   [MATCH_MP_TAC lemma_link THEN ASM_REWRITE_TAC[ALL];
    MATCH_MP_TAC lemma_after THEN ASM_REWRITE_TAC[]]);;

let NANO_LINK_STRICT = prove
 (`!a k l.
        PAIRWISE (\(c:int64,m:num) (d:int64,j:num). val c + m < val d) l /\
        0 < k /\ ALL (\(c:int64,m). 0 < m /\ val(a:int64) + k <= val c) l
        ==> PAIRWISE (\(c:int64,m:num) (d:int64,j:num). val c + m < val d)
                     (nano_link (a,k) l) /\
            ALL (\(e:int64,z:num). val a <= val e) (nano_link (a,k) l)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[nano_link; PAIRWISE; ALL; LE_REFL] THEN
  SPEC_TAC(`h:int64#num`,`h:int64#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; nano_link] THEN
  MAP_EVERY X_GEN_TAC [`c:int64`; `m:num`] THEN STRIP_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[PAIRWISE; ALL; LE_REFL] THEN
  REPEAT CONJ_TAC THEN
  TRY(FIRST_X_ASSUM(MATCH_MP_TAC o
        MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] ALL_IMP) o
        check (fun th -> rand(concl th) = `t:(int64#num)list` &&
                 can (find_term ((=) `val(c:int64) + m`)) (concl th))) THEN
      REWRITE_TAC[FORALL_PAIR_THM] THEN ASM_ARITH_TAC) THEN
  TRY ASM_ARITH_TAC THEN
  UNDISCH_TAC `ALL (\(c:int64,m). 0 < m /\ val(a:int64) + k <= val c) t` THEN
  MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN ASM_ARITH_TAC);;

let NANO_PLACE_STRICT = prove
 (`!c m a k l.
        PAIRWISE (\(c:int64,m:num) (d:int64,j:num). val c + m < val d)
                 (CONS (c,m) l) /\
        0 < m /\ 0 < k /\ val c <= val a /\
        ALL (\(d:int64,j). 0 < j /\ (val d + j <= val a \/ val a + k <= val d))
            (CONS (c,m) l) /\
        ALL (\(d:int64,j:num). val a < val d) l
        ==> PAIRWISE (\(c:int64,m:num) (d:int64,j:num). val c + m < val d)
                     (nano_place (c,m) (a,k) l) /\
            ALL (\(e:int64,z:num). val c <= val e) (nano_place (c,m) (a,k) l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PAIRWISE; ALL] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM ALL_MEM; FORALL_PAIR_THM]) THEN
  SUBGOAL_THEN
   `!d j. MEM (d,j) (l:(int64#num)list)
          ==> 0 < j /\ val(a:int64) + k <= val(d:int64) /\
              val(c:int64) + m < val d`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MEM_FACTS_TAC `MEM (d:int64,j:num) l` THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[nano_place] THEN COND_CASES_TAC THENL
   [MP_TAC(ISPECL [`c:int64`; `m + k:num`; `l:(int64#num)list`]
      NANO_LINK_STRICT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
      CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      MEM_FACTS_TAC `MEM (p1:int64,p2:num) l` THEN
      ASM_ARITH_TAC;
      SIMP_TAC[]];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[PAIRWISE; ALL; LE_REFL; GSYM ALL_MEM; FORALL_PAIR_THM] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MEM_FACTS_TAC `MEM (p1:int64,p2:num) l` THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:int64`; `k:num`; `l:(int64#num)list`] NANO_LINK_STRICT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MEM_FACTS_TAC `MEM (p1:int64,p2:num) l` THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[PAIRWISE; ALL; LE_REFL] THEN
  CONJ_TAC THEN
  UNDISCH_TAC
   `ALL (\(e:int64,z:num). val(a:int64) <= val e) (nano_link (a,k) l)` THEN
  MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN ASM_ARITH_TAC);;

let NANO_INSERT_AFTER_STRICT = prove
 (`!l c m a k.
        PAIRWISE (\(c:int64,m:num) (d:int64,j:num). val c + m < val d)
                 (CONS (c,m) l) /\
        0 < k /\ val c <= val a /\
        ALL (\(d:int64,j). 0 < j /\ (val d + j <= val a \/ val a + k <= val d))
            (CONS (c,m) l)
        ==> PAIRWISE (\(c:int64,m:num) (d:int64,j:num). val c + m < val d)
                     (nano_insert_after (c,m) (a,k) l) /\
            ALL (\(e:int64,z:num). val c <= val e)
                (nano_insert_after (c,m) (a,k) l)`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[nano_insert_after] THEN STRIP_TAC THEN
    MATCH_MP_TAC NANO_PLACE_STRICT THEN ASM_REWRITE_TAC[ALL] THEN
    UNDISCH_TAC
     `ALL (\(d:int64,j). 0 < j /\
                         (val d + j <= val(a:int64) \/ val a + k <= val d))
          [c:int64,m:num]` THEN
    SIMP_TAC[ALL];
    ALL_TAC] THEN
  SPEC_TAC(`h:int64#num`,`h:int64#num`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`d:int64`; `j:num`] THEN
  MAP_EVERY X_GEN_TAC [`c:int64`; `m:num`; `a:int64`; `k:num`] THEN
  REWRITE_TAC[nano_insert_after] THEN STRIP_TAC THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`d:int64`; `j:num`; `a:int64`; `k:num`]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[PAIRWISE; ALL]) THEN
    ASM_REWRITE_TAC[PAIRWISE; ALL] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[PAIRWISE; ALL; LE_REFL] THEN
    CONJ_TAC THEN
    UNDISCH_TAC
     `ALL (\(e:int64,z:num). val(d:int64) <= val e)
          (nano_insert_after (d,j) (a,k) t)` THEN
    MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC NANO_PLACE_STRICT THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[PAIRWISE; ALL; NOT_LE]) THEN
  ASM_REWRITE_TAC[ALL] THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o check (fun th ->
    is_conj(concl th) &&
    can (find_term (fun t -> try fst(dest_const t) = "PAIRWISE"
                             with Failure _ -> false)) (concl th))) THEN
  MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN ASM_ARITH_TAC);;

let NANO_INSERT_STRICT = prove
 (`!a k l.
        PAIRWISE (\(c:int64,m:num) (d:int64,j:num). val c + m < val d) l /\
        0 < k /\
        ALL (\(d:int64,j). 0 < j /\ (val d + j <= val a \/ val a + k <= val d))
            l
        ==> PAIRWISE (\(c:int64,m:num) (d:int64,j:num). val c + m < val d)
                     (nano_insert (a,k) l)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[nano_insert; PAIRWISE; ALL] THEN
  SPEC_TAC(`h:int64#num`,`h:int64#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; nano_insert] THEN
  MAP_EVERY X_GEN_TAC [`c:int64`; `m:num`] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  COND_CASES_TAC THENL
   [MP_TAC(ISPECL [`a:int64`; `k:num`; `CONS (c:int64,m:num) t`]
      NANO_LINK_STRICT) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[PAIRWISE; ALL] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC
     `ALL (\(d:int64,j). 0 < j /\
                         (val d + j <= val(a:int64) \/ val a + k <= val d))
          t` THEN
    UNDISCH_TAC `ALL (\(d:int64,j:num). val(c:int64) + m < val d) t` THEN
    REWRITE_TAC[IMP_IMP; AND_ALL] THEN
    MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN ASM_ARITH_TAC;
    MP_TAC(ISPECL [`t:(int64#num)list`; `c:int64`; `m:num`; `a:int64`; `k:num`]
      NANO_INSERT_AFTER_STRICT) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[PAIRWISE; ALL] THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* nano_inv in the form the preservation proofs use: the free list in the    *)
(* strict form, the facts about single chunks together, and the disjointness *)
(* of free from allocated chunks for members.                                *)
(* ------------------------------------------------------------------------- *)

let NANO_INV_ALT = prove
 (`!start fl al ss b.
        nano_inv start (fl,al,ss,b) <=>
        PAIRWISE (\(c:int64,m:num) (d:int64,j:num). val c + m < val d) fl /\
        ALL (\(a:int64,m). 8 divides val a /\ 8 divides m /\ 16 <= m /\
                           val ss <= val a /\ val a + m <= val b) fl /\
        ALL (\(a:int64,k,n). 8 divides val a /\ 8 divides k /\ 16 <= k /\
                             n + 8 <= k /\ k < 2 EXP 63 /\
                             val ss <= val a /\ val a + k <= val b) al /\
        PAIRWISE (\(a:int64,k:num,n:num) (c:int64,j:num,n':num).
                    val a + k <= val c \/ val c + j <= val a) al /\
        (!a m c k n. MEM (a,m) fl /\ MEM (c,k,n) al
                     ==> val a + m <= val c \/ val c + k <= val a) /\
        (ss = word 0 /\ fl = [] /\ al = [] \/
         ~(ss = word 0) /\ val start <= val ss /\ val ss <= val b)`,
  let is_pairwise tm =
    try fst(dest_const(rator(rator tm))) = "PAIRWISE" with Failure _ -> false in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[nano_inv; PAIRWISE_APPEND; ALL_APPEND; ALL_MAP; PAIRWISE_MAP] THEN
  SUBGOAL_THEN
   `PAIRWISE (\x y. (\(a,m) (c,j). val(a:int64) + m <= val c \/
                                    val c + j <= val a)
                    ((\(a:int64,k:num,n:num). a,k) x)
                    ((\(a:int64,k:num,n:num). a,k) y)) al <=>
    PAIRWISE (\(a:int64,k:num,n:num) (c:int64,j:num,n':num).
                    val a + k <= val c \/ val c + j <= val a) al`
  SUBST1_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x y. MEM x fl /\ MEM y (MAP (\(a:int64,k:num,n:num). a,k) al)
           ==> (\(a,m) (c,j). val(a:int64) + m <= val c \/ val c + j <= val a)
               x y) <=>
    (!a m c k n. MEM (a,m) fl /\ MEM (c,k,n) al
                 ==> val a + m <= val c \/ val c + k <= val a)`
  SUBST1_TAC THENL
   [REWRITE_TAC[MEM_MAP; EXISTS_PAIR_THM; FORALL_PAIR_THM; PAIR_EQ] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM; o_THM] THEN
  MP_TAC(ISPEC `fl:(int64#num)list` SORTED_CHUNKS_STRICT) THEN
  MP_TAC(ISPEC `b:int64` VAL_BOUND_64) THEN
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  REPEAT DISCH_TAC THEN EQ_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN MEM_FACTS_TAC `MEM (p1:int64,p2:num) fl` THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sorted_chunks (fl:(int64#num)list) /\
    (!a m c j. MEM (a,m) fl /\ MEM (c,j) fl
               ==> ~(val(a:int64) + m = val(c:int64)))`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN MEM_FACTS_TAC `MEM (p1:int64,p2:num) fl` THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN MEM_FACTS_TAC `MEM (p1:int64,p2:num) fl` THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  TRY(REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_MESON_TAC[] THEN NO_TAC) THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] PAIRWISE_IMPLIES) o
    check (fun th -> is_pairwise(concl th) &&
                     rand(concl th) = `fl:(int64#num)list`)) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* free keeps the invariant, for any argument: the chunk that goes back is   *)
(* aligned, lies in [ss,b) and misses the free chunks and the other          *)
(* allocated ones.                                                           *)
(* ------------------------------------------------------------------------- *)

let NANO_INV_FREE = prove
 (`!start fl al ss b p.
        nano_inv start (fl,al,ss,b)
        ==> nano_inv start (nano_free (fl,al,ss,b) p)`,
  let is_pairwise tm =
    try fst(dest_const(rator(rator tm))) = "PAIRWISE" with Failure _ -> false in
  REPEAT GEN_TAC THEN REWRITE_TAC[nano_free] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC `a = word_sub p (word 8):int64` THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[GSYM MEM_ASSOC] THEN
  SPEC_TAC(`ASSOC (a:int64) (al:(int64#num#num)list)`,`kn:num#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC [`k:num`; `n0:num`] THEN
  DISCH_TAC THEN REWRITE_TAC[NANO_INV_ALT] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN
   `8 divides val(a:int64) /\ 8 divides k /\ 16 <= k /\ k < 2 EXP 63 /\
    val(ss:int64) <= val a /\ val a + k <= val(b:int64)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `ALL (\(a:int64,k,n). 8 divides val a /\ 8 divides k /\ 16 <= k /\
                           n + 8 <= k /\ k < 2 EXP 63 /\
                           val(ss:int64) <= val a /\
                           val a + k <= val(b:int64)) al` THEN
    REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
    DISCH_THEN(MP_TAC o SPECL [`a:int64`; `k:num`; `n0:num`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(*** The free list stays sorted with no adjacent chunks ***)

    MATCH_MP_TAC NANO_INSERT_STRICT THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`d:int64`; `j:num`] THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [UNDISCH_TAC
       `ALL (\(a:int64,m). 8 divides val a /\ 8 divides m /\ 16 <= m /\
                           val(ss:int64) <= val a /\
                           val a + m <= val(b:int64)) fl` THEN
      REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
      DISCH_THEN(MP_TAC o SPECL [`d:int64`; `j:num`]) THEN
      ASM_REWRITE_TAC[] THEN
      ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o SPECL
        [`d:int64`; `j:num`; `a:int64`; `k:num`; `n0:num`] o
        check (fun th -> is_forall(concl th) &&
                         length(fst(strip_forall(concl th))) = 5)) THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC];

    (*** Alignment, sizes and lying in [ss,b) survive merging ***)

    MATCH_MP_TAC NANO_INSERT_ALL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[DIVIDES_ADD] THEN ASM_ARITH_TAC;

    (*** The other allocated chunks are as they were ***)

    REWRITE_TAC[ALL_FILTER] THEN
    UNDISCH_TAC
     `ALL (\(a:int64,k,n). 8 divides val a /\ 8 divides k /\ 16 <= k /\
                           n + 8 <= k /\ k < 2 EXP 63 /\
                           val(ss:int64) <= val a /\
                           val a + k <= val(b:int64)) al` THEN
    MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN SIMP_TAC[];

    MATCH_MP_TAC PAIRWISE_FILTER THEN ASM_REWRITE_TAC[];

    (*** Disjointness from an allocated chunk also survives merging ***)

    MAP_EVERY X_GEN_TAC [`e:int64`; `z:num`; `c:int64`; `j:num`; `n:num`] THEN
    REWRITE_TAC[MEM_FILTER] THEN CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `16 <= j` ASSUME_TAC THENL
     [UNDISCH_TAC
       `ALL (\(a:int64,k,n). 8 divides val a /\ 8 divides k /\ 16 <= k /\
                             n + 8 <= k /\ k < 2 EXP 63 /\
                             val(ss:int64) <= val a /\
                             val a + k <= val(b:int64)) al` THEN
      REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
      DISCH_THEN(MP_TAC o SPECL [`c:int64`; `j:num`; `n:num`]) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `val(a:int64) + k <= val(c:int64) \/ val c + j <= val a`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o
        SPECL [`(a:int64,k:num,n0:num)`; `(c:int64,j:num,n:num)`] o
        MATCH_MP (REWRITE_RULE[IMP_CONJ] PAIRWISE_MEM) o
        check (fun th -> is_pairwise(concl th) &&
                         rand(concl th) = `al:(int64#num#num)list`)) THEN
      ASM_REWRITE_TAC[PAIR_EQ] THEN CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\(e:int64,z:num). val e + z <= val(c:int64) \/ val c + j <= val e`;
      `a:int64`; `k:num`; `fl:(int64#num)list`] NANO_INSERT_ALL) THEN
    ANTS_TAC THENL
     [CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
        ASM_ARITH_TAC;
        REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
        MAP_EVERY X_GEN_TAC [`d:int64`; `i:num`] THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPECL
          [`d:int64`; `i:num`; `c:int64`; `j:num`; `n:num`] o
          check (fun th -> is_forall(concl th) &&
                           length(fst(strip_forall(concl th))) = 5)) THEN
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
      DISCH_THEN(MP_TAC o SPECL [`e:int64`; `z:num`]) THEN ASM_REWRITE_TAC[]];

    (*** There are still chunks, so sbrk_start stays set ***)

    DISJ2_TAC THEN
    UNDISCH_TAC
     `ss:int64 = word 0 /\ fl:(int64#num)list = [] /\
      al:(int64#num#num)list = [] \/
      ~(ss:int64 = word 0) /\ val(start:int64) <= val ss /\
      val ss <= val(b:int64)` THEN
    ASM_CASES_TAC `al:(int64#num#num)list = []` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `MEM (a:int64,k:num,n0:num) al` THEN ASM_REWRITE_TAC[MEM]]);;

(* ------------------------------------------------------------------------- *)
(* malloc keeps the invariant. When it fails, the lists stay as they were,   *)
(* sbrk_start may be set and the break may move up.                          *)
(* ------------------------------------------------------------------------- *)

let NANO_INV_MONO = prove
 (`!start fl al ss b b'.
        val start <= val b /\ val b <= val b' /\ nano_inv start (fl,al,ss,b)
        ==> nano_inv start (fl,al,(if ss = word 0 then b else ss),b')`,
  let is_all tm =
    try fst(dest_const(rator(rator tm))) = "ALL" with Failure _ -> false in
  REPEAT GEN_TAC THEN REWRITE_TAC[NANO_INV_ALT] THEN
  ASM_CASES_TAC `ss:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[ALL; PAIRWISE; MEM] THEN
    ASM_CASES_TAC `b:int64 = word 0` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_all(concl th) && rand(concl th) = `fl:(int64#num)list`)) THEN
    MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_all(concl th) && rand(concl th) = `al:(int64#num#num)list`)) THEN
    MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* First fit splits the chunk (c,j) into an allocated chunk of k bytes and a *)
(* free remainder, or hands out the whole chunk.                             *)
(* ------------------------------------------------------------------------- *)

let NANO_INV_SPLIT = prove
 (`!start l1 c j l2 al ss b k n.
        nano_inv start (APPEND l1 (CONS (c,j) l2),al,ss,b) /\
        8 divides k /\ 16 <= k /\ n + 8 <= k /\ k < 2 EXP 63 /\ 16 <= j - k
        ==> nano_inv start (APPEND l1 (CONS (word_add c (word k),j - k) l2),
                            CONS (c,k,n) al,ss,b)`,
  let is_eqconj th = let tm = concl th in
    is_conj tm && is_eq(lhand tm) && is_var(lhs(lhand tm)) in
  let forall_n n th = is_forall(concl th) &&
                      length(fst(strip_forall(concl th))) = n in
  REPEAT GEN_TAC THEN REWRITE_TAC[NANO_INV_ALT] THEN
  REWRITE_TAC[PAIRWISE_APPEND; PAIRWISE; ALL_APPEND; ALL; MEM_APPEND; MEM] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(ISPEC `b:int64` VAL_BOUND_64) THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(word_add c (word k):int64) = val c + k` ASSUME_TAC THENL
   [MATCH_MP_TAC VAL_WORD_ADD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [(*** The remainder ends where the chunk did ***)

    UNDISCH_TAC `ALL (\(d:int64,j':num). val(c:int64) + j < val d) l2` THEN
    MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    UNDISCH_TAC `16 <= j - k` THEN ARITH_TAC;
    REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`e:int64`; `z:num`; `d:int64`; `i:num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN ASSUME_TAC)) THENL
     [FIRST_X_ASSUM(CONJUNCTS_THEN SUBST1_TAC) THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`(e:int64,z:num)`; `(c:int64,j:num)`] o
        check (fun th -> forall_n 2 th &&
                 can (find_term ((=) `l1:(int64#num)list`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o SPECL [`(e:int64,z:num)`; `(d:int64,i:num)`] o
        check (fun th -> forall_n 2 th &&
                 can (find_term ((=) `l1:(int64#num)list`)) (concl th))) THEN
      ASM_REWRITE_TAC[]];

    (*** The remainder is a good free chunk ***)

    ASM_SIMP_TAC[DIVIDES_ADD];
    ASM_SIMP_TAC[DIVIDES_SUB];
    ASM_ARITH_TAC;
    ASM_ARITH_TAC;
    ASM_ARITH_TAC;

    (*** The chunk handed out misses the other allocated chunks ***)

    REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`d:int64`; `i:num`; `n':num`] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o
      SPECL [`c:int64`; `j:num`; `d:int64`; `i:num`; `n':num`] o
      check (forall_n 5)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `16 <= j - k` THEN ARITH_TAC;

    (*** Free chunks against allocated ones ***)

    REWRITE_TAC[PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`e:int64`; `z:num`; `d:int64`; `i:num`; `n':num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC)
                               (DISJ_CASES_THEN ASSUME_TAC)) THENL
     [FIRST_X_ASSUM(REPEAT_TCL CONJUNCTS_THEN SUBST_ALL_TAC) THEN
      FIRST_ASSUM(MP_TAC o SPECL [`(e:int64,z:num)`; `(c:int64,j:num)`] o
        check (fun th -> forall_n 2 th &&
                 can (find_term ((=) `l1:(int64#num)list`)) (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN ARITH_TAC;
      FIRST_ASSUM(MP_TAC o
        SPECL [`e:int64`; `z:num`; `d:int64`; `i:num`; `n':num`] o
        check (forall_n 5)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      REPEAT(FIRST_X_ASSUM(REPEAT_TCL CONJUNCTS_THEN SUBST_ALL_TAC o
        check is_eqconj)) THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      FIRST_X_ASSUM(REPEAT_TCL CONJUNCTS_THEN SUBST_ALL_TAC o
        check is_eqconj) THEN
      FIRST_ASSUM(MP_TAC o
        SPECL [`c:int64`; `j:num`; `d:int64`; `i:num`; `n':num`] o
        check (forall_n 5)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `16 <= j - k` THEN ARITH_TAC;
      FIRST_X_ASSUM(REPEAT_TCL CONJUNCTS_THEN SUBST_ALL_TAC o
        check is_eqconj) THEN
      UNDISCH_TAC `ALL (\(d:int64,j':num). val(c:int64) + j < val d) l2` THEN
      REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
      DISCH_THEN(MP_TAC o SPECL [`e:int64`; `z:num`]) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `16 <= j - k` THEN ARITH_TAC;
      FIRST_ASSUM(MP_TAC o
        SPECL [`e:int64`; `z:num`; `d:int64`; `i:num`; `n':num`] o
        check (forall_n 5)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];

    (*** The free list was not empty, so sbrk_start is set ***)

    DISJ2_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_disj(concl th) &&
       can (find_term ((=) `ss:int64`)) (concl th))) THEN
    REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL]]);;

let NANO_INV_TAKE = prove
 (`!start l1 c j l2 al ss b n.
        nano_inv start (APPEND l1 (CONS (c,j) l2),al,ss,b) /\
        n + 8 <= j /\ j < 2 EXP 63
        ==> nano_inv start (APPEND l1 l2,CONS (c,j,n) al,ss,b)`,
  let forall_n n th = is_forall(concl th) &&
                      length(fst(strip_forall(concl th))) = n in
  REPEAT GEN_TAC THEN REWRITE_TAC[NANO_INV_ALT] THEN
  REWRITE_TAC[PAIRWISE_APPEND; PAIRWISE; ALL_APPEND; ALL; MEM_APPEND; MEM] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> forall_n 2 th &&
      can (find_term ((=) `l1:(int64#num)list`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`d:int64`; `i:num`; `n':num`] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o
      SPECL [`c:int64`; `j:num`; `d:int64`; `i:num`; `n':num`] o
      check (forall_n 5)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    REWRITE_TAC[PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`e:int64`; `z:num`; `d:int64`; `i:num`; `n':num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (DISJ_CASES_THEN ASSUME_TAC)
                               (DISJ_CASES_THEN ASSUME_TAC)) THENL
     [FIRST_X_ASSUM(REPEAT_TCL CONJUNCTS_THEN SUBST_ALL_TAC) THEN
      FIRST_ASSUM(MP_TAC o SPECL [`(e:int64,z:num)`; `(c:int64,j:num)`] o
        check (fun th -> forall_n 2 th &&
                 can (find_term ((=) `l1:(int64#num)list`)) (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN ARITH_TAC;
      FIRST_ASSUM(MP_TAC o
        SPECL [`e:int64`; `z:num`; `d:int64`; `i:num`; `n':num`] o
        check (forall_n 5)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      FIRST_X_ASSUM(REPEAT_TCL CONJUNCTS_THEN SUBST_ALL_TAC) THEN
      UNDISCH_TAC `ALL (\(d:int64,j':num). val(c:int64) + j < val d) l2` THEN
      REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
      DISCH_THEN(MP_TAC o SPECL [`e:int64`; `z:num`]) THEN
      ASM_REWRITE_TAC[] THEN
      ARITH_TAC;
      FIRST_ASSUM(MP_TAC o
        SPECL [`e:int64`; `z:num`; `d:int64`; `i:num`; `n':num`] o
        check (forall_n 5)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
    DISJ2_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_disj(concl th) &&
       can (find_term ((=) `ss:int64`)) (concl th))) THEN
    REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL]]);;

(* ------------------------------------------------------------------------- *)
(* A chunk from fresh sbrk memory lies at or above the old break, so it      *)
(* misses every chunk. If sbrk_start was unset it becomes the old break,     *)
(* which is not 0 for an sbrk region that does not start at 0.               *)
(* ------------------------------------------------------------------------- *)

let NANO_INV_FRESH = prove
 (`!start fl al ss b r k n b'.
        ~(start = word 0) /\ val start <= val b /\
        nano_inv start (fl,al,ss,b) /\
        8 divides val r /\ val b <= val r /\ val r + k <= val b' /\
        8 divides k /\ 16 <= k /\ n + 8 <= k /\ k < 2 EXP 63
        ==> nano_inv start
             (fl,CONS (r,k,n) al,(if ss = word 0 then b else ss),b')`,
  let is_all tm =
    try fst(dest_const(rator(rator tm))) = "ALL" with Failure _ -> false in
  let forall_n n th = is_forall(concl th) &&
                      length(fst(strip_forall(concl th))) = n in
  REPEAT GEN_TAC THEN REWRITE_TAC[NANO_INV_ALT] THEN
  ASM_CASES_TAC `ss:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[PAIRWISE; ALL; MEM; NOT_CONS_NIL] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THENL
   [REWRITE_TAC[GSYM VAL_EQ_0] THEN
    UNDISCH_TAC `~(start:int64 = word 0)` THEN REWRITE_TAC[GSYM VAL_EQ_0] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_all(concl th) && rand(concl th) = `fl:(int64#num)list`)) THEN
    MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ASM_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_all(concl th) && rand(concl th) = `al:(int64#num#num)list`)) THEN
    MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_all(concl th) && rand(concl th) = `al:(int64#num#num)list`)) THEN
    MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    REPEAT STRIP_TAC THEN ASM_ARITH_TAC;
    REWRITE_TAC[PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`e:int64`; `z:num`; `d:int64`; `i:num`; `n':num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN ASSUME_TAC)) THENL
     [FIRST_X_ASSUM(REPEAT_TCL CONJUNCTS_THEN SUBST_ALL_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_all(concl th) && rand(concl th) = `fl:(int64#num)list`)) THEN
      REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
      DISCH_THEN(MP_TAC o SPECL [`e:int64`; `z:num`]) THEN
      ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC;
      FIRST_ASSUM(MP_TAC o
        SPECL [`e:int64`; `z:num`; `d:int64`; `i:num`; `n':num`] o
        check (forall_n 5)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
    ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The last free chunk (a,m), which ends at the break, grown to k bytes by   *)
(* sbrk and handed out. The allocated chunks end at or below the break, so   *)
(* they lie before it.                                                       *)
(* ------------------------------------------------------------------------- *)

let NANO_INV_GROW = prove
 (`!start l a m al ss b k n b'.
        nano_inv start (APPEND l [a,m],al,ss,b) /\ val a + m = val b /\ m < k /\
        8 divides k /\ n + 8 <= k /\ k < 2 EXP 63 /\ val a + k <= val b'
        ==> nano_inv start (l,CONS (a,k,n) al,ss,b')`,
  let is_all tm =
    try fst(dest_const(rator(rator tm))) = "ALL" with Failure _ -> false in
  let forall_n n th = is_forall(concl th) &&
                      length(fst(strip_forall(concl th))) = n in
  REPEAT GEN_TAC THEN REWRITE_TAC[NANO_INV_ALT] THEN
  REWRITE_TAC[PAIRWISE_APPEND; PAIRWISE; ALL_APPEND; ALL; MEM_APPEND; MEM] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN
   `~(ss:int64 = word 0) /\ val(start:int64) <= val ss /\
    val ss <= val(b:int64)`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_disj(concl th) &&
      can (find_term ((=) `ss:int64`)) (concl th))) THEN
    REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[NOT_CONS_NIL] THEN REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_all(concl th) && rand(concl th) = `l:(int64#num)list`)) THEN
    MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ASM_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_all(concl th) && rand(concl th) = `al:(int64#num#num)list`)) THEN
    MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`d:int64`; `i:num`; `n':num`] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o
      SPECL [`a:int64`; `m:num`; `d:int64`; `i:num`; `n':num`] o
      check (forall_n 5)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_all(concl th) && rand(concl th) = `al:(int64#num#num)list`)) THEN
    REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
    DISCH_THEN(MP_TAC o SPECL [`d:int64`; `i:num`; `n':num`]) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    REWRITE_TAC[PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`e:int64`; `z:num`; `d:int64`; `i:num`; `n':num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN ASSUME_TAC)) THENL
     [FIRST_X_ASSUM(REPEAT_TCL CONJUNCTS_THEN SUBST_ALL_TAC) THEN
      FIRST_ASSUM(MP_TAC o SPECL [`(e:int64,z:num)`; `(a:int64,m:num)`] o
        check (fun th -> forall_n 2 th &&
                 can (find_term ((=) `l:(int64#num)list`)) (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN ARITH_TAC;
      FIRST_ASSUM(MP_TAC o
        SPECL [`e:int64`; `z:num`; `d:int64`; `i:num`; `n':num`] o
        check (forall_n 5)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
    ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* malloc keeps the invariant, for an sbrk region that does not start at 0,  *)
(* and the break stays in the sbrk region.                                   *)
(* ------------------------------------------------------------------------- *)

let NANO_INV_ALLOC = prove
 (`!start limit fl al ss b n p fl' al' ss' b'.
        ~(start = word 0) /\ val start <= val b /\ val b <= val limit /\
        nano_inv start (fl,al,ss,b) /\
        nano_alloc limit (fl,al,ss,b) n = (p,(fl',al',ss',b'))
        ==> nano_inv start (fl',al',ss',b') /\
            val b <= val b' /\ val b' <= val limit`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  REWRITE_TAC[nano_alloc] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC `k = MAX (8 * (n + 7) DIV 8 + 8) 16` THEN
  SUBGOAL_THEN `n + 8 <= k /\ 16 <= k /\ 8 divides k` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN REPEAT CONJ_TAC THENL
     [MP_TAC(SPECL [`n + 7`; `8`] DIVISION) THEN ARITH_TAC;
      ARITH_TAC;
      REWRITE_TAC[MAX] THEN COND_CASES_TAC THENL
       [CONV_TAC DIVIDES_CONV;
        MATCH_MP_TAC DIVIDES_ADD THEN REWRITE_TAC[DIVIDES_REFL] THEN
        MATCH_MP_TAC DIVIDES_RMUL THEN REWRITE_TAC[DIVIDES_REFL]]];
    ALL_TAC] THEN

  (*** The request is too big ***)

  COND_CASES_TAC THENL
   [REWRITE_TAC[PAIR_EQ] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) THEN
    ASM_REWRITE_TAC[LE_REFL];
    ALL_TAC] THEN

  (*** First fit ***)

  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP EX_SPLIT_FIRST) THEN
    REWRITE_TAC[EXISTS_PAIR_THM] THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`l1:(int64#num)list`; `c:int64`; `j:num`; `l2:(int64#num)list`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC
     (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `ALL (\y. ~(\(a:int64,m). k <= m) y) l1 ==> ALL (\(c:int64,j). j < k) l1`
    (fun th -> DISCH_THEN(ASSUME_TAC o MATCH_MP th)) THENL
     [MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM; NOT_LE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[NANO_FIT_SPLIT] THEN COND_CASES_TAC THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) THEN
    REWRITE_TAC[LE_REFL] THEN ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC NANO_INV_SPLIT THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(2 EXP 31 <= k)` THEN ARITH_TAC;
      MATCH_MP_TAC NANO_INV_TAKE THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(2 EXP 31 <= k)` THEN UNDISCH_TAC `~(16 <= j - k)` THEN
      UNDISCH_TAC `n + 8 <= k` THEN UNDISCH_TAC `k <= j` THEN ARITH_TAC];
    ALL_TAC] THEN

  (*** Fresh memory from sbrk_aligned ***)

  SUBGOAL_THEN
   `?r ss1 b1. nano_sbrk_aligned limit (ss,b) (word k) = (r,ss1,b1)`
  (REPEAT_TCL CHOOSE_THEN (fun th ->
     MP_TAC(MATCH_MP NANO_SBRK_ALIGNED th) THEN REWRITE_TAC[th])) THENL
   [MESON_TAC[PAIR]; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN `val(word k:int64) = k` SUBST1_TAC THENL
   [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `r = word_neg(word 1):int64` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[PAIR_EQ] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NANO_INV_FRESH THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(2 EXP 31 <= k)` THEN ARITH_TAC] THEN

  (*** sbrk_aligned failed, and the last free chunk may end at the break ***)

  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC
   `~(fl:(int64#num)list = []) /\
    word_add (FST (LAST fl)) (word (SND (LAST fl))) = b1` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[PAIR_EQ] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NANO_INV_MONO THEN
    ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MP_TAC(ISPEC `fl:(int64#num)list` APPEND_BUTLAST_LAST) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`LAST fl:int64#num`,`x:int64#num`) THEN
  SPEC_TAC(`BUTLAST fl:(int64#num)list`,`l0:(int64#num)list`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`l0:(int64#num)list`; `a:int64`; `m:num`] THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `MEM (a:int64,m:num) (APPEND l0 [a,m])` ASSUME_TAC THENL
   [REWRITE_TAC[MEM_APPEND; MEM]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP NANO_INV_MEM o
    check (fun th -> can (term_match [] `nano_inv s h`) (concl th))) THEN
  DISCH_THEN(MP_TAC o SPECL [`a:int64`; `m:num`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `m < k` ASSUME_TAC THENL
   [UNDISCH_TAC `~EX (\(a:int64,m). k <= m) (APPEND l0 [a,m])` THEN
    REWRITE_TAC[GSYM EX_MEM; NOT_EXISTS_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `(a:int64,m:num)`) THEN ASM_REWRITE_TAC[NOT_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ss:int64 = word 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `nano_inv start (APPEND l0 [a:int64,m:num],al,ss,b)` THEN
    REWRITE_TAC[nano_inv; APPEND_EQ_NIL; NOT_CONS_NIL] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(b1:int64) = val(a:int64) + m` ASSUME_TAC THENL
   [EXPAND_TAC "b1" THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC MOD_DOWN_CONV THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `b:int64` VAL_BOUND_64) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `?r2 ss2 b2. nano_sbrk_aligned limit (ss,b1) (word(k - m)) = (r2,ss2,b2)`
  (REPEAT_TCL CHOOSE_THEN (fun th ->
     MP_TAC(MATCH_MP NANO_SBRK_ALIGNED th) THEN REWRITE_TAC[th])) THENL
   [MESON_TAC[PAIR]; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN `val(word(k - m):int64) = k - m` SUBST1_TAC THENL
   [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o
    check (fun th -> concl th = `ss2:int64 = ss`)) THEN
  ASM_CASES_TAC `r2 = word_neg(word 1):int64` THEN ASM_REWRITE_TAC[PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) THENL
   [MP_TAC(ISPECL [`start:int64`; `APPEND l0 [a:int64,m:num]`;
                   `al:(int64#num#num)list`; `ss:int64`; `b:int64`; `b2:int64`]
                  NANO_INV_MONO) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN ASM_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NANO_INV_GROW THEN
      MAP_EVERY EXISTS_TAC [`m:num`; `b:int64`] THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN ASM_ARITH_TAC;
      ASM_ARITH_TAC]]);;
