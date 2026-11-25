(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(******************************************************************************
  Prove properties of two small programs on a linked list in memory, using
  the list segments of common/listseg.ml: a loop that walks the list, and a
  routine that writes to it.
******************************************************************************)

needs "arm/proofs/base.ml";;
needs "common/listseg.ml";;

(* The following program has two routines. Each node of a list holds a
   64-bit word followed by the pointer to the next node.

   length: return the number of nodes of the NULL-terminated list at x0
   0:   aa1f03e1        mov     x1, xzr
   4:   b4000080        cbz     x0, 14 <done>
   8:   f9400400        ldr     x0, [x0, #8]       // loop:
   c:   91000421        add     x1, x1, #0x1
  10:   b5ffffc0        cbnz    x0, 8 <loop>
  14:   aa0103e0        mov     x0, x1             // done:
  18:   d65f03c0        ret

   push: link the node at x1 in front of the list whose head pointer is at x0
  1c:   f9400002        ldr     x2, [x0]
  20:   f9000422        str     x2, [x1, #8]
  24:   f9000001        str     x1, [x0]
  28:   d65f03c0        ret
*)
let linked_list_mc = new_definition `linked_list_mc = [
  word 0xe1; word 0x03; word 0x1f; word 0xaa; // mov     x1, xzr
  word 0x80; word 0x00; word 0x00; word 0xb4; // cbz     x0, 14 <done>
  word 0x00; word 0x04; word 0x40; word 0xf9; // ldr     x0, [x0, #8]
  word 0x21; word 0x04; word 0x00; word 0x91; // add     x1, x1, #0x1
  word 0xc0; word 0xff; word 0xff; word 0xb5; // cbnz    x0, 8 <loop>
  word 0xe0; word 0x03; word 0x01; word 0xaa; // mov     x0, x1
  word 0xc0; word 0x03; word 0x5f; word 0xd6; // ret
  word 0x02; word 0x00; word 0x40; word 0xf9; // ldr     x2, [x0]
  word 0x22; word 0x04; word 0x00; word 0xf9; // str     x2, [x1, #8]
  word 0x01; word 0x00; word 0x00; word 0xf9; // str     x1, [x0]
  word 0xc0; word 0x03; word 0x5f; word 0xd6  // ret
]:((8)word)list`;;

let EXEC = ARM_MK_EXEC_RULE linked_list_mc;;

(* listseg (read memory s) p (word 0) l says that following the next
   pointers from p visits the nodes listed in l, as (address,size) pairs,
   and ends at NULL. The routine at pc returns the length of l. *)
let linked_list_length_SPEC = prove(
  `forall p l pc returnaddress.
  ensures arm
    // Precondition
    (\s. aligned_bytes_loaded s (word pc) linked_list_mc /\
         read PC s = word pc /\
         read X30 s = returnaddress /\
         read X0 s = p /\
         listseg (read memory s) p (word 0) l)
    // Postcondition
    (\s. read PC s = returnaddress /\
         read X0 s = word (LENGTH l))
    // The loads raise memory events and the branches raise branch events.
    (MAYCHANGE [PC; X0; X1] ,, MAYCHANGE [events])`,

  REPEAT GEN_TAC THEN ASM_CASES_TAC `l:(int64#num)list = []` THENL
   [(* An empty list starts at NULL, so cbz jumps straight to the end. *)
    ASM_REWRITE_TAC[LISTSEG_NIL; LENGTH] THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
      check (fun th -> rand(concl th) = `p:int64`)) THEN
    ARM_STEPS_TAC EXEC (1--4) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN

  (* The loop runs once per node. At the start of iteration i, x0 holds
     listseg_ptr l (word 0) i, the address of node i, and x1 holds i. The
     list itself is unchanged, because the loop does not write memory. *)
  ENSURES_WHILE_UP_TAC `LENGTH(l:(int64#num)list)` `pc + 8` `pc + 16`
   `\i s. read X30 s = returnaddress /\
          read X0 s = listseg_ptr l (word 0) i /\
          read X1 s = word i /\
          listseg (read memory s) p (word 0) l` THEN
  REPEAT CONJ_TAC THENL
   [(* The number of iterations is not zero. *)
    ASM_REWRITE_TAC[LENGTH_EQ_NIL];

    (* Entrance to the loop: p is node 0 and is not NULL. *)
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM(fun th ->
      ASSUME_TAC(SYM(MATCH_MP LISTSEG_HEAD th)) THEN
      MP_TAC(MATCH_MP LISTSEG_NULL_EQ_NIL th)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ARM_STEPS_TAC EXEC (1--2) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[VAL_EQ_0];

    (* The loop body. LISTSEG_STEP_TAC adds the memory reads of node i,
       so that loading its next pointer gives listseg_ptr l (word 0) (i+1). *)
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN LISTSEG_STEP_TAC `i:num` THEN
    ARM_STEPS_TAC EXEC (1--2) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC WORD_RULE;

    (* The backedge is taken while i < LENGTH l, since node i is not NULL. *)
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN LISTSEG_STEP_TAC `i:num` THEN
    ARM_STEPS_TAC EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[VAL_EQ_0];

    (* After LENGTH l iterations x0 is NULL, so the loop exits. *)
    SIMP_TAC[LISTSEG_PTR_LENGTH; LE_REFL] THEN
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC EXEC (1--3) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;

(* The routine at pc + 28 adds the node x, whose first word already holds
   the size k, in front of the list l whose head pointer h is stored at hp.
   The two stores must miss the code and the nodes of l. *)
let linked_list_push_SPEC = prove(
  `forall hp x h k l pc returnaddress.
  ~(x = word 0) /\
  nonoverlapping (hp,8) (x,16) /\
  (forall a n. MEM (a,n) l
               ==> nonoverlapping (a,16) (x,16) /\
                   nonoverlapping (a,16) (hp,8)) /\
  nonoverlapping (word pc,44) (hp,8) /\
  nonoverlapping (word pc,44) (x,16)
  ==> ensures arm
    // Precondition
    (\s. aligned_bytes_loaded s (word pc) linked_list_mc /\
         read PC s = word (pc + 28) /\
         read X30 s = returnaddress /\
         read X0 s = hp /\
         read X1 s = x /\
         read (memory :> bytes64 hp) s = h /\
         val(read (memory :> bytes64 x) s) = k /\
         listseg (read memory s) h (word 0) l)
    // Postcondition
    (\s. read PC s = returnaddress /\
         read (memory :> bytes64 hp) s = x /\
         listseg (read memory s) x (word 0) (CONS (x,k) l))
    // Registers and memory locations that may change
    (MAYCHANGE [PC; X2] ,,
     MAYCHANGE [memory :> bytes64 (word_add x (word 8));
                memory :> bytes64 hp] ,,
     MAYCHANGE [events])`,

  REPEAT GEN_TAC THEN STRIP_TAC THEN

  (* The stores drop the listseg assumption during simulation. So split the
     specification into the part about the written words, which simulation
     proves, and the old list l, which ENSURES_FRAME_INVARIANT carries
     through the frame. The new list is then rebuilt from both parts. *)
  MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN
  EXISTS_TAC
   `\s. (aligned_bytes_loaded s (word pc) linked_list_mc /\
         read PC s = word (pc + 28) /\
         read X30 s = returnaddress /\
         read X0 s = hp /\ read X1 s = x /\
         read (memory :> bytes64 hp) s = h /\
         val(read (memory :> bytes64 x) s) = k) /\
        listseg (read memory s) h (word 0) l` THEN
  EXISTS_TAC
   `\s. (read PC s = returnaddress /\
         read (memory :> bytes64 hp) s = x /\
         read (memory :> bytes64 (word_add x (word 8))) s = h /\
         val(read (memory :> bytes64 x) s) = k) /\
        listseg (read memory s) h (word 0) l` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[] THEN MESON_TAC[];
    REWRITE_TAC[LISTSEG_CONS; READ_COMPONENT_COMPOSE] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN

  (* LISTSEG_FRAME_TAC shows that the frame misses the nodes of l. *)
  MATCH_MP_TAC ENSURES_FRAME_INVARIANT THEN CONJ_TAC THENL
   [REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN LISTSEG_FRAME_TAC;
    ALL_TAC] THEN

  ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC EXEC (1--4) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
