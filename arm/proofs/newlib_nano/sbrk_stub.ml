(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The bare-metal _sbrk_r and __errno_location of newlib_nano/stub, which    *)
(* newlib-nano's malloc calls in its standalone build, meet sbrk_contract    *)
(* and errno_location_contract of utils/alloc_contract.ml.                   *)
(*                                                                           *)
(* The code is read from the relocatable object file, so it depends on the   *)
(* addresses that the linker gives to the symbols: pc for the code, with     *)
(* _sbrk_r at pc and __errno_location at pc + 48, sbrk_break for the         *)
(* variable __sbrk_break that holds the break, heap_limit for __heap_limit,  *)
(* the end of the heap, and errno_value for the variable __errno_value that  *)
(* serves as errno. The heap starts at heap_start, the address of            *)
(* __heap_start, where the data of the object file starts the break. The     *)
(* theorems hold for any addresses with the code 4-byte aligned and each ADR *)
(* within range of its target (see utils/adr.ml), and SBRK_STUB_CORRECT for  *)
(* any heap [heap_start,heap_limit) below 2^64 that does not contain the     *)
(* break.                                                                    *)
(*                                                                           *)
(* SBRK_STUB_CORRECT says that the break, kept in the 8 bytes at sbrk_break, *)
(* is a model of sbrk in the sense of sbrk_model, with                       *)
(* sbrk_stub_brk_repr as its refinement predicate, and that _sbrk_r meets    *)
(* sbrk_contract for it with any stack window, since it does not use the     *)
(* stack. ERRNO_STUB_CORRECT says that __errno_location meets                *)
(* errno_location_contract. In both contracts the region of code and         *)
(* constant data is the whole code of the object file, the 56 bytes at pc.   *)
(* ========================================================================= *)

needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/utils/adr.ml";;

(* ------------------------------------------------------------------------- *)
(* The code, from the object file that newlib_nano/stub/build.sh assembles.  *)
(* ------------------------------------------------------------------------- *)

(**** print_literal_relocs_from_elf "arm/newlib_nano/stub/sbrk_stub.o";;
 ****)

let sbrk_stub_mc,_ =
  define_assert_relocs_from_elf
    ~map_symbol_name:(function
      | "__sbrk_break" -> "sbrk_break"
      | "__heap_limit" -> "heap_limit"
      | "__errno_value" -> "errno_value"
      | s -> failwith ("unknown symbol: " ^ s))
    "sbrk_stub_mc"
    "arm/newlib_nano/stub/sbrk_stub.o"
(fun w BL ADR ADRP ADD_rri64 LDR_Q_rri -> [

(*** _sbrk_r ***)

  ADR (mk_var("sbrk_break",`:num`),0,0,3);
  w 0xaa0003e1;         (* arm_MOV X1 X0 *)
  ADR (mk_var("heap_limit",`:num`),0,8,2);
  w 0xf9400060;         (* arm_LDR X0 X3 (Immediate_Offset (word 0)) *)
  w 0xcb000042;         (* arm_SUB X2 X2 X0 *)
  w 0xeb01005f;         (* arm_CMP X2 X1 *)
  w 0x54000083;         (* arm_BCC (word 16) *)
  w 0x8b010001;         (* arm_ADD X1 X0 X1 *)
  w 0xf9000061;         (* arm_STR X1 X3 (Immediate_Offset (word 0)) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0x92800000;         (* arm_MOVN X0 (word 0) 0 *)
  w 0xd65f03c0;         (* arm_RET X30 *)

(*** __errno_location ***)

  ADR (mk_var("errno_value",`:num`),0,48,0);
  w 0xd65f03c0          (* arm_RET X30 *)
]);;

let SBRK_STUB_EXEC = ARM_MK_EXEC_RULE sbrk_stub_mc;;

(* ------------------------------------------------------------------------- *)
(* What the two functions do. _sbrk_r(incr) reads the break b, and if incr   *)
(* is at most the room heap_limit - b it moves the break to b + incr and     *)
(* returns b, and otherwise returns -1. __errno_location returns             *)
(* errno_value.                                                              *)
(* ------------------------------------------------------------------------- *)

let SBRK_STUB_SBRK_R = prove
 (`!pc sbrk_break heap_limit errno_value incr b returnaddress.
        adr_within_bounds (word sbrk_break) (word pc) /\
        adr_within_bounds (word heap_limit) (word(pc + 8)) /\
        nonoverlapping (word pc:int64,56) (word sbrk_break,8)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    (sbrk_stub_mc pc sbrk_break heap_limit errno_value) /\
                  read PC s = word pc /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [incr] s /\
                  read (memory :> bytes64 (word sbrk_break)) s = b)
             (\s. read PC s = returnaddress /\
                  (if val incr <= val(word_sub (word heap_limit) b:int64)
                   then C_RETURN s = b /\
                        read (memory :> bytes64 (word sbrk_break)) s =
                        word_add b incr
                   else C_RETURN s = word_neg(word 1) /\
                        read (memory :> bytes64 (word sbrk_break)) s = b))
             (MAYCHANGE [PC; X0; X1; X2; X3] ,, MAYCHANGE SOME_FLAGS ,,
              MAYCHANGE [events] ,,
              MAYCHANGE [memory :> bytes(word sbrk_break,8)])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS] THEN
  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC SBRK_STUB_EXEC (1--3) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o MATCH_MP ADR_FOLD)) THEN
  ARM_STEPS_TAC SBRK_STUB_EXEC (4--7) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_cond o rand o concl)) THEN
  REWRITE_TAC[GSYM NOT_LE] THEN
  ASM_CASES_TAC
   `val(incr:int64) <= val(word_sub (word heap_limit) b:int64)` THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THENL
   [ARM_STEPS_TAC SBRK_STUB_EXEC (8--10);
    ARM_STEPS_TAC SBRK_STUB_EXEC (11--12)] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC WORD_REDUCE_CONV);;

let SBRK_STUB_ERRNO_LOCATION = prove
 (`!pc sbrk_break heap_limit errno_value returnaddress.
        adr_within_bounds (word errno_value) (word(pc + 48))
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    (sbrk_stub_mc pc sbrk_break heap_limit errno_value) /\
                  read PC s = word(pc + 48) /\
                  read X30 s = returnaddress)
             (\s. read PC s = returnaddress /\
                  C_RETURN s = word errno_value)
             (MAYCHANGE [PC; X0] ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[C_RETURN] THEN
  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC SBRK_STUB_EXEC [1] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o MATCH_MP ADR_FOLD) THEN
  ARM_STEPS_TAC SBRK_STUB_EXEC [2] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The contracts give the code region by its contents, which with the        *)
(* alignment of the code is what the simulation needs.                       *)
(* ------------------------------------------------------------------------- *)

let SBRK_STUB_LOADED = prove
 (`!s pc sbrk_break heap_limit errno_value.
        4 divides pc /\
        read (memory :> bytes(word pc,56)) s =
        num_of_bytelist(sbrk_stub_mc pc sbrk_break heap_limit errno_value)
        ==> aligned_bytes_loaded s (word pc)
              (sbrk_stub_mc pc sbrk_break heap_limit errno_value)`,
  REWRITE_TAC[aligned_bytes_loaded_word; bytes_loaded;
              READ_BYTELIST_EQ_BYTES; fst SBRK_STUB_EXEC] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The refinement predicate for the break: the 8 bytes at sbrk_break hold    *)
(* it, and it is in [heap_start,heap_limit].                                 *)
(* ------------------------------------------------------------------------- *)

let sbrk_stub_brk_repr = new_definition
 `sbrk_stub_brk_repr (sbrk_break:int64) (heap_start:int64) (heap_limit:int64)
                     (b:int64) (s:armstate) <=>
    read (memory :> bytes64 sbrk_break) s = b /\
    val heap_start <= val b /\ val b <= val heap_limit`;;

(* ------------------------------------------------------------------------- *)
(* The theorems for the contracts.                                           *)
(* ------------------------------------------------------------------------- *)

let SBRK_STUB_CORRECT = prove
 (`!pc sbrk_break heap_start heap_limit errno_value sk.
        4 divides pc /\
        adr_within_bounds (word sbrk_break) (word pc) /\
        adr_within_bounds (word heap_limit) (word(pc + 8)) /\
        heap_start <= heap_limit /\ heap_limit < 2 EXP 64 /\
        nonoverlapping (word heap_start:int64,heap_limit - heap_start)
                       (word sbrk_break,8)
        ==> sbrk_model [word sbrk_break,8] (word heap_start) (word heap_limit)
              (sbrk_stub_brk_repr (word sbrk_break) (word heap_start)
                                  (word heap_limit)) /\
            sbrk_contract (word pc) (word pc) 56
              (num_of_bytelist
                (sbrk_stub_mc pc sbrk_break heap_limit errno_value))
              sk [word sbrk_break,8] (word heap_limit)
              (sbrk_stub_brk_repr (word sbrk_break) (word heap_start)
                                  (word heap_limit))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [(*** The model: the break depends only on its own 8 bytes ***)

    SUBGOAL_THEN
     `val(word heap_start:int64) = heap_start /\
      val(word heap_limit:int64) = heap_limit`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONJ_TAC THEN
      MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[sbrk_model; sbrk_stub_brk_repr; ALL; EX] THEN
    SIMP_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`b:int64`; `s:armstate`; `s':armstate`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (K ALL_TAC)) ASSUME_TAC) THEN
    SUBGOAL_THEN
     `read (memory :> bytes(word sbrk_break,8)) s' =
      read (memory :> bytes(word sbrk_break,8)) s`
    MP_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[bytes64; READ_COMPONENT_COMPOSE] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]] THEN
    REWRITE_TAC[READ_MEMORY_BYTES_EQ_BYTES8] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[CONTAINED] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    EXISTS_TAC `i + j:num` THEN CONJ_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]];

    (*** The contract: with b at most heap_limit, incr fits in the room ***)
    (*** exactly when b + incr is at most heap_limit, without overflow  ***)

    REWRITE_TAC[sbrk_contract; ALL; MAP] THEN
    MAP_EVERY X_GEN_TAC
     [`b:int64`; `incr:int64`; `stackpointer:int64`;
      `returnaddress:int64`] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`pc:num`; `sbrk_break:num`; `heap_limit:num`;
                  `errno_value:num`; `incr:int64`; `b:int64`;
                  `returnaddress:int64`] SBRK_STUB_SBRK_R) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ_ALT]
     (REWRITE_RULE[IMP_IMP] ENSURES_SUBLEMMA_THM))) THEN
    REWRITE_TAC[sbrk_stub_brk_repr] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[SBRK_STUB_LOADED];
      REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS] THEN
      SUBSUMED_MAYCHANGE_TAC;
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (MP_TAC o CONJUNCT1)) THEN
    SUBGOAL_THEN
     `val(incr:int64) <= val(word_sub (word heap_limit) b:int64) <=>
      val b + val incr <= val(word heap_limit:int64)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[VAL_WORD_SUB_CASES] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    COND_CASES_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `val(word_add b incr:int64) = val b + val incr`
    SUBST1_TAC THENL
     [REWRITE_TAC[VAL_WORD_ADD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
      MP_TAC(ISPEC `word heap_limit:int64` VAL_BOUND_64) THEN ASM_ARITH_TAC;
      ASM_ARITH_TAC]]);;

let ERRNO_STUB_CORRECT = prove
 (`!pc sbrk_break heap_limit errno_value.
        4 divides pc /\
        adr_within_bounds (word errno_value) (word(pc + 48))
        ==> errno_location_contract (word(pc + 48)) (word pc) 56
              (num_of_bytelist
                (sbrk_stub_mc pc sbrk_break heap_limit errno_value))
              (word errno_value)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[errno_location_contract] THEN
  X_GEN_TAC `returnaddress:int64` THEN
  MP_TAC(SPECL [`pc:num`; `sbrk_break:num`; `heap_limit:num`;
                `errno_value:num`; `returnaddress:int64`]
               SBRK_STUB_ERRNO_LOCATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ_ALT]
   (REWRITE_RULE[IMP_IMP] ENSURES_SUBLEMMA_THM))) THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SBRK_STUB_LOADED];
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; SOME_FLAGS] THEN
    SUBSUMED_MAYCHANGE_TAC;
    MESON_TAC[]]);;
