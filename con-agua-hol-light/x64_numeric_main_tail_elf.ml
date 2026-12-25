(* ========================================================================= *)
(* x64_numeric_main_tail_elf.ml: Faithful HOL Light port of `X64MainTail.v`, *)
(* `AguaLELFTailImage.v`, `AguaLELFGuardImage.v`, and `AguaLELFWholeImage.v` *)
(* over genuine fixed-width `word64`/`byte8` and the concrete label-free     *)
(* `x64_numeric_decode` / `x64_numeric_step` x86-64 byte machine.            *)
(*                                                                           *)
(* Proves (34 zero-MESON theorems):                                          *)
(*   - Part 1 (`X64MainTail.v`): concrete 28-byte continuation after `main`'s*)
(*     `CALL ca_start` (`MOV RDI,RAX`; `MOV RSI,RDX`; `ADD RSP,328`;         *)
(*     `POP RBX/R12/R13/R14/R15/RBP`; `JMP +731`), byte-level decoding for   *)
(*     every instruction (`X64_DECODE_TAIL_ADJUST`, `X64_DECODE_POP_RBX`..   *)
(*     `X64_DECODE_POP_RBP`, `X64_TAIL_JUMP_TARGET`,                         *)
(*     `X64_DECODE_TAIL_JUMP`), single-step numeric execution                *)
(*     (`X64_NUMERIC_ADJUST_STEP`, `X64_NUMERIC_POP_STEP`,                   *)
(*     `X64_NUMERIC_JUMP_STEP`), and 10-step concrete continuation execution *)
(*     (`X64_NUMERIC_MAIN_TAIL_EXEC`) from `x64_return_pc bias` to           *)
(*     `x64_print_pc bias`.                                                  *)
(*   - Part 2 (`AguaLELFGuardImage.v` & `AguaLELFWholeImage.v`): 778-byte    *)
(*     `x64_entry_window` (`28 + 731 + 19`), general ELF executable slice    *)
(*     installation under pinned 35-slot relocations                         *)
(*     (`X64_ELF_EMBEDDED_EXEC_SLICE`, `X64_ELF_EMBEDDED_ENTRY_WINDOW`),     *)
(*     whole-ELF `elf_guard_file` slice join (`X64_ELF_FILE_JOIN`,           *)
(*     `X64_ELF_WHOLE_ENTRY_WINDOW`), and 15-step return-through-guard       *)
(*     concrete byte execution (`X64_NUMERIC_RETURN_TO_GUARD_EXEC`).         *)
(*   - Part 3 (End-to-End ELF `main` CALL -> Checker -> Tail -> Guard):      *)
(*     composes `X64_PINNED_ELF_MAIN_CALL_NUMERIC_EXECUTION` (Module 41)     *)
(*     with `X64_NUMERIC_RETURN_TO_GUARD_EXEC` into                          *)
(*     `X64_PINNED_ELF_MAIN_GUARD_NUMERIC_EXECUTION`: starting directly at   *)
(*     `main`'s `CALL ca_start` in the relocated ELF64 image, executing the  *)
(*     checker, returning to `main`'s 10-instruction tail, and branching in  *)
(*     `print_verdict` to `W64 (1499863 + bias)` iff `RDX = 0 /\ RAX =       *)
(*     CHECKER_ACCEPT`.                                                      *)
(*                                                                           *)
(* Uses only the minimal 3-axiom HOL Light `hol_fast` kernel, zero extra     *)
(* axioms, zero cheats, zero MESON.                                          *)
(* ========================================================================= *)
open X64_words;;
open X64_semantics;;
open X64_elf_mapping;;
open X64_elf_call;;
open X64_caller_verdict;;
open X64_main_tail;;
open Agua_checker_abi_result;;
open X64_elf_sparse;;
open X64_code_overlay;;
open X64_loaded_execution;;
open X64_numeric_execution;;
open X64_sized_host;;
open X64_decode_checker;;
open X64_elf_checker_exec;;
open X64_elf_relocations;;
open X64_elf_main_call;;
open X64_numeric_print_guard;;

(* ------------------------------------------------------------------------- *)
(* Part 1: Concrete 28-Byte `X64MainTail` Continuation & Byte Decoding       *)
(* ------------------------------------------------------------------------- *)
let x64_tail_adjust = new_definition
 `x64_tail_adjust : byte8 list = MAP B8 [72; 129; 196; 72; 1; 0; 0]`;;

let x64_pop_rbx = new_definition `x64_pop_rbx : byte8 list = [B8 91]`;;
let x64_pop_r12 = new_definition `x64_pop_r12 : byte8 list = MAP B8 [65; 92]`;;
let x64_pop_r13 = new_definition `x64_pop_r13 : byte8 list = MAP B8 [65; 93]`;;
let x64_pop_r14 = new_definition `x64_pop_r14 : byte8 list = MAP B8 [65; 94]`;;
let x64_pop_r15 = new_definition `x64_pop_r15 : byte8 list = MAP B8 [65; 95]`;;
let x64_pop_rbp = new_definition `x64_pop_rbp : byte8 list = [B8 93]`;;
let x64_tail_jump_disp = new_definition `x64_tail_jump_disp : byte8 list = MAP B8 [219; 2; 0; 0]`;;
let x64_tail_jump = new_definition `x64_tail_jump : byte8 list = CONS (B8 233) x64_tail_jump_disp`;;

let x64_main_continuation = new_definition
 `x64_main_continuation : byte8 list =
    APPEND x64_main_moves
      (APPEND x64_tail_adjust
        (APPEND x64_pop_rbx
          (APPEND x64_pop_r12
            (APPEND x64_pop_r13
              (APPEND x64_pop_r14
                (APPEND x64_pop_r15
                  (APPEND x64_pop_rbp x64_tail_jump)))))))`;;

let x64_tail_adjusted = new_definition
 `x64_tail_adjusted (d:x64_data) =
    let a = W64 328 in
    let b = x64_regs d RSP in
    let v = w64_add b a in
    x64_set_reg (x64_set_flags d (x64_add_flags a b v)) RSP v`;;

let tail_decode_eval_tac =
  REWRITE_TAC[x64_numeric_decode; MAP; APPEND] THEN
  step_eval [x64_decode_at] THEN
  step_eval [x64_decode_prefixed; x64_decode_wide; x64_relative_cond] THEN
  step_eval [x64_decode_move; x64_decode_alu; x64_decode_stack; x64_alu_opcode] THEN
  step_eval [x64_alu_registers; x64_alu_group; x64_decode_rm; x64_rex_field;
             x64_middle_field; x64_reg_of; x64_decode_cond] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv) THEN
  REWRITE_TAC[] THEN
  step_eval [x64_alu_group_op; x64_alu_immediate; x64_alu_emit] THEN
  CONV_TAC (ONCE_DEPTH_CONV num_CONV) THEN
  step_eval [x64_drop] THEN
  REWRITE_TAC[x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv) THEN
  REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[] THEN
  step_eval [x64_widen];;

let X64_DECODE_TAIL_ADJUST = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_tail_adjust tail) =
     SOME (XBin XAdd (XReg RSP) (XImm (W64 328)), 7)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_tail_adjust] THEN tail_decode_eval_tac);;

let X64_DECODE_POP_RBX = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_pop_rbx tail) =
     SOME (XPop (XReg RBX), 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_pop_rbx] THEN tail_decode_eval_tac);;

let X64_DECODE_POP_R12 = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_pop_r12 tail) =
     SOME (XPop (XReg R12), 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_pop_r12] THEN tail_decode_eval_tac);;

let X64_DECODE_POP_R13 = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_pop_r13 tail) =
     SOME (XPop (XReg R13), 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_pop_r13] THEN tail_decode_eval_tac);;

let X64_DECODE_POP_R14 = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_pop_r14 tail) =
     SOME (XPop (XReg R14), 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_pop_r14] THEN tail_decode_eval_tac);;

let X64_DECODE_POP_R15 = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_pop_r15 tail) =
     SOME (XPop (XReg R15), 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_pop_r15] THEN tail_decode_eval_tac);;

let X64_DECODE_POP_RBP = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_pop_rbp tail) =
     SOME (XPop (XReg RBP), 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_pop_rbp] THEN tail_decode_eval_tac);;

let X64_TAIL_JUMP_TARGET = prove
 (`!p tail.
     x64_numeric_target p (APPEND x64_tail_jump tail) =
     w64_add (w64_offset p 5) (W64 731)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_tail_jump; x64_tail_jump_disp; MAP; APPEND; x64_numeric_target;
              U8_B8; BYTE8_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[x64_displacement_target; x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv) THEN
  REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[]);;

let X64_DECODE_TAIL_JUMP = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_tail_jump tail) =
     SOME (XJump [], 5)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_numeric_decode; x64_tail_jump; x64_tail_jump_disp; MAP; APPEND] THEN
  step_eval [x64_decode_at] THEN
  step_eval [x64_relative] THEN
  REWRITE_TAC[x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv) THEN
  REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 233) (CONS (B8 219) (CONS (B8 2) (CONS (B8 0) (CONS (B8 0) tail))))) =
     w64_add (w64_offset p 5) (W64 731)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_tail_jump; x64_tail_jump_disp; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_TAIL_JUMP_TARGET));
    REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Part 2: Concrete Single-Step & 10-Step `main` Tail Numeric Execution      *)
(* ------------------------------------------------------------------------- *)
let X64_NUMERIC_ADJUST_STEP = prove
 (`!p d P.
     x64_bytes_at (x64_dmem d) p x64_tail_adjust /\
     P (MK_x64_state (x64_tail_adjusted d) (w64_offset p 7)) ==>
     x64_numeric_step x64_numeric_decode x64_numeric_target P (MK_x64_state d p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?rest. x64_current_bytes (x64_dmem d) p 15 = APPEND x64_tail_adjust rest`
    (X_CHOOSE_THEN `rest:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_tail_adjust; MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_TAIL_ADJUST; x64_interp_all; x64_read_op_all;
                  X64_READ_REG64; X64_WRITE_REG64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  MP_TAC (ASSUME `(P:x64_state->bool) (MK_x64_state (x64_tail_adjusted d) (w64_offset p 7))`) THEN
  REWRITE_TAC[x64_tail_adjusted; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV));;

let X64_NUMERIC_POP_STEP = prove
 (`!p d xs r w spn v P.
     (!tail. x64_numeric_decode p (APPEND xs tail) = SOME (XPop (XReg r), w)) /\
     x64_bytes_at (x64_dmem d) p xs /\
     LENGTH xs <= 15 /\
     x64_regs d RSP = W64 spn /\
     x64_load 8 (x64_dmem d) (W64 spn) = SOME v /\
     P (MK_x64_state
          (x64_set_reg (x64_set_reg d RSP (W64 (spn + 8))) r (W64 v))
          (w64_offset p w)) ==>
     x64_numeric_step x64_numeric_decode x64_numeric_target P (MK_x64_state d p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?rest. x64_current_bytes (x64_dmem d) p 15 = APPEND xs rest`
    (X_CHOOSE_THEN `rest:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[x64_interp_all; x64_read_mem_all; X64_WRITE_REG64; W64_ADD_W64;
                  LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  FIRST_ASSUM ACCEPT_TAC);;

let X64_NUMERIC_JUMP_STEP = prove
 (`!p d P.
     x64_bytes_at (x64_dmem d) p x64_tail_jump /\
     P (MK_x64_state d (w64_add (w64_offset p 5) (W64 731))) ==>
     x64_numeric_step x64_numeric_decode x64_numeric_target P (MK_x64_state d p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?rest. x64_current_bytes (x64_dmem d) p 15 = APPEND x64_tail_jump rest`
    (X_CHOOSE_THEN `rest:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_tail_jump; x64_tail_jump_disp; MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_TAIL_JUMP; x64_interp_all; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_TAIL_JUMP_TARGET]);;

let X64_TAIL_JUMP_PRINT_PC = prove
 (`!bias.
     w64_add (w64_offset (w64_offset (x64_return_pc bias) 23) 5) (W64 731) =
     x64_print_pc bias`,
  GEN_TAC THEN
  REWRITE_TAC[x64_return_pc; x64_print_pc; X64_W64_OFFSET_ADD; X64_W64_OFFSET_W64; W64_ADD_W64] THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN `((1499049 + bias) + 23 + 5) + 731 = (1499049 + 23 + 5 + 731) + bias` SUBST1_TAC THENL
   [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
    AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV]);;

let X64_LEN_MAIN_MOVES = prove
 (`LENGTH x64_main_moves = 6`,
  REWRITE_TAC[x64_main_moves; x64_move_value; x64_move_status; MAP; APPEND; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;
let X64_LEN_TAIL_ADJUST = prove
 (`LENGTH x64_tail_adjust = 7`,
  REWRITE_TAC[x64_tail_adjust; MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;
let X64_LEN_POP_RBX = prove (`LENGTH x64_pop_rbx = 1`, REWRITE_TAC[x64_pop_rbx; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;
let X64_LEN_POP_R12 = prove (`LENGTH x64_pop_r12 = 2`, REWRITE_TAC[x64_pop_r12; MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;
let X64_LEN_POP_R13 = prove (`LENGTH x64_pop_r13 = 2`, REWRITE_TAC[x64_pop_r13; MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;
let X64_LEN_POP_R14 = prove (`LENGTH x64_pop_r14 = 2`, REWRITE_TAC[x64_pop_r14; MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;
let X64_LEN_POP_R15 = prove (`LENGTH x64_pop_r15 = 2`, REWRITE_TAC[x64_pop_r15; MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;
let X64_LEN_POP_RBP = prove (`LENGTH x64_pop_rbp = 1`, REWRITE_TAC[x64_pop_rbp; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;
let X64_LEN_TAIL_JUMP = prove (`LENGTH x64_tail_jump = 5`, REWRITE_TAC[x64_tail_jump; x64_tail_jump_disp; MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;
let X64_LEN_MAIN_CONTINUATION = prove
 (`LENGTH x64_main_continuation = 28`,
  REWRITE_TAC[x64_main_continuation; LENGTH_APPEND; X64_LEN_MAIN_MOVES; X64_LEN_TAIL_ADJUST;
              X64_LEN_POP_RBX; X64_LEN_POP_R12; X64_LEN_POP_R13; X64_LEN_POP_R14;
              X64_LEN_POP_R15; X64_LEN_POP_RBP; X64_LEN_TAIL_JUMP] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X64_TAIL_ADD_SP_STEP = prove
 (`!sp a b. w64_add (W64 (sp + a)) (W64 b) = W64 (sp + (a + b))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[W64_ADD_W64; ADD_ASSOC]);;

let X64_TERMINATES_BIND = prove
 (`!step P Q s.
     x64_terminates step P s /\
     (!t. P t ==> x64_terminates step Q t) ==>
     x64_terminates step Q s`,
  REWRITE_TAC[x64_terminates] THEN REPEAT GEN_TAC THEN
  DISCH_THEN (fun h ->
    let hp = CONJUNCT1 h in
    let hq = CONJUNCT2 h in
    X_GEN_TAC `R:x64_state->bool` THEN
    DISCH_THEN (fun hr ->
      MATCH_MP_TAC hp THEN CONJ_TAC THENL
       [X_GEN_TAC `t:x64_state` THEN DISCH_THEN (fun ht ->
          MATCH_MP_TAC (MATCH_MP hq ht) THEN ACCEPT_TAC hr);
        ACCEPT_TAC (CONJUNCT2 hr)])));;

let X64_DMEM_SET_REG = prove
 (`!d r v. x64_dmem (x64_set_reg d r v) = x64_dmem d`,
  REWRITE_TAC[x64_set_reg; x64_dmem]);;

let X64_DMEM_SET_FLAGS = prove
 (`!d f. x64_dmem (x64_set_flags d f) = x64_dmem d`,
  REWRITE_TAC[x64_set_flags; x64_dmem]);;

let X64_REGS_SET_REG = prove
 (`!d r v r'. x64_regs (x64_set_reg d r v) r' = if r' = r then v else x64_regs d r'`,
  REWRITE_TAC[x64_set_reg; x64_regs; put_reg]);;

let X64_REGS_SET_FLAGS = prove
 (`!d f r'. x64_regs (x64_set_flags d f) r' = x64_regs d r'`,
  REWRITE_TAC[x64_set_flags; x64_regs]);;

let X64_DMEM_TAIL_ADJUSTED = prove
 (`!d. x64_dmem (x64_tail_adjusted d) = x64_dmem d`,
  GEN_TAC THEN REWRITE_TAC[x64_tail_adjusted; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS]);;

let X64_REGS_TAIL_ADJUSTED = prove
 (`!d r'. x64_regs (x64_tail_adjusted d) r' =
          if r' = RSP then w64_add (x64_regs d RSP) (W64 328) else x64_regs d r'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_tail_adjusted; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[X64_REGS_SET_REG; X64_REGS_SET_FLAGS]);;

let X64_DMEM_MAIN_ARGS = prove
 (`!d. x64_dmem (x64_main_args d) = x64_dmem d`,
  REWRITE_TAC[x64_main_args; X64_DMEM_SET_REG]);;

let X64_REGS_MAIN_ARGS = prove
 (`!d r'. x64_regs (x64_main_args d) r' =
          if r' = RSI then x64_regs d RDX
          else if r' = RDI then x64_regs d RAX
          else x64_regs d r'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_main_args; X64_REGS_SET_REG; distinctness "reg16"] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "reg16"]);;

(* 10-step concrete byte-level `main` continuation execution:
   `x64_return_pc bias` -> `x64_print_pc bias` *)
let X64_NUMERIC_MAIN_TAIL_EXEC = prove
 (`!bias sp d v0 v1 v2 v3 v4 v5 Q.
     x64_bytes_at (x64_dmem d) (x64_return_pc bias) x64_main_continuation /\
     x64_regs d RSP = W64 (sp + 8) /\
     x64_load 8 (x64_dmem d) (W64 (sp + 336)) = SOME v0 /\
     x64_load 8 (x64_dmem d) (W64 (sp + 344)) = SOME v1 /\
     x64_load 8 (x64_dmem d) (W64 (sp + 352)) = SOME v2 /\
     x64_load 8 (x64_dmem d) (W64 (sp + 360)) = SOME v3 /\
     x64_load 8 (x64_dmem d) (W64 (sp + 368)) = SOME v4 /\
     x64_load 8 (x64_dmem d) (W64 (sp + 376)) = SOME v5 /\
     (!out.
        x64_dmem out = x64_dmem d /\
        x64_regs out RSP = W64 (sp + 384) /\
        x64_regs out RDI = x64_regs d RAX /\
        x64_regs out RSI = x64_regs d RDX ==>
        Q (MK_x64_state out (x64_print_pc bias))) ==>
     x64_terminates (x64_numeric_step x64_numeric_decode x64_numeric_target) Q
       (MK_x64_state d (x64_return_pc bias))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (REWRITE_RULE[x64_main_continuation; X64_BYTES_AT_APPEND; X64_W64_OFFSET_ADD;
                       X64_LEN_MAIN_MOVES; X64_LEN_TAIL_ADJUST; X64_LEN_POP_RBX;
                       X64_LEN_POP_R12; X64_LEN_POP_R13; X64_LEN_POP_R14;
                       X64_LEN_POP_R15; X64_LEN_POP_RBP]
    (ASSUME `x64_bytes_at (x64_dmem d) (x64_return_pc bias) x64_main_continuation`)) THEN
  CONV_TAC (LAND_CONV NUM_REDUCE_CONV) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* Steps 1-2: MOV RDI, RAX; MOV RSI, RDX *)
  MATCH_MP_TAC X64_TERMINATES_BIND THEN
  EXISTS_TAC `\s:x64_state. s = MK_x64_state (x64_main_args d) (w64_offset (x64_return_pc bias) 6)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_NUMERIC_MAIN_MOVES_STEP2 THEN BETA_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REFL_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `s1:x64_state` THEN BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN
  (* Step 3: ADD RSP, 328 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_NUMERIC_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_NUMERIC_ADJUST_STEP THEN CONJ_TAC THENL
   [REWRITE_TAC[X64_DMEM_MAIN_ARGS] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  (* Helper tactic for each of the 6 POP steps — O(depth), zero term duplication *)
  let pop_step_tac xs_tm reg_tm w_tm spn_tm decode_thm len_thm val_tm =
    MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_NUMERIC_STEP_MONO; ALL_TAC] THEN
    MATCH_MP_TAC X64_NUMERIC_POP_STEP THEN
    MAP_EVERY EXISTS_TAC [xs_tm; reg_tm; w_tm; spn_tm; val_tm] THEN
    REPEAT CONJ_TAC THENL
     [ACCEPT_TAC decode_thm;
      REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_TAIL_ADJUSTED; X64_DMEM_MAIN_ARGS;
                  X64_W64_OFFSET_ADD] THEN
      CONV_TAC NUM_REDUCE_CONV THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[len_thm] THEN CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[X64_REGS_SET_REG; X64_REGS_TAIL_ADJUSTED; X64_REGS_MAIN_ARGS;
                  distinctness "reg16"] THEN
      ASM_REWRITE_TAC[X64_TAIL_ADD_SP_STEP; GSYM ADD_ASSOC] THEN
      CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_TAIL_ADJUSTED; X64_DMEM_MAIN_ARGS] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] in
  (* Step 4: POP RBX *)
  pop_step_tac `x64_pop_rbx` `RBX` `1` `sp + 336`
    (SPEC `w64_offset (w64_offset (x64_return_pc bias) 6) 7` X64_DECODE_POP_RBX)
    X64_LEN_POP_RBX `v0:num` THEN
  (* Step 5: POP R12 *)
  pop_step_tac `x64_pop_r12` `R12` `2` `sp + 344`
    (SPEC `w64_offset (w64_offset (w64_offset (x64_return_pc bias) 6) 7) 1` X64_DECODE_POP_R12)
    X64_LEN_POP_R12 `v1:num` THEN
  (* Step 6: POP R13 *)
  pop_step_tac `x64_pop_r13` `R13` `2` `sp + 352`
    (SPEC `w64_offset (w64_offset (w64_offset (w64_offset (x64_return_pc bias) 6) 7) 1) 2` X64_DECODE_POP_R13)
    X64_LEN_POP_R13 `v2:num` THEN
  (* Step 7: POP R14 *)
  pop_step_tac `x64_pop_r14` `R14` `2` `sp + 360`
    (SPEC `w64_offset (w64_offset (w64_offset (w64_offset (w64_offset (x64_return_pc bias) 6) 7) 1) 2) 2` X64_DECODE_POP_R14)
    X64_LEN_POP_R14 `v3:num` THEN
  (* Step 8: POP R15 *)
  pop_step_tac `x64_pop_r15` `R15` `2` `sp + 368`
    (SPEC `w64_offset (w64_offset (w64_offset (w64_offset (w64_offset (w64_offset (x64_return_pc bias) 6) 7) 1) 2) 2) 2` X64_DECODE_POP_R15)
    X64_LEN_POP_R15 `v4:num` THEN
  (* Step 9: POP RBP *)
  pop_step_tac `x64_pop_rbp` `RBP` `1` `sp + 376`
    (SPEC `w64_offset (w64_offset (w64_offset (w64_offset (w64_offset (w64_offset (w64_offset (x64_return_pc bias) 6) 7) 1) 2) 2) 2) 2` X64_DECODE_POP_RBP)
    X64_LEN_POP_RBP `v5:num` THEN
  (* Step 10: JMP +731 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_NUMERIC_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_NUMERIC_JUMP_STEP THEN CONJ_TAC THENL
   [REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_TAIL_ADJUSTED; X64_DMEM_MAIN_ARGS;
                X64_W64_OFFSET_ADD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* Postcondition at printPC *)
  MATCH_MP_TAC X64_TERMINATES_BASE THEN
  REWRITE_TAC[X64_W64_OFFSET_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN `w64_add (w64_offset (x64_return_pc bias) 28) (W64 731) = x64_print_pc bias`
    SUBST1_TAC THENL
   [REWRITE_TAC[GSYM X64_TAIL_JUMP_PRINT_PC; X64_W64_OFFSET_ADD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_TAIL_ADJUSTED; X64_DMEM_MAIN_ARGS;
              X64_REGS_SET_REG; X64_REGS_TAIL_ADJUSTED; X64_REGS_MAIN_ARGS;
              distinctness "reg16"; GSYM ADD_ASSOC] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Part 3: 778-Byte ELF Entry Window, Whole-File Join & 15-Step Execution    *)
(* ------------------------------------------------------------------------- *)
let x64_entry_window = new_definition
 `x64_entry_window (gap:byte8 list) : byte8 list =
    APPEND x64_main_continuation (APPEND gap x64_guard_bytes)`;;

let X64_LEN_GUARD_BYTES = prove
 (`LENGTH x64_guard_bytes = 19`,
  REWRITE_TAC[x64_guard_bytes; x64_guard_save_rax; x64_guard_accept_imm;
              x64_guard_xor_first; x64_guard_or_second; x64_guard_if_zero;
              MAP; APPEND; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X64_ENTRY_WINDOW_LENGTH = prove
 (`!gap. LENGTH gap = 731 ==> LENGTH (x64_entry_window gap) = 778`,
  GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[x64_entry_window; LENGTH_APPEND; X64_LEN_MAIN_CONTINUATION;
                  X64_LEN_GUARD_BYTES] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* General executable PT_LOAD slice preservation under pinned 35-slot relocations *)
let X64_ELF_EMBEDDED_EXEC_SLICE = prove
 (`!f pos xs bias value old.
     elf_file_at f pos xs /\
     1498064 <= pos + 4096 /\
     pos + 4096 + LENGTH xs <= 2633170 /\
     2642696 + bias < WORD64_MOD ==>
     x64_bytes_at (elf_install_image f bias elf_checker_relocations value old)
       (W64 ((pos + 4096) + bias)) xs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[elf_file_at; GSYM X64_ELF_BYTES_AT_EQ; elf_bytes_at] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `i < LENGTH (xs:byte8 list)` ASSUME_TAC THENL
   [MATCH_MP_TAC ELF_NTH_LT THEN EXISTS_TAC `x:byte8` THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `1498064 <= (pos + 4096) + i /\ (pos + 4096) + i < 2633170` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `pos + 4096` THEN
      ASM_REWRITE_TAC[LE_ADD];
      MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `pos + 4096 + LENGTH (xs:byte8 list)` THEN
      ASM_REWRITE_TAC[ADD_ASSOC; LT_ADD_LCANCEL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `bias + ((pos + 4096) + i) < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `2642696 + bias` THEN
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC RAND_CONV [ADD_SYM] THEN
    REWRITE_TAC[LT_ADD_LCANCEL] THEN
    MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `2633170` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[elf_install_image; X64_W64_OFFSET_W64; U64_W64] THEN
  SUBGOAL_THEN `(((pos + 4096) + bias) + i) = bias + ((pos + 4096) + i)` SUBST1_TAC THENL
   [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w)); ALL_TAC] THEN
  SUBGOAL_THEN `(bias + ((pos + 4096) + i)) MOD WORD64_MOD = bias + ((pos + 4096) + i)` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(bias + ((pos + 4096) + i) < bias)` (fun h -> REWRITE_TAC[h]) THENL
   [REWRITE_TAC[NOT_LT; LE_ADD]; ALL_TAC] THEN
  CONV_TAC (LAND_CONV let_CONV) THEN
  REWRITE_TAC[ADD_SUB2] THEN
  SUBGOAL_THEN
    `elf_relocate elf_checker_relocations value ((pos + 4096) + i)
       (elf_map_byte elf_checker_loads f ((pos + 4096) + i)
          (old (W64 (bias + ((pos + 4096) + i))))) =
     elf_map_byte elf_checker_loads f ((pos + 4096) + i)
       (old (W64 (bias + ((pos + 4096) + i))))`
    SUBST1_TAC THENL
   [MATCH_MP_TAC ELF_RELOCATE_OUTSIDE THEN X_GEN_TAC `slot:num` THEN DISCH_TAC THEN
    DISJ1_TAC THEN MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2633170` THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      ACCEPT_TAC (CONJUNCT1 (MATCH_MP ELF_CHECKER_RELOCATIONS
        (ASSUME `MEM slot elf_checker_relocations`)))];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `elf_map_byte elf_checker_loads f ((pos + 4096) + i)
       (old (W64 (bias + ((pos + 4096) + i)))) =
     SOME (elf_octet f (((pos + 4096) + i) - 4096))` SUBST1_TAC THENL
   [MATCH_MP_TAC ELF_EXECUTABLE_MAPPING THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `2633170` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV];
    AP_TERM_TAC THEN
    SUBGOAL_THEN `((pos + 4096) + i) - 4096 = pos + i` SUBST1_TAC THENL
     [SUBGOAL_THEN `(pos + 4096) + i = 4096 + (pos + i)` SUBST1_TAC THENL
       [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
        REWRITE_TAC[ADD_SUB2]];
      FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

let X64_ELF_EMBEDDED_ENTRY_WINDOW = prove
 (`!f gap bias value old.
     LENGTH gap = 731 /\
     elf_file_at f 1494953 (x64_entry_window gap) /\
     2642696 + bias < WORD64_MOD ==>
     x64_bytes_at (elf_install_image f bias elf_checker_relocations value old)
       (x64_return_pc bias) (x64_entry_window gap)`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `x64_return_pc bias = W64 ((1494953 + 4096) + bias)` SUBST1_TAC THENL
   [REWRITE_TAC[x64_return_pc] THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC X64_ELF_EMBEDDED_EXEC_SLICE THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
     [CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[MATCH_MP X64_ENTRY_WINDOW_LENGTH (ASSUME `LENGTH (gap:byte8 list) = 731`)] THEN
      CONV_TAC NUM_REDUCE_CONV]]);;

(* Whole-file slice joining (`AguaLELFWholeImage.v`: `file_join` & `GuardFile`) *)
let X64_ELF_NTH_APPEND = prove
 (`!(xs:byte8 list) (ys:byte8 list) i.
     elf_nth (APPEND xs ys) i =
     if i < LENGTH xs then elf_nth xs i else elf_nth ys (i - LENGTH xs)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[APPEND; LENGTH; LT; SUB_0];
    REPEAT GEN_TAC THEN REWRITE_TAC[APPEND; LENGTH] THEN
    STRUCT_CASES_TAC (SPEC `i:num` num_CASES) THEN
    ASM_REWRITE_TAC[elf_nth; NOT_SUC; SUC_SUB1; LT_0; LT_SUC; SUB_SUC]]);;

let X64_ELF_FILE_JOIN = prove
 (`!f pos (xs:byte8 list) (ys:byte8 list).
     elf_file_at f pos xs /\
     elf_file_at f (pos + LENGTH xs) ys ==>
     elf_file_at f pos (APPEND xs ys)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[elf_file_at; LENGTH_APPEND] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[ADD_ASSOC];
    X_GEN_TAC `i:num` THEN X_GEN_TAC `x:byte8` THEN
    REWRITE_TAC[X64_ELF_NTH_APPEND] THEN
    COND_CASES_TAC THEN DISCH_TAC THENL
     [FIRST_X_ASSUM (fun h -> MATCH_MP_TAC h THEN FIRST_ASSUM ACCEPT_TAC);
      SUBGOAL_THEN `pos + i = (pos + LENGTH (xs:byte8 list)) + (i - LENGTH xs)` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM ADD_ASSOC] THEN AP_TERM_TAC THEN
        CONV_TAC SYM_CONV THEN ONCE_REWRITE_TAC[ADD_SYM] THEN
        MATCH_MP_TAC SUB_ADD THEN ASM_REWRITE_TAC[GSYM NOT_LT];
        FIRST_X_ASSUM (fun h -> MATCH_MP_TAC h THEN FIRST_ASSUM ACCEPT_TAC)]]]);;

let elf_guard_file = new_definition
 `elf_guard_file (f:elf_file) (text:byte8 list) (gap:byte8 list) <=>
    elf_extent f = 2711704 /\
    LENGTH text = 1132694 /\
    LENGTH gap = 731 /\
    elf_file_at f 1496380 text /\
    elf_file_at f 1494948 x64_main_call /\
    elf_file_at f 1494953 x64_main_continuation /\
    elf_file_at f 1494981 gap /\
    elf_file_at f 1495712 x64_guard_bytes`;;

let X64_ELF_WHOLE_ENTRY_WINDOW = prove
 (`!f text gap.
     elf_guard_file f text gap ==>
     elf_file_at f 1494953 (x64_entry_window gap)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[elf_guard_file; x64_entry_window] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC X64_ELF_FILE_JOIN THEN CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[X64_LEN_MAIN_CONTINUATION] THEN
    SUBGOAL_THEN `1494953 + 28 = 1494981` SUBST1_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    MATCH_MP_TAC X64_ELF_FILE_JOIN THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `1494981 + 731 = 1495712` SUBST1_TAC THENL
       [CONV_TAC NUM_REDUCE_CONV; FIRST_ASSUM ACCEPT_TAC]]]);;

(* 15-step concrete byte-level execution from checker return PC (1499049 + bias)
   through `main`'s 10-instruction tail AND `print_verdict`'s 5-instruction guard *)
let X64_NUMERIC_RETURN_TO_GUARD_EXEC = prove
 (`!bias sp d v0 v1 v2 v3 v4 v5 gap Q.
     LENGTH gap = 731 /\
     2642696 + bias <= sp /\
     sp + 384 < WORD64_MOD /\
     x64_bytes_at (x64_dmem d) (x64_return_pc bias) (x64_entry_window gap) /\
     x64_regs d RSP = W64 (sp + 8) /\
     x64_load 8 (x64_dmem d) (W64 (sp + 336)) = SOME v0 /\
     x64_load 8 (x64_dmem d) (W64 (sp + 344)) = SOME v1 /\
     x64_load 8 (x64_dmem d) (W64 (sp + 352)) = SOME v2 /\
     x64_load 8 (x64_dmem d) (W64 (sp + 360)) = SOME v3 /\
     x64_load 8 (x64_dmem d) (W64 (sp + 368)) = SOME v4 /\
     x64_load 8 (x64_dmem d) (W64 (sp + 376)) = SOME v5 /\
     (!branch.
        x64_regs branch RDI = x64_regs d RAX /\
        x64_regs branch RSI = x64_regs d RDX /\
        x64_regs branch RSP = W64 (sp + 376) ==>
        Q (MK_x64_state branch (x64_guard_dest bias (x64_regs d RAX) (x64_regs d RDX)))) ==>
     x64_terminates (x64_numeric_step x64_numeric_decode x64_numeric_target) Q
       (MK_x64_state d (x64_return_pc bias))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (REWRITE_RULE[x64_entry_window; X64_BYTES_AT_APPEND; X64_W64_OFFSET_ADD;
                       X64_LEN_MAIN_CONTINUATION;
                       ASSUME `LENGTH (gap:byte8 list) = 731`]
    (ASSUME `x64_bytes_at (x64_dmem d) (x64_return_pc bias) (x64_entry_window gap)`)) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC) MP_TAC)) THEN
  SUBGOAL_THEN `w64_offset (x64_return_pc bias) (28 + 731) = x64_print_pc bias` SUBST1_TAC THENL
   [REWRITE_TAC[x64_return_pc; x64_print_pc; X64_W64_OFFSET_W64] THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `(1499049 + bias) + 28 + 731 = (1499049 + 28 + 731) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
    DISCH_TAC] THEN
  MATCH_MP_TAC X64_TERMINATES_BIND THEN
  EXISTS_TAC
    `\s. ?out.
       s = MK_x64_state out (x64_print_pc bias) /\
       x64_dmem out = x64_dmem d /\
       x64_regs out RSP = W64 (sp + 384) /\
       x64_regs out RDI = x64_regs d RAX /\
       x64_regs out RSI = x64_regs d RDX` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_NUMERIC_MAIN_TAIL_EXEC THEN
    MAP_EVERY EXISTS_TAC [`sp:num`; `v0:num`; `v1:num`; `v2:num`; `v3:num`; `v4:num`; `v5:num`] THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `out:x64_data` THEN BETA_TAC THEN STRIP_TAC THEN
    EXISTS_TAC `out:x64_data` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `s:x64_state` THEN BETA_TAC THEN
    DISCH_THEN (X_CHOOSE_THEN `out:x64_data`
      (CONJUNCTS_THEN2 SUBST1_TAC (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
    MATCH_MP_TAC X64_NUMERIC_PRINT_GUARD_EXEC THEN
    MAP_EVERY EXISTS_TAC [`sp:num`; `v5:num`] THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      X_GEN_TAC `branch:x64_data` THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Part 4: Full End-to-End ELF64 `main` CALL -> Checker -> Tail -> Guard     *)
(* ------------------------------------------------------------------------- *)
let X64_PINNED_ELF_MAIN_GUARD_NUMERIC_EXECUTION = prove
 (`!f text gap bias value old xs P Q d sp stackOld.
     elf_guard_file f text gap /\
     2642696 + bias <= sp /\
     sp + 384 < WORD64_MOD /\
     x64_sized_layout 1500476 xs /\
     x64_total_bytes xs <= 1132694 /\
     x64_closed_targets xs /\
     x64_decoded_rows x64_decode_at (x64_sized_labels 1500476 xs)
       (x64_text_image 1500476 text) 1500476 xs /\
     x64_dmem d = elf_install_image f bias elf_checker_relocations value old /\
     x64_regs d RSP = W64 (sp + 8) /\
     x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME stackOld /\
     (!x y.
        P x /\ x64_state_overlay (x64_text_image (1500476 + bias) text) x y ==>
        x64_pc y = x64_return_pc bias /\
        x64_regs (x64_machine y) RSP = W64 (sp + 8) /\
        x64_bytes_at (x64_dmem (x64_machine y)) (x64_return_pc bias) (x64_entry_window gap) /\
        (?v0 v1 v2 v3 v4 v5.
           x64_load 8 (x64_dmem (x64_machine y)) (W64 (sp + 336)) = SOME v0 /\
           x64_load 8 (x64_dmem (x64_machine y)) (W64 (sp + 344)) = SOME v1 /\
           x64_load 8 (x64_dmem (x64_machine y)) (W64 (sp + 352)) = SOME v2 /\
           x64_load 8 (x64_dmem (x64_machine y)) (W64 (sp + 360)) = SOME v3 /\
           x64_load 8 (x64_dmem (x64_machine y)) (W64 (sp + 368)) = SOME v4 /\
           x64_load 8 (x64_dmem (x64_machine y)) (W64 (sp + 376)) = SOME v5) /\
        (!branch.
           x64_regs branch RDI = x64_regs (x64_machine y) RAX /\
           x64_regs branch RSI = x64_regs (x64_machine y) RDX /\
           x64_regs branch RSP = W64 (sp + 376) ==>
           Q (MK_x64_state branch
                (x64_guard_dest bias (x64_regs (x64_machine y) RAX)
                   (x64_regs (x64_machine y) RDX))))) /\
     x64_ev (x64_sized_exec (1500476 + bias) xs) P
       (MK_x64_state
          (x64_hidden (x64_text_image (1500476 + bias) text)
             (x64_call_state d (x64_return_pc bias)))
          (x64_start_pc bias)) ==>
     x64_terminates (x64_numeric_step x64_numeric_decode x64_numeric_target) Q
       (MK_x64_state d (x64_call_pc bias))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (REWRITE_RULE[elf_guard_file] (ASSUME `elf_guard_file f text gap`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `2642696 + bias < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp:num` THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 384` THEN
      ASM_REWRITE_TAC[LE_ADD]];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_call_sp d = W64 sp` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[x64_call_sp; X64_MAIN_TAIL_PUSH_SP] THEN
    SUBGOAL_THEN `w64_sub (W64 (sp + 8)) (W64 8) = W64 sp` ACCEPT_TAC THEN
    REWRITE_TAC[w64_sub; W64_EQ_IFF; U64_W64] THEN
    SUBGOAL_THEN `(sp + 8) MOD WORD64_MOD = sp + 8` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN MATCH_MP_TAC LT_TRANS THEN
      EXISTS_TAC `sp + 384` THEN ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN
      CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    SUBGOAL_THEN `8 MOD WORD64_MOD = 8` SUBST1_TAC THENL
     [REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    SUBGOAL_THEN `(sp + 8) + (WORD64_MOD - 8) = WORD64_MOD + sp` SUBST1_TAC THENL
     [SUBGOAL_THEN `(sp + 8) + (WORD64_MOD - 8) = (8 + (WORD64_MOD - 8)) + sp` SUBST1_TAC THENL
       [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
        AP_THM_TAC THEN AP_TERM_TAC THEN ONCE_REWRITE_TAC[ADD_SYM] THEN
        MATCH_MP_TAC SUB_ADD THEN REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV];
      REWRITE_TAC[MOD_ADD_SELF_L]];
    ALL_TAC] THEN
  SUBGOAL_THEN `U64 (x64_call_sp d) = sp` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[U64_W64] THEN MATCH_MP_TAC MOD_LT THEN
    MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 384` THEN
    ASM_REWRITE_TAC[LE_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `x64_terminates (x64_numeric_step x64_numeric_decode x64_numeric_target)
       (\y.
          x64_pc y = x64_return_pc bias /\
          x64_regs (x64_machine y) RSP = W64 (sp + 8) /\
          x64_bytes_at (x64_dmem (x64_machine y)) (x64_return_pc bias) (x64_entry_window gap) /\
          (?v0 v1 v2 v3 v4 v5.
             x64_load 8 (x64_dmem (x64_machine y)) (W64 (sp + 336)) = SOME v0 /\
             x64_load 8 (x64_dmem (x64_machine y)) (W64 (sp + 344)) = SOME v1 /\
             x64_load 8 (x64_dmem (x64_machine y)) (W64 (sp + 352)) = SOME v2 /\
             x64_load 8 (x64_dmem (x64_machine y)) (W64 (sp + 360)) = SOME v3 /\
             x64_load 8 (x64_dmem (x64_machine y)) (W64 (sp + 368)) = SOME v4 /\
             x64_load 8 (x64_dmem (x64_machine y)) (W64 (sp + 376)) = SOME v5) /\
          (!branch.
             x64_regs branch RDI = x64_regs (x64_machine y) RAX /\
             x64_regs branch RSI = x64_regs (x64_machine y) RDX /\
             x64_regs branch RSP = W64 (sp + 376) ==>
             Q (MK_x64_state branch
                  (x64_guard_dest bias (x64_regs (x64_machine y) RAX)
                     (x64_regs (x64_machine y) RDX)))))
       (MK_x64_state d (x64_call_pc bias))` ASSUME_TAC THENL
   [MP_TAC (SPECL
      [`f:elf_file`; `text:byte8 list`; `bias:num`; `value:num->word64`;
       `old:word64->byte8 option`; `xs:(x64_dir#num) list`; `P:x64_state->bool`;
       `\y.
          x64_pc y = x64_return_pc bias /\
          x64_regs (x64_machine y) RSP = W64 (sp + 8) /\
          x64_bytes_at (x64_dmem (x64_machine y)) (x64_return_pc bias) (x64_entry_window gap) /\
          (?v0 v1 v2 v3 v4 v5.
             x64_load 8 (x64_dmem (x64_machine y)) (W64 (sp + 336)) = SOME v0 /\
             x64_load 8 (x64_dmem (x64_machine y)) (W64 (sp + 344)) = SOME v1 /\
             x64_load 8 (x64_dmem (x64_machine y)) (W64 (sp + 352)) = SOME v2 /\
             x64_load 8 (x64_dmem (x64_machine y)) (W64 (sp + 360)) = SOME v3 /\
             x64_load 8 (x64_dmem (x64_machine y)) (W64 (sp + 368)) = SOME v4 /\
             x64_load 8 (x64_dmem (x64_machine y)) (W64 (sp + 376)) = SOME v5) /\
          (!branch.
             x64_regs branch RDI = x64_regs (x64_machine y) RAX /\
             x64_regs branch RSI = x64_regs (x64_machine y) RDX /\
             x64_regs branch RSP = W64 (sp + 376) ==>
             Q (MK_x64_state branch
                  (x64_guard_dest bias (x64_regs (x64_machine y) RAX)
                     (x64_regs (x64_machine y) RDX))))`;
       `d:x64_data`; `stackOld:num`]
      X64_PINNED_ELF_MAIN_CALL_NUMERIC_EXECUTION) THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LT_TRANS THEN
        EXISTS_TAC `sp + 384` THEN ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN
        CONV_TAC NUM_REDUCE_CONV;
        DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2642696 + bias` THEN
        ASM_REWRITE_TAC[LE_ADD_RCANCEL] THEN CONV_TAC NUM_REDUCE_CONV];
      DISCH_THEN (fun h -> ACCEPT_TAC (CONJUNCT1 h))];
    ALL_TAC] THEN
  MATCH_MP_TAC X64_TERMINATES_BIND THEN
  EXISTS_TAC
    `\y.
       x64_pc y = x64_return_pc bias /\
       x64_regs (x64_machine y) RSP = W64 (sp + 8) /\
       x64_bytes_at (x64_dmem (x64_machine y)) (x64_return_pc bias) (x64_entry_window gap) /\
       (?v0 v1 v2 v3 v4 v5.
          x64_load 8 (x64_dmem (x64_machine y)) (W64 (sp + 336)) = SOME v0 /\
          x64_load 8 (x64_dmem (x64_machine y)) (W64 (sp + 344)) = SOME v1 /\
          x64_load 8 (x64_dmem (x64_machine y)) (W64 (sp + 352)) = SOME v2 /\
          x64_load 8 (x64_dmem (x64_machine y)) (W64 (sp + 360)) = SOME v3 /\
          x64_load 8 (x64_dmem (x64_machine y)) (W64 (sp + 368)) = SOME v4 /\
          x64_load 8 (x64_dmem (x64_machine y)) (W64 (sp + 376)) = SOME v5) /\
       (!branch.
          x64_regs branch RDI = x64_regs (x64_machine y) RAX /\
          x64_regs branch RSI = x64_regs (x64_machine y) RDX /\
          x64_regs branch RSP = W64 (sp + 376) ==>
          Q (MK_x64_state branch
               (x64_guard_dest bias (x64_regs (x64_machine y) RAX)
                  (x64_regs (x64_machine y) RDX))))` THEN
  CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `ret:x64_state` THEN
    STRUCT_CASES_TAC (SPEC `ret:x64_state` (cases "x64_state")) THEN
    REWRITE_TAC[x64_machine; x64_pc] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    DISCH_THEN (CONJUNCTS_THEN2 SUBST1_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2
            (X_CHOOSE_THEN `v0:num` (X_CHOOSE_THEN `v1:num`
              (X_CHOOSE_THEN `v2:num` (X_CHOOSE_THEN `v3:num`
                (X_CHOOSE_THEN `v4:num` (X_CHOOSE_THEN `v5:num`
                  (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))))))
            ASSUME_TAC)))) THEN
    MATCH_MP_TAC X64_NUMERIC_RETURN_TO_GUARD_EXEC THEN
    MAP_EVERY EXISTS_TAC
      [`sp:num`; `v0:num`; `v1:num`; `v2:num`; `v3:num`; `v4:num`; `v5:num`; `gap:byte8 list`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Closedness and axiom self-audit                                           *)
(* ------------------------------------------------------------------------- *)
let x64_numeric_main_tail_elf_theorems =
 [ "X64_DECODE_TAIL_ADJUST", X64_DECODE_TAIL_ADJUST;
   "X64_DECODE_POP_RBX", X64_DECODE_POP_RBX;
   "X64_DECODE_POP_R12", X64_DECODE_POP_R12;
   "X64_DECODE_POP_R13", X64_DECODE_POP_R13;
   "X64_DECODE_POP_R14", X64_DECODE_POP_R14;
   "X64_DECODE_POP_R15", X64_DECODE_POP_R15;
   "X64_DECODE_POP_RBP", X64_DECODE_POP_RBP;
   "X64_TAIL_JUMP_TARGET", X64_TAIL_JUMP_TARGET;
   "X64_DECODE_TAIL_JUMP", X64_DECODE_TAIL_JUMP;
   "X64_NUMERIC_ADJUST_STEP", X64_NUMERIC_ADJUST_STEP;
   "X64_NUMERIC_POP_STEP", X64_NUMERIC_POP_STEP;
   "X64_NUMERIC_JUMP_STEP", X64_NUMERIC_JUMP_STEP;
   "X64_TAIL_JUMP_PRINT_PC", X64_TAIL_JUMP_PRINT_PC;
   "X64_LEN_MAIN_CONTINUATION", X64_LEN_MAIN_CONTINUATION;
   "X64_TAIL_ADD_SP_STEP", X64_TAIL_ADD_SP_STEP;
   "X64_TERMINATES_BIND", X64_TERMINATES_BIND;
   "X64_DMEM_SET_REG", X64_DMEM_SET_REG;
   "X64_DMEM_SET_FLAGS", X64_DMEM_SET_FLAGS;
   "X64_REGS_SET_REG", X64_REGS_SET_REG;
   "X64_REGS_SET_FLAGS", X64_REGS_SET_FLAGS;
   "X64_DMEM_TAIL_ADJUSTED", X64_DMEM_TAIL_ADJUSTED;
   "X64_REGS_TAIL_ADJUSTED", X64_REGS_TAIL_ADJUSTED;
   "X64_DMEM_MAIN_ARGS", X64_DMEM_MAIN_ARGS;
   "X64_REGS_MAIN_ARGS", X64_REGS_MAIN_ARGS;
   "X64_NUMERIC_MAIN_TAIL_EXEC", X64_NUMERIC_MAIN_TAIL_EXEC;
   "X64_LEN_GUARD_BYTES", X64_LEN_GUARD_BYTES;
   "X64_ENTRY_WINDOW_LENGTH", X64_ENTRY_WINDOW_LENGTH;
   "X64_ELF_EMBEDDED_EXEC_SLICE", X64_ELF_EMBEDDED_EXEC_SLICE;
   "X64_ELF_EMBEDDED_ENTRY_WINDOW", X64_ELF_EMBEDDED_ENTRY_WINDOW;
   "X64_ELF_NTH_APPEND", X64_ELF_NTH_APPEND;
   "X64_ELF_FILE_JOIN", X64_ELF_FILE_JOIN;
   "X64_ELF_WHOLE_ENTRY_WINDOW", X64_ELF_WHOLE_ENTRY_WINDOW;
   "X64_NUMERIC_RETURN_TO_GUARD_EXEC", X64_NUMERIC_RETURN_TO_GUARD_EXEC;
   "X64_PINNED_ELF_MAIN_GUARD_NUMERIC_EXECUTION", X64_PINNED_ELF_MAIN_GUARD_NUMERIC_EXECUTION ];;

let () =
  List.iter
    (fun (name, th) ->
      if hyp th <> [] || frees (concl th) <> [] then
        failwith ("Non-closed X64 numeric main tail ELF theorem: " ^ name);
      Printf.printf "[X64 NUMERIC MAIN TAIL ELF VERIFIED] %s\n%!" name)
    x64_numeric_main_tail_elf_theorems;
  if List.length (axioms ()) <> 3 then
    failwith "Unexpected HOL Light axiom count in x64_numeric_main_tail_elf";;
