(* ========================================================================= *)
(* x64_numeric_print_guard.ml: Faithful HOL Light port of `X64MainMoves.v`   *)
(* and `X64PrintGuard.v` directly over raw x86-64 machine-code bytes and the *)
(* concrete label-free `x64_numeric_decode` / `x64_numeric_step` machine.    *)
(*                                                                           *)
(* Proves (21 zero-MESON theorems):                                          *)
(*   - Byte-window splitting & offset composition (`X64_BYTES_AT_APPEND`,    *)
(*     `X64_W64_OFFSET_ADD`)                                                 *)
(*   - Concrete `X64MainMoves` (`48 89 c7` = `MOV RDI, RAX`,                 *)
(*     `48 89 d6` = `MOV RSI, RDX`) byte decoding (`X64_DECODE_MOVE_VALUE`,  *)
(*     `X64_DECODE_MOVE_STATUS`), single-step execution                      *)
(*     (`X64_NUMERIC_MOVE_STEP`), and 2-step concrete return-argument        *)
(*     transfer (`X64_NUMERIC_MAIN_MOVES_STEP2`)                             *)
(*   - Concrete `X64PrintGuard` 19-byte sequence (`50`, `48 b8 54 50 45 43   *)
(*     43 41 00 00`, `48 31 f8`, `48 09 f0`, `74 24`) byte decoding          *)
(*     (`X64_DECODE_GUARD_PUSH_RAX`, `X64_DECODE_GUARD_ACCEPT_IMM`,          *)
(*     `X64_DECODE_GUARD_XOR_FIRST`, `X64_DECODE_GUARD_OR_SECOND`,           *)
(*     `X64_GUARD_IF_ZERO_TARGET`, `X64_DECODE_GUARD_IF_ZERO`)               *)
(*   - Exact branch targets & accept-path characterization (`X64_GUARD_PC`,  *)
(*     `X64_GUARD_SELECTS_ACCEPT`, `X64_GUARD_PUSH_PRESERVES_BYTES`)         *)
(*   - All 5 concrete numeric steps (`X64_NUMERIC_GUARD_STEP_PUSH`,          *)
(*     `X64_NUMERIC_GUARD_STEP_IMM`, `X64_NUMERIC_GUARD_STEP_XOR`,           *)
(*     `X64_NUMERIC_GUARD_STEP_OR`, `X64_NUMERIC_GUARD_STEP_JE`) and full    *)
(*     5-step concrete `print_verdict` guard execution                       *)
(*     (`X64_NUMERIC_PRINT_GUARD_EXEC`) universally over arbitrary AF bits!  *)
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
open X64_code_overlay;;
open X64_loaded_execution;;
open X64_numeric_execution;;
open X64_decode_checker;;
open X64_elf_main_call;;

(* ------------------------------------------------------------------------- *)
(* Part 1: Byte-Window Splitting & Offset Composition (`X64Memory`)          *)
(* ------------------------------------------------------------------------- *)
let X64_W64_OFFSET_ADD = prove
 (`!p m n. w64_offset (w64_offset p m) n = w64_offset p (m + n)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[w64_offset; U64_W64; W64_ADD_MOD_L; ADD_ASSOC]);;

let X64_BYTES_AT_APPEND = prove
 (`!xs ys m p.
     x64_bytes_at m p (APPEND xs ys) <=>
     x64_bytes_at m p xs /\ x64_bytes_at m (w64_offset p (LENGTH xs)) ys`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[APPEND; LENGTH; x64_bytes_at] THENL
   [REWRITE_TAC[w64_offset; ADD_CLAUSES; W64_U64];
    ASM_REWRITE_TAC[GSYM CONJ_ASSOC] THEN
    AP_TERM_TAC THEN
    SUBGOAL_THEN `w64_offset (w64_add p (W64 1)) (LENGTH (t:byte8 list)) =
                  w64_offset p (SUC (LENGTH (t:byte8 list)))` SUBST1_TAC THENL
     [REWRITE_TAC[w64_offset; w64_add; U64_W64; W64_ADD_MOD_L; W64_ADD_MOD_R;
                  ONE; ADD_ASSOC; ADD_CLAUSES];
      REFL_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Part 2: Concrete `X64MainMoves` (`48 89 c7`, `48 89 d6`)                  *)
(* ------------------------------------------------------------------------- *)
let x64_move_value = new_definition
 `x64_move_value : byte8 list = MAP B8 [72; 137; 199]`;;

let x64_move_status = new_definition
 `x64_move_status : byte8 list = MAP B8 [72; 137; 214]`;;

let x64_main_moves = new_definition
 `x64_main_moves : byte8 list = APPEND x64_move_value x64_move_status`;;

let X64_LEN_MOVE_VALUE = prove
 (`LENGTH x64_move_value = 3`,
  REWRITE_TAC[x64_move_value; MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;

let numeric_decode_eval_tac =
  REWRITE_TAC[x64_numeric_decode; MAP; APPEND] THEN
  step_eval [x64_decode_at] THEN
  step_eval [x64_decode_prefixed; x64_decode_wide; x64_relative_cond] THEN
  step_eval [x64_decode_move; x64_decode_alu; x64_decode_stack; x64_alu_opcode] THEN
  step_eval [x64_alu_registers; x64_alu_emit; x64_decode_rm; x64_rex_field;
             x64_middle_field; x64_reg_of; x64_decode_cond] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv) THEN
  REWRITE_TAC[] THEN
  step_eval [x64_relative] THEN
  REWRITE_TAC[x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv) THEN
  REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[] THEN
  step_eval [x64_widen];;

let X64_DECODE_MOVE_VALUE = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_move_value tail) =
     SOME (XMov64 (XReg RDI) (XRM (XReg RAX)), 3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_move_value] THEN numeric_decode_eval_tac);;

let X64_DECODE_MOVE_STATUS = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_move_status tail) =
     SOME (XMov64 (XReg RSI) (XRM (XReg RDX)), 3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_move_status] THEN numeric_decode_eval_tac);;

let X64_NUMERIC_MOVE_STEP = prove
 (`!p d xs dst src P.
     (!tail. x64_numeric_decode p (APPEND xs tail) =
             SOME (XMov64 (XReg dst) (XRM (XReg src)), 3)) /\
     x64_bytes_at (x64_dmem d) p xs /\
     LENGTH xs <= 15 /\
     P (MK_x64_state (x64_set_reg d dst (x64_regs d src)) (w64_offset p 3)) ==>
     x64_numeric_step x64_numeric_decode x64_numeric_target P (MK_x64_state d p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?rest. x64_current_bytes (x64_dmem d) p 15 = APPEND xs rest`
    (X_CHOOSE_THEN `rest:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[x64_interp_all; x64_read_op_all; X64_READ_REG64; X64_WRITE_REG64] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  FIRST_ASSUM ACCEPT_TAC);;

let X64_NUMERIC_MAIN_MOVES_STEP2 = prove
 (`!p d Q.
     x64_bytes_at (x64_dmem d) p x64_main_moves /\
     Q (MK_x64_state (x64_main_args d) (w64_offset p 6)) ==>
     x64_terminates (x64_numeric_step x64_numeric_decode x64_numeric_target) Q
       (MK_x64_state d p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC (REWRITE_RULE[x64_main_moves; X64_BYTES_AT_APPEND; X64_LEN_MOVE_VALUE]
    (ASSUME `x64_bytes_at (x64_dmem d) p x64_main_moves`)) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_NUMERIC_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_NUMERIC_MOVE_STEP THEN
  MAP_EVERY EXISTS_TAC [`x64_move_value`; `RDI`; `RAX`] THEN
  REPEAT CONJ_TAC THENL
   [ACCEPT_TAC (SPEC `p:word64` X64_DECODE_MOVE_VALUE);
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[x64_move_value; MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_NUMERIC_STEP_MONO; ALL_TAC] THEN
    MATCH_MP_TAC X64_NUMERIC_MOVE_STEP THEN
    MAP_EVERY EXISTS_TAC [`x64_move_status`; `RSI`; `RDX`] THEN
    REPEAT CONJ_TAC THENL
     [ACCEPT_TAC (SPEC `w64_offset p 3` X64_DECODE_MOVE_STATUS);
      REWRITE_TAC[x64_set_reg; x64_dmem] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_move_status; MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
      MATCH_MP_TAC X64_TERMINATES_BASE THEN
      REWRITE_TAC[X64_W64_OFFSET_ADD] THEN
      SUBGOAL_THEN `3 + 3 = 6` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
      SUBGOAL_THEN `x64_regs (x64_set_reg d RDI (x64_regs d RAX)) RDX = x64_regs d RDX`
        SUBST1_TAC THENL
       [REWRITE_TAC[x64_set_reg; x64_regs; put_reg] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
        REWRITE_TAC[distinctness "reg16"];
        REWRITE_TAC[GSYM x64_main_args] THEN FIRST_ASSUM ACCEPT_TAC]]]);;

(* ------------------------------------------------------------------------- *)
(* Part 3: Concrete `X64PrintGuard` 19-Byte Sequence & Byte Decodings        *)
(* ------------------------------------------------------------------------- *)
let x64_guard_save_rax = new_definition
 `x64_guard_save_rax : byte8 list = [B8 80]`;;

let x64_guard_accept_imm = new_definition
 `x64_guard_accept_imm : byte8 list = MAP B8 [72; 184; 84; 80; 69; 67; 67; 65; 0; 0]`;;

let x64_guard_xor_first = new_definition
 `x64_guard_xor_first : byte8 list = MAP B8 [72; 49; 248]`;;

let x64_guard_or_second = new_definition
 `x64_guard_or_second : byte8 list = MAP B8 [72; 9; 240]`;;

let x64_guard_if_zero = new_definition
 `x64_guard_if_zero : byte8 list = MAP B8 [116; 36]`;;

let x64_guard_bytes = new_definition
 `x64_guard_bytes : byte8 list =
    APPEND x64_guard_save_rax
      (APPEND x64_guard_accept_imm
         (APPEND x64_guard_xor_first
            (APPEND x64_guard_or_second x64_guard_if_zero)))`;;

let x64_print_pc = new_definition
 `x64_print_pc (bias:num) = W64 (1499808 + bias)`;;

let x64_guard_saved = new_definition
 `x64_guard_saved d =
    let sp = w64_sub (x64_regs d RSP) (W64 8) in
    x64_set_reg (x64_set_mem d (x64_store 8 (x64_dmem d) sp (U64 (x64_regs d RAX)))) RSP sp`;;

let x64_guard_dest = new_definition
 `x64_guard_dest (bias:num) (x:word64) (y:word64) =
    if y = W64 0 /\ x = CHECKER_ACCEPT then W64 (1499863 + bias)
    else W64 (1499827 + bias)`;;

let X64_DECODE_GUARD_PUSH_RAX = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_guard_save_rax tail) =
     SOME (XPush (XRM (XReg RAX)), 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_guard_save_rax] THEN numeric_decode_eval_tac);;

let X64_DECODE_GUARD_ACCEPT_IMM = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_guard_accept_imm tail) =
     SOME (XMov64 (XReg RAX) (XImm CHECKER_ACCEPT), 10)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_guard_accept_imm; CHECKER_ACCEPT] THEN
  numeric_decode_eval_tac);;

let X64_DECODE_GUARD_XOR_FIRST = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_guard_xor_first tail) =
     SOME (XBin XXor (XReg RAX) (XRM (XReg RDI)), 3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_guard_xor_first] THEN numeric_decode_eval_tac);;

let X64_DECODE_GUARD_OR_SECOND = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_guard_or_second tail) =
     SOME (XBin XOr (XReg RAX) (XRM (XReg RSI)), 3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_guard_or_second] THEN numeric_decode_eval_tac);;

let X64_GUARD_IF_ZERO_TARGET = prove
 (`!p tail.
     x64_numeric_target p (APPEND x64_guard_if_zero tail) =
     w64_add (w64_offset p 2) (W64 36)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_guard_if_zero; MAP; APPEND; x64_numeric_target; U8_B8; BYTE8_MOD;
              LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[x64_displacement_target; x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv) THEN
  REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[]);;

let X64_DECODE_GUARD_IF_ZERO = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_guard_if_zero tail) =
     SOME (XJumpIf CE [], 2)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_numeric_decode; x64_guard_if_zero; MAP; APPEND] THEN
  step_eval [x64_decode_at] THEN
  step_eval [x64_relative_cond; x64_decode_cond] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv) THEN
  REWRITE_TAC[] THEN
  step_eval [x64_relative] THEN
  REWRITE_TAC[x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv) THEN
  REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 116) (CONS (B8 36) tail)) =
     w64_add (w64_offset p 2) (W64 36)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_guard_if_zero; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_GUARD_IF_ZERO_TARGET));
    REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Part 4: Guard Branch Targets, Accept Equivalence & Stack Safety           *)
(* ------------------------------------------------------------------------- *)
let X64_GUARD_PC = prove
 (`!bias.
     w64_offset (x64_print_pc bias) 19 = W64 (1499827 + bias) /\
     w64_add (w64_offset (x64_print_pc bias) 19) (W64 36) = W64 (1499863 + bias)`,
  GEN_TAC THEN
  REWRITE_TAC[x64_print_pc; X64_W64_OFFSET_W64; W64_ADD_W64] THEN
  CONJ_TAC THEN AP_TERM_TAC THENL
   [SUBGOAL_THEN `(1499808 + bias) + 19 = (1499808 + 19) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
    SUBGOAL_THEN `((1499808 + bias) + 19) + 36 = (1499808 + 19 + 36) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV]]);;

let X64_GUARD_SELECTS_ACCEPT = prove
 (`!bias x y.
     x64_guard_dest bias x y = W64 (1499863 + bias) <=>
     y = W64 0 /\ x = CHECKER_ACCEPT`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_guard_dest] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[W64_EQ_IFF; U64_W64] THEN DISCH_TAC THEN
  MP_TAC (SPECL [`WORD64_MOD`; `1499827`; `1499863`; `bias:num`] MOD_ADD_CANCEL_SMALL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
      ONCE_REWRITE_TAC[ADD_SYM] THEN FIRST_ASSUM ACCEPT_TAC];
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]]);;

let X64_GUARD_PUSH_PRESERVES_BYTES = prove
 (`!bias sp d.
     2642696 + bias <= sp /\
     sp + 384 < WORD64_MOD /\
     x64_regs d RSP = W64 (sp + 384) /\
     x64_bytes_at (x64_dmem d) (x64_print_pc bias) x64_guard_bytes ==>
     x64_bytes_at (x64_dmem (x64_guard_saved d)) (x64_print_pc bias) x64_guard_bytes`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[X64_BYTES_AT_INDEX] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `i < 19` ASSUME_TAC THENL
   [MP_TAC (ASSUME `i < LENGTH x64_guard_bytes`) THEN
    REWRITE_TAC[x64_guard_bytes; x64_guard_save_rax; x64_guard_accept_imm;
                x64_guard_xor_first; x64_guard_or_second; x64_guard_if_zero;
                MAP; APPEND; LENGTH] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[x64_guard_saved; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[x64_set_reg; x64_set_mem; x64_dmem; X64_MAIN_TAIL_PUSH_SP] THEN
  SUBGOAL_THEN
    `x64_store 8 (x64_dmem d) (W64 (sp + 376)) (U64 (x64_regs d RAX))
       (w64_offset (x64_print_pc bias) i) =
     x64_dmem d (w64_offset (x64_print_pc bias) i)` SUBST1_TAC THENL
   [MATCH_MP_TAC X64_STORE_OUTSIDE THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    DISCH_THEN (fun heq ->
      MP_TAC (AP_TERM `U64` heq) THEN
      REWRITE_TAC[x64_print_pc; X64_W64_OFFSET_W64; U64_W64] THEN
      SUBGOAL_THEN `((1499808 + bias) + i) < WORD64_MOD` ASSUME_TAC THENL
       [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `sp:num` THEN CONJ_TAC THENL
         [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2642696 + bias` THEN CONJ_TAC THENL
           [SUBGOAL_THEN `(1499808 + bias) + i = (1499808 + i) + bias` SUBST1_TAC THENL
             [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
              REWRITE_TAC[LT_ADD_RCANCEL] THEN MATCH_MP_TAC LT_TRANS THEN
              EXISTS_TAC `1499808 + 19` THEN ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN
              CONV_TAC NUM_REDUCE_CONV];
            FIRST_ASSUM ACCEPT_TAC];
          MATCH_MP_TAC LT_IMP_LE THEN MATCH_MP_TAC LET_TRANS THEN
          EXISTS_TAC `sp + 384` THEN ASM_REWRITE_TAC[LE_ADD]];
        ALL_TAC] THEN
      SUBGOAL_THEN `(sp + 376) + j < WORD64_MOD` ASSUME_TAC THENL
       [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 384` THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[GSYM ADD_ASSOC; LT_ADD_LCANCEL] THEN
        SUBGOAL_THEN `384 = 376 + 8` SUBST1_TAC THENL
         [CONV_TAC NUM_REDUCE_CONV; ASM_REWRITE_TAC[LT_ADD_LCANCEL]];
        ALL_TAC] THEN
      ASM_SIMP_TAC[MOD_LT] THEN DISCH_TAC THEN
      SUBGOAL_THEN `(1499808 + bias) + i < (sp + 376) + j` MP_TAC THENL
       [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `sp:num` THEN CONJ_TAC THENL
         [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2642696 + bias` THEN CONJ_TAC THENL
           [SUBGOAL_THEN `(1499808 + bias) + i = (1499808 + i) + bias` SUBST1_TAC THENL
             [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
              REWRITE_TAC[LT_ADD_RCANCEL] THEN MATCH_MP_TAC LT_TRANS THEN
              EXISTS_TAC `1499808 + 19` THEN ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN
              CONV_TAC NUM_REDUCE_CONV];
            FIRST_ASSUM ACCEPT_TAC];
          REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD]];
        ASM_REWRITE_TAC[LT_REFL]]);
    MP_TAC (REWRITE_RULE[X64_BYTES_AT_INDEX]
      (ASSUME `x64_bytes_at (x64_dmem d) (x64_print_pc bias) x64_guard_bytes`)) THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Part 5: Five Concrete Numeric Guard Steps & End-to-End 5-Step Execution   *)
(* ------------------------------------------------------------------------- *)
let X64_NUMERIC_GUARD_STEP_PUSH = prove
 (`!p d old P.
     x64_bytes_at (x64_dmem d) p x64_guard_save_rax /\
     x64_load 8 (x64_dmem d) (w64_sub (x64_regs d RSP) (W64 8)) = SOME old /\
     P (MK_x64_state (x64_guard_saved d) (w64_offset p 1)) ==>
     x64_numeric_step x64_numeric_decode x64_numeric_target P (MK_x64_state d p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?rest. x64_current_bytes (x64_dmem d) p 15 = APPEND x64_guard_save_rax rest`
    (X_CHOOSE_THEN `rest:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_guard_save_rax; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_GUARD_PUSH_RAX; x64_interp_all; x64_read_op_all;
                  X64_READ_REG64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[x64_write_mem_all] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  MP_TAC (ASSUME `(P:x64_state->bool) (MK_x64_state (x64_guard_saved d) (w64_offset p 1))`) THEN
  REWRITE_TAC[x64_guard_saved; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV));;

let X64_NUMERIC_GUARD_STEP_IMM = prove
 (`!p d P.
     x64_bytes_at (x64_dmem d) p x64_guard_accept_imm /\
     P (MK_x64_state (x64_set_reg d RAX CHECKER_ACCEPT) (w64_offset p 10)) ==>
     x64_numeric_step x64_numeric_decode x64_numeric_target P (MK_x64_state d p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?rest. x64_current_bytes (x64_dmem d) p 15 = APPEND x64_guard_accept_imm rest`
    (X_CHOOSE_THEN `rest:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_guard_accept_imm; MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_GUARD_ACCEPT_IMM; x64_interp_all; x64_read_op_all;
                  X64_WRITE_REG64] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  FIRST_ASSUM ACCEPT_TAC);;

let X64_NUMERIC_GUARD_STEP_XOR = prove
 (`!p d P.
     x64_bytes_at (x64_dmem d) p x64_guard_xor_first /\
     (!af. P (MK_x64_state
                (x64_set_reg
                   (x64_set_flags d (x64_flags_from_result (w64_xor (x64_regs d RAX) (x64_regs d RDI)) F af F))
                   RAX (w64_xor (x64_regs d RAX) (x64_regs d RDI)))
                (w64_offset p 3))) ==>
     x64_numeric_step x64_numeric_decode x64_numeric_target P (MK_x64_state d p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?rest. x64_current_bytes (x64_dmem d) p 15 = APPEND x64_guard_xor_first rest`
    (X_CHOOSE_THEN `rest:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_guard_xor_first; MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_GUARD_XOR_FIRST; x64_interp_all; X64_READ_REG64;
                  x64_read_op_all; X64_WRITE_REG64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  X_GEN_TAC `af:bool` THEN
  REWRITE_TAC[X64_WRITE_REG64] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  FIRST_X_ASSUM MATCH_ACCEPT_TAC);;

let X64_NUMERIC_GUARD_STEP_OR = prove
 (`!p d P.
     x64_bytes_at (x64_dmem d) p x64_guard_or_second /\
     (!af. P (MK_x64_state
                (x64_set_reg
                   (x64_set_flags d (x64_flags_from_result (w64_or (x64_regs d RAX) (x64_regs d RSI)) F af F))
                   RAX (w64_or (x64_regs d RAX) (x64_regs d RSI)))
                (w64_offset p 3))) ==>
     x64_numeric_step x64_numeric_decode x64_numeric_target P (MK_x64_state d p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?rest. x64_current_bytes (x64_dmem d) p 15 = APPEND x64_guard_or_second rest`
    (X_CHOOSE_THEN `rest:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_guard_or_second; MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_GUARD_OR_SECOND; x64_interp_all; X64_READ_REG64;
                  x64_read_op_all; X64_WRITE_REG64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  X_GEN_TAC `af:bool` THEN
  REWRITE_TAC[X64_WRITE_REG64] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  FIRST_X_ASSUM MATCH_ACCEPT_TAC);;

let X64_NUMERIC_GUARD_STEP_JE = prove
 (`!p d P.
     x64_bytes_at (x64_dmem d) p x64_guard_if_zero /\
     P (MK_x64_state d (if fl_zf (x64_stat d) then w64_add (w64_offset p 2) (W64 36)
                        else w64_offset p 2)) ==>
     x64_numeric_step x64_numeric_decode x64_numeric_target P (MK_x64_state d p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?rest. x64_current_bytes (x64_dmem d) p 15 = APPEND x64_guard_if_zero rest`
    (X_CHOOSE_THEN `rest:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_guard_if_zero; MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_GUARD_IF_ZERO; x64_interp_all; x64_test_cond;
                  LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_GUARD_IF_ZERO_TARGET] THEN
  COND_CASES_TAC THEN
  POP_ASSUM (fun hc ->
    ACCEPT_TAC (REWRITE_RULE[hc]
      (ASSUME `(P:x64_state->bool) (MK_x64_state d
        (if fl_zf (x64_stat d) then w64_add (w64_offset p 2) (W64 36) else w64_offset p 2))`)))) ;;

let X64_LEN_GUARD_SAVE_RAX = prove
 (`LENGTH x64_guard_save_rax = 1`,
  REWRITE_TAC[x64_guard_save_rax; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;
let X64_LEN_GUARD_ACCEPT_IMM = prove
 (`LENGTH x64_guard_accept_imm = 10`,
  REWRITE_TAC[x64_guard_accept_imm; MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;
let X64_LEN_GUARD_XOR_FIRST = prove
 (`LENGTH x64_guard_xor_first = 3`,
  REWRITE_TAC[x64_guard_xor_first; MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;
let X64_LEN_GUARD_OR_SECOND = prove
 (`LENGTH x64_guard_or_second = 3`,
  REWRITE_TAC[x64_guard_or_second; MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;

(* End-to-end 5-step concrete byte-level print_verdict guard capstone *)
let X64_NUMERIC_PRINT_GUARD_EXEC = prove
 (`!bias sp d old Q.
     2642696 + bias <= sp /\
     sp + 384 < WORD64_MOD /\
     x64_regs d RSP = W64 (sp + 384) /\
     x64_load 8 (x64_dmem d) (W64 (sp + 376)) = SOME old /\
     x64_bytes_at (x64_dmem d) (x64_print_pc bias) x64_guard_bytes /\
     (!out.
        x64_regs out RDI = x64_regs d RDI /\
        x64_regs out RSI = x64_regs d RSI /\
        x64_regs out RSP = W64 (sp + 376) ==>
        Q (MK_x64_state out (x64_guard_dest bias (x64_regs d RDI) (x64_regs d RSI)))) ==>
     x64_terminates (x64_numeric_step x64_numeric_decode x64_numeric_target) Q
       (MK_x64_state d (x64_print_pc bias))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
    `x64_bytes_at (x64_dmem (x64_guard_saved d)) (x64_print_pc bias) x64_guard_bytes`
    ASSUME_TAC THENL
   [MATCH_MP_TAC X64_GUARD_PUSH_PRESERVES_BYTES THEN
    EXISTS_TAC `sp:num` THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_bytes_at (x64_dmem d) (x64_print_pc bias) x64_guard_save_rax`
    ASSUME_TAC THENL
   [MP_TAC (REWRITE_RULE[x64_guard_bytes; X64_BYTES_AT_APPEND]
      (ASSUME `x64_bytes_at (x64_dmem d) (x64_print_pc bias) x64_guard_bytes`)) THEN
    DISCH_THEN (fun h -> ACCEPT_TAC (CONJUNCT1 h));
    ALL_TAC] THEN
  MP_TAC (REWRITE_RULE[x64_guard_bytes; X64_BYTES_AT_APPEND; X64_W64_OFFSET_ADD;
                       X64_LEN_GUARD_SAVE_RAX; X64_LEN_GUARD_ACCEPT_IMM;
                       X64_LEN_GUARD_XOR_FIRST; X64_LEN_GUARD_OR_SECOND]
    (ASSUME `x64_bytes_at (x64_dmem (x64_guard_saved d)) (x64_print_pc bias) x64_guard_bytes`)) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
  (* Step 1: PUSH RAX *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_NUMERIC_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_NUMERIC_GUARD_STEP_PUSH THEN EXISTS_TAC `old:num` THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[X64_MAIN_TAIL_PUSH_SP];
    ALL_TAC] THEN
  (* Step 2: MOV RAX, CHECKER_ACCEPT *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_NUMERIC_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_NUMERIC_GUARD_STEP_IMM THEN CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  (* Step 3: XOR RAX, RDI *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_NUMERIC_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_NUMERIC_GUARD_STEP_XOR THEN CONJ_TAC THENL
   [REWRITE_TAC[x64_set_reg; x64_dmem; X64_W64_OFFSET_ADD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `af1:bool` THEN
  (* Step 4: OR RAX, RSI *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_NUMERIC_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_NUMERIC_GUARD_STEP_OR THEN CONJ_TAC THENL
   [REWRITE_TAC[x64_set_reg; x64_set_flags; x64_dmem; X64_W64_OFFSET_ADD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `af2:bool` THEN
  (* Step 5: JE +36 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_NUMERIC_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_NUMERIC_GUARD_STEP_JE THEN CONJ_TAC THENL
   [REWRITE_TAC[x64_set_reg; x64_set_flags; x64_dmem; X64_W64_OFFSET_ADD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* Postcondition at step 5 *)
  MATCH_MP_TAC X64_TERMINATES_BASE THEN
  REWRITE_TAC[X64_W64_OFFSET_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[X64_GUARD_PC; x64_set_reg; x64_set_flags; x64_stat; x64_regs; put_reg;
              x64_guard_saved; LET_DEF; LET_END_DEF; x64_set_mem;
              distinctness "reg16"; x64_flags_from_result; fl_zf] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[x64_set_reg; x64_set_flags; x64_set_mem; x64_regs; put_reg;
                  distinctness "reg16"; X64_MAIN_TAIL_PUSH_SP] THEN
  SUBGOAL_THEN `!w. U64 w = 0 <=> w = W64 0` (fun h -> REWRITE_TAC[h; W64_OR_XOR_ZERO_IFF]) THENL
   [GEN_TAC THEN REWRITE_TAC[W64_EQ_IFF; U64_W64; MOD_0]; ALL_TAC] THEN
  SUBGOAL_THEN
    `(if CHECKER_ACCEPT = x64_regs d RDI /\ x64_regs d RSI = W64 0
      then W64 (1499863 + bias) else W64 (1499827 + bias)) =
     x64_guard_dest bias (x64_regs d RDI) (x64_regs d RSI)` SUBST1_TAC THENL
   [REWRITE_TAC[x64_guard_dest] THEN
    ASM_CASES_TAC `x64_regs d RSI = W64 0` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `x64_regs d RDI = CHECKER_ACCEPT` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(CHECKER_ACCEPT = x64_regs d RDI)` (fun h -> REWRITE_TAC[h]) THEN
    DISCH_THEN (fun heq ->
      UNDISCH_TAC `~(x64_regs d RDI = CHECKER_ACCEPT)` THEN
      REWRITE_TAC[SYM heq]);
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[x64_set_reg; x64_set_flags; x64_set_mem; x64_regs; put_reg] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[distinctness "reg16"] THEN
    REWRITE_TAC[x64_guard_saved; LET_DEF; LET_END_DEF; x64_set_reg; x64_set_mem; x64_regs; put_reg] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    ASM_REWRITE_TAC[distinctness "reg16"; X64_MAIN_TAIL_PUSH_SP]]);;

(* ------------------------------------------------------------------------- *)
(* Closedness and axiom self-audit                                           *)
(* ------------------------------------------------------------------------- *)
let x64_numeric_print_guard_theorems =
 [ "X64_W64_OFFSET_ADD", X64_W64_OFFSET_ADD;
   "X64_BYTES_AT_APPEND", X64_BYTES_AT_APPEND;
   "X64_DECODE_MOVE_VALUE", X64_DECODE_MOVE_VALUE;
   "X64_DECODE_MOVE_STATUS", X64_DECODE_MOVE_STATUS;
   "X64_NUMERIC_MOVE_STEP", X64_NUMERIC_MOVE_STEP;
   "X64_NUMERIC_MAIN_MOVES_STEP2", X64_NUMERIC_MAIN_MOVES_STEP2;
   "X64_DECODE_GUARD_PUSH_RAX", X64_DECODE_GUARD_PUSH_RAX;
   "X64_DECODE_GUARD_ACCEPT_IMM", X64_DECODE_GUARD_ACCEPT_IMM;
   "X64_DECODE_GUARD_XOR_FIRST", X64_DECODE_GUARD_XOR_FIRST;
   "X64_DECODE_GUARD_OR_SECOND", X64_DECODE_GUARD_OR_SECOND;
   "X64_GUARD_IF_ZERO_TARGET", X64_GUARD_IF_ZERO_TARGET;
   "X64_DECODE_GUARD_IF_ZERO", X64_DECODE_GUARD_IF_ZERO;
   "X64_GUARD_PC", X64_GUARD_PC;
   "X64_GUARD_SELECTS_ACCEPT", X64_GUARD_SELECTS_ACCEPT;
   "X64_GUARD_PUSH_PRESERVES_BYTES", X64_GUARD_PUSH_PRESERVES_BYTES;
   "X64_NUMERIC_GUARD_STEP_PUSH", X64_NUMERIC_GUARD_STEP_PUSH;
   "X64_NUMERIC_GUARD_STEP_IMM", X64_NUMERIC_GUARD_STEP_IMM;
   "X64_NUMERIC_GUARD_STEP_XOR", X64_NUMERIC_GUARD_STEP_XOR;
   "X64_NUMERIC_GUARD_STEP_OR", X64_NUMERIC_GUARD_STEP_OR;
   "X64_NUMERIC_GUARD_STEP_JE", X64_NUMERIC_GUARD_STEP_JE;
   "X64_NUMERIC_PRINT_GUARD_EXEC", X64_NUMERIC_PRINT_GUARD_EXEC ];;

let () =
  List.iter
    (fun (name, th) ->
      if hyp th <> [] || frees (concl th) <> [] then
        failwith ("Non-closed X64 numeric print guard theorem: " ^ name);
      Printf.printf "[X64 NUMERIC PRINT GUARD VERIFIED] %s\n%!" name)
    x64_numeric_print_guard_theorems;
  if List.length (axioms ()) <> 3 then
    failwith "Unexpected HOL Light axiom count in x64_numeric_print_guard";;
