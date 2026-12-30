(* ========================================================================= *)
(* x64_numeric_main_read_loop.ml: Faithful HOL Light port of                 *)
(* `X64MainReadNop.v`, `X64MainReadFallback.v`, `X64MainReadSize.v`,         *)
(* `X64MainReadMalloc.v`, `X64MainReadStart.v`, `X64MainReadRequest.v`,      *)
(* `X64MainReadEntry.v`, `X64MainReadChain.v`, `X64MainReadBytes.v`,         *)
(* `X64MainReadEOF.v`, `X64MainReadBack.v`, `X64MainReadStep.v`,             *)
(* `X64MainReadLoop.v`, `X64MainGrowCode.v`, `X64MainGrowCall.v`,            *)
(* `X64MainGrowBranch.v`, `X64MainGrowReturn.v`, `X64MainGrowNext.v`,        *)
(* `X64MainGrowLoop.v`, and `X64MainReadComplete.v` over genuine             *)
(* fixed-width `word64`/`byte8` and the concrete label-free x86-64 byte      *)
(* machine (`x64_read_step`).                                                *)
(*                                                                           *)
(* Proves the complete concrete buffered-read fallback path:                 *)
(*   second `fstat` -> capacity choice -> `malloc` -> null check -> 14-byte  *)
(*   NOP -> dynamic `read` loop with exact-fill `realloc` doubling -> EOF -> *)
(*   `close` (`X64_MAIN_FALLBACK_TO_CLOSE`).                                 *)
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
open X64_trampoline_exit;;
open X64_call_hoare;;
open X64_memory_frames;;
open Agua_checker_abi_result;;
open Agua_arena_pool;;
open X64_elf_sparse;;
open X64_code_overlay;;
open X64_loaded_execution;;
open X64_numeric_execution;;
open X64_sized_host;;
open X64_decode_checker;;
open X64_elf_checker_exec;;
open X64_elf_relocations;;
open X64_elf_main_call;;
open X64_numeric_output_return;;
open X64_numeric_output_plt;;
open X64_numeric_main_tail_elf;;
open X64_numeric_output_tagged;;
open X64_numeric_main_prologue;;
open X64_numeric_main_loops;;
open X64_numeric_main_argv_strtol;;
open X64_numeric_main_fstat;;
open X64_numeric_main_map_close;;
open X64_numeric_main_region_setup;;
open X64_numeric_main_region_loop;;

let step_eval_rd = X64_numeric_output_tagged.step_eval_t;;
let tail_decode_eval_rd = X64_numeric_output_tagged.tail_decode_eval_t;;
let extra_eval_rd = X64_numeric_output_tagged.extra_eval_t;;
let unsigned_le_conv_rd = X64_numeric_output_tagged.unsigned_le_conv_t;;
let el_num_conv_rd = X64_numeric_main_region_setup.el_num_conv_rs;;

let X64_STAT_SET_REG = prove
 (`!d r v. x64_stat (x64_set_reg d r v) = x64_stat d`,
  REWRITE_TAC[x64_set_reg; x64_stat]);;

let X64_STAT_SET_FLAGS = prove
 (`!d f. x64_stat (x64_set_flags d f) = f`,
  REWRITE_TAC[x64_set_flags; x64_stat]);;

let X64_TERMINATES_WEAKEN = prove
 (`!step P Q s.
     (!u. P u ==> Q u) /\ x64_terminates step P s ==>
     x64_terminates step Q s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC X64_TERMINATES_BIND THEN
  EXISTS_TAC `P:x64_state->bool` THEN CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `u:x64_state` THEN BETA_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC X64_TERMINATES_BASE THEN FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let X64_STATE_ETA = prove
 (`!u. MK_x64_state (x64_machine u) (x64_pc u) = u`,
  GEN_TAC THEN MP_TAC (ISPEC `u:x64_state` (cases "x64_state")) THEN
  DISCH_THEN (X_CHOOSE_THEN `d:x64_data` (X_CHOOSE_THEN `p:word64` SUBST1_TAC)) THEN
  REWRITE_TAC[x64_machine; x64_pc]);;

(* ------------------------------------------------------------------------- *)
(* Part 1: `X64MainReadNop.v` — 14-byte NOP Extension `x64_read_step`        *)
(* ------------------------------------------------------------------------- *)
let x64_read_padding = new_definition
 `x64_read_padding : byte8 list =
    MAP B8 [102; 102; 102; 102; 102; 46; 15; 31; 132; 0; 0; 0; 0; 0]`;;

let x64_is_mem_rm = new_recursive_definition x64_rm_RECURSION
 `(x64_is_mem_rm (XReg r) <=> F) /\
  (x64_is_mem_rm (XMem a) <=> T)`;;

let x64_padding14 = new_definition
 `x64_padding14 (xs:byte8 list) : bool =
    match xs with
    | CONS a (CONS b (CONS c (CONS d (CONS e (CONS cs (CONS esc (CONS op tail))))))) ->
        U8 a = 102 /\ U8 b = 102 /\ U8 c = 102 /\ U8 d = 102 /\
        U8 e = 102 /\ U8 cs = 46 /\ U8 esc = 15 /\ U8 op = 31 /\
        (match x64_decode_rm 0 tail with
         | NONE -> F
         | SOME (r, rm, w) -> r = RAX /\ x64_is_mem_rm rm /\ w = 6)
    | _ -> F`;;

let x64_read_fresh = new_definition
 `x64_read_fresh (p:word64) (xs:byte8 list) <=>
    x64_caller_fresh p xs /\ x64_decode_compare xs = NONE`;;

let x64_read_step = new_definition
 `x64_read_step (Q:x64_state->bool) (s:x64_state) <=>
    let p = x64_pc s in
    let d = x64_machine s in
    let xs = x64_current_bytes (x64_dmem d) p 15 in
    x64_caller_step Q s \/
    (x64_read_fresh p xs /\ x64_padding14 xs /\ Q (MK_x64_state d (w64_offset p 14)))`;;

let X64_READ_STEP_MONO = prove
 (`!P Q. (!t. P t ==> Q t) ==> (!s. x64_read_step P s ==> x64_read_step Q s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `s:x64_state` THEN
  REWRITE_TAC[x64_read_step; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  DISCH_THEN (DISJ_CASES_THEN ASSUME_TAC) THENL
   [DISJ1_TAC THEN MATCH_MP_TAC (SPEC `s:x64_state` (MATCH_MP X64_CALLER_STEP_MONO (ASSUME `!t:x64_state. P t ==> Q t`))) THEN
    FIRST_ASSUM ACCEPT_TAC;
    DISJ2_TAC THEN
    POP_ASSUM (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let X64_READ_STEP_LIFT_CALLER = prove
 (`!Q s. x64_caller_step Q s ==> x64_read_step Q s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_read_step; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN DISCH_TAC THEN DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_READ_TERMINATES_LIFT_CALLER = prove
 (`!Q s. x64_terminates x64_caller_step Q s ==> x64_terminates x64_read_step Q s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_terminates] THEN DISCH_THEN (fun hterm ->
    X_GEN_TAC `R:x64_state->bool` THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    MATCH_MP_TAC (SPEC `R:x64_state->bool` hterm) THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `u:x64_state` THEN BETA_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC X64_READ_STEP_LIFT_CALLER THEN FIRST_ASSUM ACCEPT_TAC]));;

let X64_READ_TERMINATES_LIFT_CLOSE = prove
 (`!Q s. x64_terminates x64_close_step Q s ==> x64_terminates x64_read_step Q s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC X64_READ_TERMINATES_LIFT_CALLER THEN
  MATCH_MP_TAC X64_CALLER_TERMINATES_LIFT_CLOSE THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_READ_TERMINATES_LIFT_MAP = prove
 (`!Q s. x64_terminates x64_map_step Q s ==> x64_terminates x64_read_step Q s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC X64_READ_TERMINATES_LIFT_CLOSE THEN
  MATCH_MP_TAC X64_CLOSE_TERMINATES_LIFT_MAP THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_READ_TERMINATES_LIFT_TEST = prove
 (`!Q s. x64_terminates x64_test_step Q s ==> x64_terminates x64_read_step Q s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC X64_READ_TERMINATES_LIFT_MAP THEN
  MATCH_MP_TAC X64_MAP_TERMINATES_LIFT_ARGV THEN
  MATCH_MP_TAC X64_ARGV_TERMINATES_LIFT_TEST THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_READ_TERMINATES_LIFT_OUTPUT = prove
 (`!Q s. x64_terminates x64_output_step Q s ==> x64_terminates x64_read_step Q s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC X64_READ_TERMINATES_LIFT_CALLER THEN
  MATCH_MP_TAC X64_CALLER_TERMINATES_LIFT_OUTPUT THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_READ_FRESH_PADDING = prove
 (`!p tail. x64_read_fresh p (APPEND x64_read_padding tail)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_read_fresh; x64_caller_fresh; x64_close_fresh; x64_map_fresh; x64_read_padding] THEN
  REPEAT CONJ_TAC THENL
   [tail_decode_eval_rd;
    extra_eval_rd;
    REWRITE_TAC[x64_decode_dec64; MAP; APPEND] THEN step_eval_rd [];
    REWRITE_TAC[x64_decode_test32; MAP; APPEND] THEN step_eval_rd [];
    REWRITE_TAC[x64_decode_dec32; MAP; APPEND] THEN step_eval_rd [];
    REWRITE_TAC[x64_decode_scalar; MAP; APPEND] THEN step_eval_rd [];
    REWRITE_TAC[x64_decode_close; MAP; APPEND] THEN step_eval_rd [];
    REWRITE_TAC[x64_decode_compare; MAP; APPEND] THEN step_eval_rd []]);;

let X64_PADDING14_MATCH = prove
 (`!tail. x64_padding14 (APPEND x64_read_padding tail)`,
  GEN_TAC THEN REWRITE_TAC[x64_padding14; x64_read_padding; MAP; APPEND] THEN
  step_eval_rd [x64_decode_rm; x64_decode_sib; x64_decode_base; x64_decode_disp;
                x64_sib_scale; x64_rex_field; x64_middle_field; x64_reg_of] THEN
  CONV_TAC (TOP_DEPTH_CONV el_num_conv_rd) THEN
  step_eval_rd [x64_decode_sib; x64_decode_base; x64_decode_disp;
                x64_sib_scale; x64_rex_field; x64_middle_field; x64_reg_of;
                x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (TOP_DEPTH_CONV el_num_conv_rd) THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rd) THEN
  step_eval_rd [x64_is_mem_rm]);;

let X64_READ_NOP_STEP = prove
 (`!bias d Q.
     x64_bytes_at (x64_dmem d) (W64 (1498578 + bias)) x64_read_padding /\
     Q (MK_x64_state d (W64 (1498592 + bias))) ==>
     x64_terminates x64_read_step Q (MK_x64_state d (W64 (1498578 + bias)))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_READ_STEP_MONO; ALL_TAC] THEN
  SUBGOAL_THEN `?rest. x64_current_bytes (x64_dmem d) (W64 (1498578 + bias)) 15 = APPEND x64_read_padding rest`
    (X_CHOOSE_THEN `rest:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[x64_read_padding; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_read_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN DISJ2_TAC THEN
  ASM_REWRITE_TAC[X64_READ_FRESH_PADDING; X64_PADDING14_MATCH; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  MATCH_MP_TAC X64_TERMINATES_BASE THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Part 2: `X64MainReadFallback.v` — Second `fstat` Request (`1498498`)      *)
(* ------------------------------------------------------------------------- *)
let x64_save_path        = new_definition `x64_save_path        : byte8 list = MAP B8 [76; 137; 227]`;;
let x64_second_ptr       = new_definition `x64_second_ptr       : byte8 list = MAP B8 [72; 141; 180; 36; 184; 0; 0; 0]`;;
let x64_second_disp      = new_definition `x64_second_disp      : byte8 list = MAP B8 [220; 80; 17; 0]`;;
let x64_second_call_code = new_definition `x64_second_call_code : byte8 list = CONS (B8 232) x64_second_disp`;;

let x64_fallback_text = new_definition
 `x64_fallback_text : byte8 list =
    APPEND x64_save_path (APPEND x64_second_ptr (APPEND x64_copy_descriptor x64_second_call_code))`;;

let x64_fallback_at = new_definition
 `x64_fallback_at (m:word64->byte8 option) (bias:num) <=>
    x64_bytes_at m (W64 (1498498 + bias)) x64_fallback_text`;;

let X64_LEN_FALLBACK_TEXT = prove
 (`LENGTH x64_fallback_text = 18`,
  REWRITE_TAC[x64_fallback_text; x64_save_path; x64_second_ptr; x64_copy_descriptor;
              x64_second_call_code; x64_second_disp; LENGTH_APPEND; LENGTH_MAP; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X64_ELF_EMBEDDED_FALLBACK_TEXT = prove
 (`!f bias value old.
     elf_file_at f 1494402 x64_fallback_text /\ 2642696 + bias < WORD64_MOD ==>
     x64_fallback_at (elf_install_image f bias elf_checker_relocations value old) bias`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x64_fallback_at] THEN
  SUBGOAL_THEN `W64 (1498498 + bias) = W64 ((1494402 + 4096) + bias)` SUBST1_TAC THENL
   [AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC X64_ELF_EMBEDDED_EXEC_SLICE THEN
    ASM_REWRITE_TAC[X64_LEN_FALLBACK_TEXT] THEN CONV_TAC NUM_REDUCE_CONV]);;

let X64_FALLBACK_SLICES = prove
 (`!m bias.
     x64_fallback_at m bias ==>
     x64_bytes_at m (W64 (1498498 + bias)) x64_save_path /\
     x64_bytes_at m (W64 (1498501 + bias)) x64_second_ptr /\
     x64_bytes_at m (W64 (1498509 + bias)) x64_copy_descriptor /\
     x64_bytes_at m (W64 (1498511 + bias)) x64_second_call_code`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_fallback_at; x64_fallback_text] THEN DISCH_TAC THEN
  let sl th =
    MP_TAC (MATCH_MP (fst (EQ_IMP_RULE (SPEC_ALL X64_BYTES_AT_APPEND))) th) THEN
    REWRITE_TAC[x64_save_path; x64_second_ptr; x64_copy_descriptor; x64_second_call_code;
                x64_second_disp; LENGTH_APPEND; LENGTH_MAP; LENGTH; X64_W64_SITE_OFFSET] THEN
    CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) in
  POP_ASSUM sl THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC sl) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC sl) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_DECODE_SAVE_PATH = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_save_path tail) = SOME (XMov64 (XReg RBX) (XRM (XReg R12)), 3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_save_path] THEN tail_decode_eval_rd);;

let X64_DECODE_SECOND_PTR = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_second_ptr tail) = SOME (XLea RSI (MK_addr RSP NONE (W64 184)), 8)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_second_ptr] THEN tail_decode_eval_rd);;

let X64_SECOND_CALL_TARGET = prove
 (`!p tail. x64_numeric_target p (APPEND x64_second_call_code tail) = w64_add (w64_offset p 5) (W64 1134812)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_target; x64_second_call_code; x64_second_disp; MAP; APPEND] THEN
  step_eval_rd [x64_displacement_target; x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rd) THEN step_eval_rd []);;

let X64_DECODE_SECOND_CALL = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_second_call_code tail) = SOME (XCall [], 5)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_second_call_code; x64_second_disp; MAP; APPEND] THEN
  step_eval_rd [x64_decode_at; x64_relative; x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv_rd) THEN REWRITE_TAC[] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rd) THEN step_eval_rd [] THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 232) (CONS (B8 220) (CONS (B8 80) (CONS (B8 17) (CONS (B8 0) tail))))) =
     w64_add (w64_offset p 5) (W64 1134812)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_second_call_code; x64_second_disp; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_SECOND_CALL_TARGET));
    REWRITE_TAC[]]);;

let x64_second_named = new_definition
 `x64_second_named (d:x64_data) : x64_data = x64_set_reg d RBX (x64_regs d R12)`;;

let x64_second_pointing = new_definition
 `x64_second_pointing (d:x64_data) : x64_data =
    x64_set_reg (x64_second_named d) RSI (w64_offset (x64_regs d RSP) 184)`;;

let x64_second_call_state = new_definition
 `x64_second_call_state (bias:num) (d:x64_data) : x64_data =
    x64_call_state (x64_copied_fd (x64_second_pointing d)) (W64 (1498516 + bias))`;;

let x64_second_request = new_definition
 `x64_second_request (bias:num) (sp:num) (jobs:word64) (path:word64) (desc:word64) (out:x64_data) <=>
    x64_regs out RDI = W64 (x64_lo32 (U64 desc)) /\
    x64_regs out RSI = W64 (sp + 192) /\
    x64_regs out RBX = path /\
    x64_regs out RBP = desc /\
    x64_regs out RSP = W64 sp /\
    x64_load 8 (x64_dmem out) (x64_regs out RSP) = SOME (U64 (W64 (1498516 + bias))) /\
    x64_load 8 (x64_dmem out) (W64 (sp + 40)) = SOME (U64 jobs)`;;

let x64_buffer_frame = new_definition
 `x64_buffer_frame (bias:num) (sp:num) (sent:x64_data) (stop:x64_data) (p:word64) <=>
    x64_ret_frame bias sent stop p /\
    x64_regs stop RBP = x64_regs sent RBP /\
    x64_regs stop RBX = x64_regs sent RBX /\
    x64_load 8 (x64_dmem stop) (W64 (sp + 40)) = x64_load 8 (x64_dmem sent) (W64 (sp + 40))`;;

let X64_MAIN_FALLBACK_RUN = prove
 (`!bias d Q.
     x64_fallback_at (x64_dmem d) bias /\
     (?v. x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME v) /\
     Q (MK_x64_state (x64_second_call_state bias d) (W64 (2633328 + bias))) ==>
     x64_terminates x64_read_step Q (MK_x64_state d (W64 (1498498 + bias)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (X_CHOOSE_THEN `old:num` ASSUME_TAC) ASSUME_TAC)) THEN
  MATCH_MP_TAC X64_READ_TERMINATES_LIFT_OUTPUT THEN
  MP_TAC (MATCH_MP X64_FALLBACK_SLICES (ASSUME `x64_fallback_at (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* Step 1: mov rbx, r12 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r1. x64_current_bytes (x64_dmem d) (W64 (1498498 + bias)) 15 = APPEND x64_save_path r1`
    (X_CHOOSE_THEN `r1:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[x64_save_path; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_SAVE_PATH; x64_interp_all; x64_read_op_all; x64_read_rm_all;
                  X64_READ_REG64; X64_WRITE_REG64; X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN REWRITE_TAC[GSYM x64_second_named] THEN
  (* Step 2: lea rsi, [rsp + 184] *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r2. x64_current_bytes (x64_dmem (x64_second_named d)) (W64 (1498501 + bias)) 15 = APPEND x64_second_ptr r2`
    (X_CHOOSE_THEN `r2:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [REWRITE_TAC[x64_second_named; X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_second_ptr; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_SECOND_PTR; x64_interp_all; x64_eval_addr;
                  x64_second_named; X64_REGS_SET_REG; distinctness "reg16";
                  U64_W64; WORD64_MOD; ADD_CLAUSES; X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM w64_offset; GSYM x64_second_named; GSYM x64_second_pointing] THEN
  (* Step 3: mov edi, ebp *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r3. x64_current_bytes (x64_dmem (x64_second_pointing d)) (W64 (1498509 + bias)) 15 = APPEND x64_copy_descriptor r3`
    (X_CHOOSE_THEN `r3:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [REWRITE_TAC[x64_second_pointing; x64_second_named; X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_copy_descriptor; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_COPY_DESCRIPTOR; x64_interp_all; x64_read_rm_all;
                  X64_MOV32_REG_EBP; X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM x64_low_reg; GSYM x64_copied_fd] THEN
  (* Step 4: call fstat@PLT *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r4. x64_current_bytes (x64_dmem (x64_copied_fd (x64_second_pointing d))) (W64 (1498511 + bias)) 15 = APPEND x64_second_call_code r4`
    (X_CHOOSE_THEN `r4:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [REWRITE_TAC[x64_copied_fd; x64_second_pointing; x64_second_named; X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_second_call_code; x64_second_disp; LENGTH; LENGTH_MAP] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_SECOND_CALL; X64_SECOND_CALL_TARGET; x64_interp_all;
                  x64_write_mem_all; x64_call_sp; x64_copied_fd;
                  x64_second_pointing; x64_second_named; X64_DMEM_SET_REG; X64_REGS_SET_REG;
                  distinctness "reg16"; X64_W64_SITE_OFFSET; W64_ADD_W64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `x64_load 8 (x64_dmem d) (w64_sub (x64_regs d RSP) (W64 8)) = SOME old` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[X64_W64_SUB_8] THEN ASM_REWRITE_TAC[GSYM x64_call_sp]; ALL_TAC] THEN
  REWRITE_TAC[] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  SUBGOAL_THEN `W64 ((1498516 + bias) + 1134812) = W64 (2633328 + bias)` SUBST1_TAC THENL
   [AP_TERM_TAC THEN SUBGOAL_THEN `(1498516 + bias) + 1134812 = (1498516 + 1134812) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  MATCH_MP_TAC X64_TERMINATES_BASE THEN
  SUBGOAL_THEN
    `x64_set_mem (x64_set_reg (x64_set_reg (x64_set_reg (x64_set_reg d RBX (x64_regs d R12))
       RSI (w64_offset (x64_regs d RSP) 184)) RDI (W64 (x64_low_reg (x64_set_reg (x64_set_reg d RBX (x64_regs d R12))
       RSI (w64_offset (x64_regs d RSP) 184)) RBP))) RSP (w64_sub (x64_regs d RSP) (W64 8)))
       (x64_store 8 (x64_dmem d) (w64_sub (x64_regs d RSP) (W64 8)) (U64 (W64 (1498516 + bias)))) =
     x64_second_call_state bias d` SUBST1_TAC THENL
   [REWRITE_TAC[x64_second_call_state; x64_call_state; x64_call_sp; x64_copied_fd;
                x64_second_pointing; x64_second_named; X64_DMEM_SET_REG; X64_REGS_SET_REG;
                distinctness "reg16"];
    FIRST_ASSUM ACCEPT_TAC]);;

let X64_MAIN_FALLBACK_REQUEST = prove
 (`!bias sp jobs path desc m d.
     2642696 + bias <= sp /\
     sp + 48 < WORD64_MOD /\
     x64_fallback_at m bias /\
     x64_fallback_state sp jobs path desc m d ==>
     x64_terminates x64_read_step
       (\u. x64_pc u = W64 (2633328 + bias) /\
            x64_second_request bias sp jobs path desc (x64_machine u) /\
            x64_dmem (x64_machine u) = x64_store 8 m (W64 sp) (U64 (W64 (1498516 + bias))) /\
            (!base_va xs. x64_bytes_at m (W64 (base_va + bias)) xs /\ base_va + LENGTH xs <= 2642696 ==>
              x64_bytes_at (x64_dmem (x64_machine u)) (W64 (base_va + bias)) xs))
       (MK_x64_state d (W64 (1498498 + bias)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_fallback_state] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))) THEN
  MATCH_MP_TAC X64_MAIN_FALLBACK_RUN THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  BETA_TAC THEN REWRITE_TAC[x64_pc; x64_machine] THEN
  SUBGOAL_THEN `x64_call_sp d = W64 sp` ASSUME_TAC THENL
   [REWRITE_TAC[x64_call_sp] THEN ASM_REWRITE_TAC[X64_W64_ADD_SUB_8; X64_W64_SUB_8]; ALL_TAC] THEN
  SUBGOAL_THEN `x64_dmem (x64_second_call_state bias d) = x64_store 8 m (W64 sp) (U64 (W64 (1498516 + bias)))`
    ASSUME_TAC THENL
   [REWRITE_TAC[x64_second_call_state; x64_call_state; x64_call_sp; x64_copied_fd;
                x64_second_pointing; x64_second_named; X64_DMEM_SET_MEM; X64_DMEM_SET_REG;
                X64_REGS_SET_REG; distinctness "reg16"] THEN
    ASM_REWRITE_TAC[X64_W64_SUB_8] THEN ASM_REWRITE_TAC[GSYM x64_call_sp];
    ALL_TAC] THEN
  SUBGOAL_THEN `sp + 8 < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 48` THEN
    ASM_REWRITE_TAC[LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[x64_second_request] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[x64_second_call_state; x64_call_state; x64_copied_fd; x64_second_pointing;
                  x64_second_named; x64_low_reg; X64_REGS_SET_MEM; X64_REGS_SET_REG; distinctness "reg16"] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[x64_second_call_state; x64_call_state; x64_copied_fd; x64_second_pointing;
                  x64_second_named; X64_REGS_SET_MEM; X64_REGS_SET_REG; distinctness "reg16"] THEN
      ASM_REWRITE_TAC[X64_W64_OFFSET_W64; GSYM ADD_ASSOC] THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[x64_second_call_state; x64_call_state; x64_copied_fd; x64_second_pointing;
                  x64_second_named; X64_REGS_SET_MEM; X64_REGS_SET_REG; distinctness "reg16"] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[x64_second_call_state; x64_call_state; x64_copied_fd; x64_second_pointing;
                  x64_second_named; X64_REGS_SET_MEM; X64_REGS_SET_REG; distinctness "reg16"] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[x64_second_call_state; x64_call_state; x64_call_sp; x64_copied_fd; x64_second_pointing;
                  x64_second_named; X64_REGS_SET_MEM; X64_REGS_SET_REG; distinctness "reg16"] THEN
      ASM_REWRITE_TAC[X64_W64_SUB_8] THEN ASM_REWRITE_TAC[GSYM x64_call_sp];
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `x64_regs (x64_second_call_state bias d) RSP = W64 sp` SUBST1_TAC THENL
       [REWRITE_TAC[x64_second_call_state; x64_call_state; x64_call_sp; x64_copied_fd; x64_second_pointing;
                    x64_second_named; X64_REGS_SET_MEM; X64_REGS_SET_REG; distinctness "reg16"] THEN
        ASM_REWRITE_TAC[X64_W64_SUB_8] THEN ASM_REWRITE_TAC[GSYM x64_call_sp];
        REWRITE_TAC[X64_LOAD_STORE_WORD]];
      ASM_REWRITE_TAC[] THEN
      TRANS_TAC EQ_TRANS `x64_load 8 m (W64 (sp + 40))` THEN CONJ_TAC THENL
       [MATCH_MP_TAC X64_STORE_PRESERVES_DISJOINT_WORD THEN
        MATCH_MP_TAC X64_APART_LOCALS THEN REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          REWRITE_TAC[GSYM ADD_ASSOC] THEN MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 48` THEN
          ASM_REWRITE_TAC[LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
          DISJ1_TAC THEN REWRITE_TAC[LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV];
        SUBST1_TAC (SYM (ASSUME `x64_dmem d = m`)) THEN FIRST_ASSUM ACCEPT_TAC]];
    FIRST_ASSUM ACCEPT_TAC;
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC X64_STORE_DISJOINT_BYTES_BELOW THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Part 3: `X64MainReadSize.v` & `X64MainReadMalloc.v` — Capacity & `malloc` *)
(* ------------------------------------------------------------------------- *)
let x64_stat_size        = new_definition `x64_stat_size        : byte8 list = MAP B8 [72; 139; 140; 36; 232; 0; 0; 0]`;;
let x64_plus_one         = new_definition `x64_plus_one         : byte8 list = MAP B8 [76; 141; 105; 1]`;;
let x64_size_test        = new_definition `x64_size_test        : byte8 list = MAP B8 [72; 133; 201]`;;
let x64_size_default     = new_definition `x64_size_default     : byte8 list = MAP B8 [185; 0; 0; 1; 0]`;;
let x64_if_small         = new_definition `x64_if_small         : byte8 list = MAP B8 [76; 15; 78; 233]`;;
let x64_status_test      = new_definition `x64_status_test      : byte8 list = MAP B8 [133; 192]`;;
let x64_if_error         = new_definition `x64_if_error         : byte8 list = MAP B8 [76; 15; 69; 233]`;;
let x64_pass_size        = new_definition `x64_pass_size        : byte8 list = MAP B8 [76; 137; 239]`;;
let x64_malloc_disp      = new_definition `x64_malloc_disp      : byte8 list = MAP B8 [230; 80; 17; 0]`;;
let x64_malloc_call_code = new_definition `x64_malloc_call_code : byte8 list = CONS (B8 232) x64_malloc_disp`;;

let x64_size_text = new_definition
 `x64_size_text : byte8 list =
    APPEND x64_stat_size (APPEND x64_plus_one (APPEND x64_size_test (APPEND x64_size_default
      (APPEND x64_if_small (APPEND x64_status_test (APPEND x64_if_error
        (APPEND x64_pass_size x64_malloc_call_code)))))))`;;

let x64_size_at = new_definition
 `x64_size_at (m:word64->byte8 option) (bias:num) <=>
    x64_bytes_at m (W64 (1498516 + bias)) x64_size_text`;;

let X64_LEN_SIZE_TEXT = prove
 (`LENGTH x64_size_text = 38`,
  REWRITE_TAC[x64_size_text; x64_stat_size; x64_plus_one; x64_size_test; x64_size_default;
              x64_if_small; x64_status_test; x64_if_error; x64_pass_size;
              x64_malloc_call_code; x64_malloc_disp; LENGTH_APPEND; LENGTH_MAP; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X64_ELF_EMBEDDED_SIZE_TEXT = prove
 (`!f bias value old.
     elf_file_at f 1494420 x64_size_text /\ 2642696 + bias < WORD64_MOD ==>
     x64_size_at (elf_install_image f bias elf_checker_relocations value old) bias`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x64_size_at] THEN
  SUBGOAL_THEN `W64 (1498516 + bias) = W64 ((1494420 + 4096) + bias)` SUBST1_TAC THENL
   [AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC X64_ELF_EMBEDDED_EXEC_SLICE THEN
    ASM_REWRITE_TAC[X64_LEN_SIZE_TEXT] THEN CONV_TAC NUM_REDUCE_CONV]);;

let X64_SIZE_SLICES = prove
 (`!m bias.
     x64_size_at m bias ==>
     x64_bytes_at m (W64 (1498516 + bias)) x64_stat_size /\
     x64_bytes_at m (W64 (1498524 + bias)) x64_plus_one /\
     x64_bytes_at m (W64 (1498528 + bias)) x64_size_test /\
     x64_bytes_at m (W64 (1498531 + bias)) x64_size_default /\
     x64_bytes_at m (W64 (1498536 + bias)) x64_if_small /\
     x64_bytes_at m (W64 (1498540 + bias)) x64_status_test /\
     x64_bytes_at m (W64 (1498542 + bias)) x64_if_error /\
     x64_bytes_at m (W64 (1498546 + bias)) x64_pass_size /\
     x64_bytes_at m (W64 (1498549 + bias)) x64_malloc_call_code`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_size_at; x64_size_text] THEN DISCH_TAC THEN
  let sl th =
    MP_TAC (MATCH_MP (fst (EQ_IMP_RULE (SPEC_ALL X64_BYTES_AT_APPEND))) th) THEN
    REWRITE_TAC[x64_stat_size; x64_plus_one; x64_size_test; x64_size_default;
                x64_if_small; x64_status_test; x64_if_error; x64_pass_size;
                x64_malloc_call_code; x64_malloc_disp; LENGTH_APPEND; LENGTH_MAP; LENGTH; X64_W64_SITE_OFFSET] THEN
    CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) in
  POP_ASSUM sl THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC sl) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC sl) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC sl) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC sl) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC sl) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC sl) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC sl) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_DECODE_STAT_SIZE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_stat_size tail) = SOME (XMov64 (XReg RCX) (XRM (XMem (MK_addr RSP NONE (W64 232)))), 8)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_stat_size] THEN tail_decode_eval_rd);;

let X64_DECODE_PLUS_ONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_plus_one tail) = SOME (XLea R13 (MK_addr RCX NONE (W64 1)), 4)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_plus_one] THEN tail_decode_eval_rd);;

let X64_DECODE_NUM_SIZE_TEST_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_size_test tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_size_test] THEN tail_decode_eval_rd);;

let X64_DECODE_EXTRA_SIZE_TEST = prove
 (`!tail. x64_decode_extra (APPEND x64_size_test tail) = SOME (XTestSelf RCX, 3)`,
  GEN_TAC THEN REWRITE_TAC[x64_size_test] THEN extra_eval_rd);;

let X64_DECODE_NUM_SIZE_DEFAULT_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_size_default tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_size_default] THEN tail_decode_eval_rd);;

let X64_DECODE_EXTRA_SIZE_DEFAULT = prove
 (`!tail. x64_decode_extra (APPEND x64_size_default tail) = SOME (XImm32 RCX 65536, 5)`,
  GEN_TAC THEN REWRITE_TAC[x64_size_default] THEN extra_eval_rd);;

let X64_DECODE_IF_SMALL = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_if_small tail) = SOME (XCmov CLE R13 (XReg RCX), 4)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_if_small] THEN tail_decode_eval_rd);;

let X64_DECODE_IF_ERROR = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_if_error tail) = SOME (XCmov CNE R13 (XReg RCX), 4)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_if_error] THEN tail_decode_eval_rd);;

let X64_DECODE_PASS_SIZE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_pass_size tail) = SOME (XMov64 (XReg RDI) (XRM (XReg R13)), 3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_pass_size] THEN tail_decode_eval_rd);;

let X64_MALLOC_CALL_TARGET = prove
 (`!p tail. x64_numeric_target p (APPEND x64_malloc_call_code tail) = w64_add (w64_offset p 5) (W64 1134822)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_target; x64_malloc_call_code; x64_malloc_disp; MAP; APPEND] THEN
  step_eval_rd [x64_displacement_target; x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rd) THEN step_eval_rd []);;

let X64_DECODE_MALLOC_CALL = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_malloc_call_code tail) = SOME (XCall [], 5)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_malloc_call_code; x64_malloc_disp; MAP; APPEND] THEN
  step_eval_rd [x64_decode_at; x64_relative; x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv_rd) THEN REWRITE_TAC[] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rd) THEN step_eval_rd [] THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 232) (CONS (B8 230) (CONS (B8 80) (CONS (B8 17) (CONS (B8 0) tail))))) =
     w64_add (w64_offset p 5) (W64 1134822)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_malloc_call_code; x64_malloc_disp; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_MALLOC_CALL_TARGET));
    REWRITE_TAC[]]);;

let x64_wanted = new_definition
 `x64_wanted (rc:num) (size:word64) : word64 =
    if rc = 0 then
      if x64_pos_signed64 size then W64 (U64 size + 1) else W64 65536
    else W64 65536`;;

let X64_CAPACITY_RANGE = prove
 (`!rc size. 1 <= U64 (x64_wanted rc size) /\ U64 (x64_wanted rc size) <= WORD64_HALF`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `1 <= U64 (W64 65536) /\ U64 (W64 65536) <= WORD64_HALF` ASSUME_TAC THENL
   [REWRITE_TAC[U64_W64; WORD64_MOD; WORD64_HALF] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[x64_wanted] THEN
  COND_CASES_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
  COND_CASES_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
  MP_TAC (REWRITE_RULE[x64_pos_signed64] (ASSUME `x64_pos_signed64 size`)) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `U64 size + 1 <= WORD64_HALF` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ADD1; LE_SUC_LT] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `U64 size + 1 < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `WORD64_HALF` THEN
    ASM_REWRITE_TAC[WORD64_HALF_POS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[U64_W64; MOD_LT] THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `U64 size` THEN
  REWRITE_TAC[LE_ADD; ONE; LE_SUC_LT] THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_LE_TEST = prove
 (`!v af. x64_test_cond CLE (x64_flags_from_result v F af F) <=> ~x64_pos_signed64 v`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_test_cond; x64_flags_from_result; fl_zf; fl_sf; fl_ofl;
              w64_msb; x64_pos_signed64; DE_MORGAN_THM; NOT_LT; NOT_LE; LE; GSYM LT_NZ] THEN
  CONV_TAC TAUT);;

let x64_size_candidate = new_definition
 `x64_size_candidate (d:x64_data) : x64_data = x64_set_reg d R13 (W64 (U64 (x64_regs d RCX) + 1))`;;

let x64_select_default = new_definition
 `x64_select_default (d:x64_data) (c:x64_cond) : x64_data =
    x64_set_reg d R13 (if x64_test_cond c (x64_stat d) then x64_regs d RCX else x64_regs d R13)`;;

let x64_size_seeded = new_definition
 `x64_size_seeded (d:x64_data) (size:word64) (af1:bool) : x64_data =
    let s = x64_size_candidate (x64_set_reg d RCX size) in
    x64_set_reg (x64_set_flags s (x64_flags_from_result (x64_regs s RCX) F af1 F)) RCX (W64 65536)`;;

let x64_size_chosen = new_definition
 `x64_size_chosen (d:x64_data) (size:word64) (af1:bool) (af2:bool) : x64_data =
    x64_select_default (x64_tested32 (x64_select_default (x64_size_seeded d size af1) CLE) RAX af2) CNE`;;

let X64_CHOSEN_CAPACITY = prove
 (`!d size af1 af2. x64_regs (x64_size_chosen d size af1 af2) R13 = x64_wanted (x64_low_reg d RAX) size`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_size_chosen; x64_select_default; x64_tested32; x64_size_seeded;
              x64_size_candidate; x64_low_reg; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[X64_REGS_SET_REG; X64_REGS_SET_FLAGS; X64_STAT_SET_REG; X64_STAT_SET_FLAGS;
              distinctness "reg16"; X64_LE_TEST; x64_wanted] THEN
  REWRITE_TAC[x64_test_cond; x64_flags32; fl_zf] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let X64_CHOSEN_KEPT = prove
 (`!d size af1 af2.
     x64_dmem (x64_size_chosen d size af1 af2) = x64_dmem d /\
     (!r. ~(r = RCX) /\ ~(r = R13) ==> x64_regs (x64_size_chosen d size af1 af2) r = x64_regs d r)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_size_chosen; x64_select_default; x64_tested32; x64_size_seeded;
              x64_size_candidate; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN
  GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  REWRITE_TAC[x64_set_reg; x64_set_flags; x64_regs; put_reg] THEN
  ASM_REWRITE_TAC[]);;

let x64_malloc_call_state = new_definition
 `x64_malloc_call_state (bias:num) (d:x64_data) : x64_data =
    x64_call_state (x64_set_reg d RDI (x64_regs d R13)) (W64 (1498554 + bias))`;;

let x64_malloc_request = new_definition
 `x64_malloc_request (bias:num) (sp:num) (jobs:word64) (path:word64) (desc:word64) (cap:word64) (out:x64_data) <=>
    x64_regs out RDI = cap /\
    x64_regs out R13 = cap /\
    1 <= U64 cap /\ U64 cap <= WORD64_HALF /\
    x64_regs out RBX = path /\
    x64_regs out RBP = desc /\
    x64_regs out RSP = W64 sp /\
    x64_load 8 (x64_dmem out) (x64_regs out RSP) = SOME (U64 (W64 (1498554 + bias))) /\
    x64_load 8 (x64_dmem out) (W64 (sp + 40)) = SOME (U64 jobs)`;;

let X64_MAIN_CHOOSE_CAPACITY = prove
 (`!bias d size Q.
     x64_size_at (x64_dmem d) bias /\
     x64_load 8 (x64_dmem d) (w64_offset (x64_regs d RSP) 232) = SOME (U64 size) /\
     (!af1 af2. Q (MK_x64_state (x64_size_chosen d size af1 af2) (W64 (1498546 + bias)))) ==>
     x64_terminates x64_test_step Q (MK_x64_state d (W64 (1498516 + bias)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MP_TAC (MATCH_MP X64_SIZE_SLICES (ASSUME `x64_size_at (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* Step 1: mov rcx, [rsp+232] *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_TEST_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_TEST_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r1. x64_current_bytes (x64_dmem d) (W64 (1498516 + bias)) 15 = APPEND x64_stat_size r1`
    (X_CHOOSE_THEN `r1:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[x64_stat_size; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_STAT_SIZE; x64_interp_all; x64_read_op_all; x64_read_rm_all;
                  x64_read_mem_all; x64_eval_addr; U64_W64; WORD64_MOD; ADD_CLAUSES;
                  X64_WRITE_REG64; X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM w64_offset] THEN ASM_REWRITE_TAC[W64_U64] THEN
  ABBREV_TAC `d1 = x64_set_reg d RCX size` THEN
  (* Step 2: lea r13, [rcx + 1] *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_TEST_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_TEST_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r2. x64_current_bytes (x64_dmem d1) (W64 (1498524 + bias)) 15 = APPEND x64_plus_one r2`
    (X_CHOOSE_THEN `r2:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "d1" THEN REWRITE_TAC[X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_plus_one; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_PLUS_ONE; x64_interp_all; x64_eval_addr;
                  U64_W64; WORD64_MOD; ADD_CLAUSES; X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM x64_size_candidate] THEN
  ABBREV_TAC `d2 = x64_size_candidate d1` THEN
  (* Step 3: test rcx, rcx *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_TEST_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_TEST_STEP_LIFT_OUTPUT THEN
  SUBGOAL_THEN `?r3. x64_current_bytes (x64_dmem d2) (W64 (1498528 + bias)) 15 = APPEND x64_size_test r3`
    (X_CHOOSE_THEN `r3:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "d2" THEN EXPAND_TAC "d1" THEN REWRITE_TAC[x64_size_candidate; X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_size_test; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_SIZE_TEST_NONE; X64_DECODE_EXTRA_SIZE_TEST;
                  x64_run_extra_all; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  X_GEN_TAC `af1:bool` THEN
  ABBREV_TAC `d3 = x64_set_flags d2 (x64_flags_from_result (x64_regs d2 RCX) F af1 F)` THEN
  (* Step 4: mov ecx, 65536 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_TEST_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_TEST_STEP_LIFT_OUTPUT THEN
  SUBGOAL_THEN `?r4. x64_current_bytes (x64_dmem d3) (W64 (1498531 + bias)) 15 = APPEND x64_size_default r4`
    (X_CHOOSE_THEN `r4:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "d3" THEN EXPAND_TAC "d2" THEN EXPAND_TAC "d1" THEN
      REWRITE_TAC[x64_size_candidate; X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_size_default; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_SIZE_DEFAULT_NONE; X64_DECODE_EXTRA_SIZE_DEFAULT;
                  x64_run_extra_all; x64_lo32; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `x64_set_reg d3 RCX (W64 65536) = x64_size_seeded d size af1` SUBST1_TAC THENL
   [EXPAND_TAC "d3" THEN EXPAND_TAC "d2" THEN EXPAND_TAC "d1" THEN
    REWRITE_TAC[x64_size_seeded; LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN REFL_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `d4 = x64_size_seeded d size af1` THEN
  (* Step 5: cmovle r13, rcx *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_TEST_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_TEST_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r5. x64_current_bytes (x64_dmem d4) (W64 (1498536 + bias)) 15 = APPEND x64_if_small r5`
    (X_CHOOSE_THEN `r5:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "d4" THEN REWRITE_TAC[x64_size_seeded; x64_size_candidate; LET_DEF; LET_END_DEF] THEN
      CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
      REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_if_small; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_IF_SMALL; x64_interp_all; x64_read_rm_all;
                  X64_READ_REG64; X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM x64_select_default] THEN
  ABBREV_TAC `d5 = x64_select_default d4 CLE` THEN
  (* Step 6: test eax, eax *)
  MATCH_MP_TAC X64_TEST32_STEP THEN
  MAP_EVERY EXISTS_TAC [`B8 192`; `RAX`] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[X64_DECODE_TEST_EAX];
    EXPAND_TAC "d5" THEN EXPAND_TAC "d4" THEN
    REWRITE_TAC[x64_select_default; x64_size_seeded; x64_size_candidate; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN
    REWRITE_TAC[GSYM (REWRITE_RULE[MAP] x64_status_test)] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  X_GEN_TAC `af2:bool` THEN
  ABBREV_TAC `d6 = x64_tested32 d5 RAX af2` THEN
  (* Step 7: cmovne r13, rcx *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_TEST_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_TEST_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r7. x64_current_bytes (x64_dmem d6) (W64 (1498542 + bias)) 15 = APPEND x64_if_error r7`
    (X_CHOOSE_THEN `r7:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "d6" THEN EXPAND_TAC "d5" THEN EXPAND_TAC "d4" THEN
      REWRITE_TAC[x64_tested32; x64_select_default; x64_size_seeded; x64_size_candidate; LET_DEF; LET_END_DEF] THEN
      CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
      REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_if_error; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_IF_ERROR; x64_interp_all; x64_read_rm_all;
                  X64_READ_REG64; X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  MATCH_MP_TAC X64_TERMINATES_BASE THEN
  REWRITE_TAC[GSYM x64_select_default] THEN
  SUBGOAL_THEN `x64_select_default d6 CNE = x64_size_chosen d size af1 af2` SUBST1_TAC THENL
   [EXPAND_TAC "d6" THEN EXPAND_TAC "d5" THEN EXPAND_TAC "d4" THEN REWRITE_TAC[x64_size_chosen];
    FIRST_ASSUM MATCH_ACCEPT_TAC]);;

let X64_MAIN_MALLOC_RUN = prove
 (`!bias d Q.
     x64_size_at (x64_dmem d) bias /\
     (?v. x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME v) /\
     Q (MK_x64_state (x64_malloc_call_state bias d) (W64 (2633376 + bias))) ==>
     x64_terminates x64_read_step Q (MK_x64_state d (W64 (1498546 + bias)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (X_CHOOSE_THEN `old:num` ASSUME_TAC) ASSUME_TAC)) THEN
  MATCH_MP_TAC X64_READ_TERMINATES_LIFT_OUTPUT THEN
  MP_TAC (MATCH_MP X64_SIZE_SLICES (ASSUME `x64_size_at (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* Step 1: mov rdi, r13 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r1. x64_current_bytes (x64_dmem d) (W64 (1498546 + bias)) 15 = APPEND x64_pass_size r1`
    (X_CHOOSE_THEN `r1:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[x64_pass_size; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_PASS_SIZE; x64_interp_all; x64_read_op_all; x64_read_rm_all;
                  X64_READ_REG64; X64_WRITE_REG64; X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  (* Step 2: call malloc@PLT *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r2. x64_current_bytes (x64_dmem (x64_set_reg d RDI (x64_regs d R13))) (W64 (1498549 + bias)) 15 = APPEND x64_malloc_call_code r2`
    (X_CHOOSE_THEN `r2:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [REWRITE_TAC[X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_malloc_call_code; x64_malloc_disp; LENGTH; LENGTH_MAP] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_MALLOC_CALL; X64_MALLOC_CALL_TARGET; x64_interp_all;
                  x64_write_mem_all; x64_call_sp; X64_DMEM_SET_REG;
                  X64_REGS_SET_REG; distinctness "reg16"; X64_W64_SITE_OFFSET; W64_ADD_W64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `x64_load 8 (x64_dmem d) (w64_sub (x64_regs d RSP) (W64 8)) = SOME old` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[X64_W64_SUB_8] THEN ASM_REWRITE_TAC[GSYM x64_call_sp]; ALL_TAC] THEN
  REWRITE_TAC[] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  SUBGOAL_THEN `W64 ((1498554 + bias) + 1134822) = W64 (2633376 + bias)` SUBST1_TAC THENL
   [AP_TERM_TAC THEN SUBGOAL_THEN `(1498554 + bias) + 1134822 = (1498554 + 1134822) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  MATCH_MP_TAC X64_TERMINATES_BASE THEN
  SUBGOAL_THEN
    `x64_set_mem (x64_set_reg (x64_set_reg d RDI (x64_regs d R13)) RSP (w64_sub (x64_regs d RSP) (W64 8)))
       (x64_store 8 (x64_dmem d) (w64_sub (x64_regs d RSP) (W64 8)) (U64 (W64 (1498554 + bias)))) =
     x64_malloc_call_state bias d` SUBST1_TAC THENL
   [REWRITE_TAC[x64_malloc_call_state; x64_call_state; x64_call_sp; X64_DMEM_SET_REG;
                X64_REGS_SET_REG; distinctness "reg16"];
    FIRST_ASSUM ACCEPT_TAC]);;

let X64_MAIN_SECOND_RETURN = prove
 (`!bias sp jobs path desc sent stop p size.
     2642696 + bias <= sp /\
     sp + 48 < WORD64_MOD /\
     x64_size_at (x64_dmem sent) bias /\
     x64_second_request bias sp jobs path desc sent /\
     x64_buffer_frame bias sp sent stop p /\
     x64_load 8 (x64_dmem stop) (W64 (sp + 240)) = SOME (U64 size) ==>
     x64_terminates x64_read_step
       (\u. x64_pc u = W64 (2633376 + bias) /\
            x64_malloc_request bias sp jobs path desc (x64_wanted (x64_low_reg stop RAX) size) (x64_machine u) /\
            x64_dmem (x64_machine u) = x64_store 8 (x64_dmem stop) (W64 sp) (U64 (W64 (1498554 + bias))) /\
            (!base_va xs. x64_bytes_at (x64_dmem stop) (W64 (base_va + bias)) xs /\ base_va + LENGTH xs <= 2642696 ==>
              x64_bytes_at (x64_dmem (x64_machine u)) (W64 (base_va + bias)) xs))
       (MK_x64_state stop p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_second_request; x64_buffer_frame] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)
      (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) ASSUME_TAC))))) THEN
  SUBGOAL_THEN `x64_size_at (x64_dmem stop) bias` ASSUME_TAC THENL
   [REWRITE_TAC[x64_size_at] THEN MATCH_MP_TAC X64_RET_FRAME_PRESERVES_BELOW THEN
    EXISTS_TAC `sent:x64_data` THEN EXISTS_TAC `p:word64` THEN
    ASM_REWRITE_TAC[GSYM x64_size_at; X64_LEN_SIZE_TEXT] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `sp + 8 < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 48` THEN
    ASM_REWRITE_TAC[LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  (* Step 1: RET from second fstat -> 1498516 + bias *)
  MATCH_MP_TAC X64_TERMINATES_BIND THEN
  EXISTS_TAC `\u. u = MK_x64_state (x64_ret_data stop) (W64 (1498516 + bias)) /\
                  x64_call_sp (x64_ret_data stop) = W64 sp /\
                  x64_load 8 (x64_dmem stop) (W64 sp) = SOME (U64 (W64 (1498516 + bias)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_READ_TERMINATES_LIFT_TEST THEN MATCH_MP_TAC X64_POPPED_RET THEN
    EXISTS_TAC `bias:num` THEN EXISTS_TAC `sent:x64_data` THEN EXISTS_TAC `W64 (1498516 + bias)` THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `u1:x64_state` THEN BETA_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  (* Steps 2-8: choose capacity -> 1498546 + bias *)
  MATCH_MP_TAC X64_TERMINATES_BIND THEN
  EXISTS_TAC `\u. ?af1 af2. u = MK_x64_state (x64_size_chosen (x64_ret_data stop) size af1 af2) (W64 (1498546 + bias))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_READ_TERMINATES_LIFT_TEST THEN MATCH_MP_TAC X64_MAIN_CHOOSE_CAPACITY THEN
    EXISTS_TAC `size:word64` THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[x64_ret_data; X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_ret_data; X64_DMEM_SET_REG; X64_REGS_SET_REG] THEN
      MP_TAC (REWRITE_RULE[x64_ret_frame] (ASSUME `x64_ret_frame bias sent stop p`)) THEN
      DISCH_THEN (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
      ASM_REWRITE_TAC[W64_ADD_W64; X64_W64_OFFSET_W64; GSYM ADD_ASSOC] THEN
      SUBGOAL_THEN `8 + 232 = 240` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; FIRST_ASSUM ACCEPT_TAC];
      REPEAT GEN_TAC THEN BETA_TAC THEN MAP_EVERY EXISTS_TAC [`af1:bool`; `af2:bool`] THEN REFL_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `u2:x64_state` THEN BETA_TAC THEN
  DISCH_THEN (X_CHOOSE_THEN `af1:bool` (X_CHOOSE_THEN `af2:bool` SUBST1_TAC)) THEN
  ABBREV_TAC `a = x64_size_chosen (x64_ret_data stop) size af1 af2` THEN
  MP_TAC (SPECL [`x64_ret_data stop`; `size:word64`; `af1:bool`; `af2:bool`] X64_CHOSEN_KEPT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (ASSUME_TAC o REWRITE_RULE[x64_ret_data; X64_DMEM_SET_REG]) ASSUME_TAC) THEN
  SUBGOAL_THEN `x64_call_sp a = W64 sp` ASSUME_TAC THENL
   [REWRITE_TAC[x64_call_sp] THEN
    SUBGOAL_THEN `x64_regs a RSP = x64_regs (x64_ret_data stop) RSP` SUBST1_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[distinctness "reg16"];
      ASM_REWRITE_TAC[X64_W64_SUB_8] THEN ASM_REWRITE_TAC[GSYM x64_call_sp]];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_regs a R13 = x64_wanted (x64_low_reg stop RAX) size` ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN REWRITE_TAC[X64_CHOSEN_CAPACITY; x64_low_reg; x64_ret_data; X64_REGS_SET_REG; distinctness "reg16"];
    ALL_TAC] THEN
  (* Steps 9-10: mov rdi, r13; call malloc@PLT *)
  MATCH_MP_TAC X64_MAIN_MALLOC_RUN THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    EXISTS_TAC `U64 (W64 (1498516 + bias))` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  BETA_TAC THEN REWRITE_TAC[x64_pc; x64_machine] THEN
  SUBGOAL_THEN `x64_dmem (x64_malloc_call_state bias a) = x64_store 8 (x64_dmem stop) (W64 sp) (U64 (W64 (1498554 + bias)))`
    ASSUME_TAC THENL
   [REWRITE_TAC[x64_malloc_call_state; x64_call_state; x64_call_sp; X64_DMEM_SET_MEM; X64_DMEM_SET_REG;
                X64_REGS_SET_REG; distinctness "reg16"] THEN
    ASM_REWRITE_TAC[X64_W64_SUB_8] THEN ASM_REWRITE_TAC[GSYM x64_call_sp];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[x64_malloc_request] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[x64_malloc_call_state; x64_call_state; X64_REGS_SET_MEM; X64_REGS_SET_REG; distinctness "reg16"] THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_malloc_call_state; x64_call_state; X64_REGS_SET_MEM; X64_REGS_SET_REG; distinctness "reg16"] THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[X64_CAPACITY_RANGE];
      REWRITE_TAC[X64_CAPACITY_RANGE];
      REWRITE_TAC[x64_malloc_call_state; x64_call_state; X64_REGS_SET_MEM; X64_REGS_SET_REG; distinctness "reg16"] THEN
      SUBGOAL_THEN `x64_regs a RBX = x64_regs (x64_ret_data stop) RBX` SUBST1_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[distinctness "reg16"];
        REWRITE_TAC[x64_ret_data; X64_REGS_SET_REG; distinctness "reg16"] THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[x64_malloc_call_state; x64_call_state; X64_REGS_SET_MEM; X64_REGS_SET_REG; distinctness "reg16"] THEN
      SUBGOAL_THEN `x64_regs a RBP = x64_regs (x64_ret_data stop) RBP` SUBST1_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[distinctness "reg16"];
        REWRITE_TAC[x64_ret_data; X64_REGS_SET_REG; distinctness "reg16"] THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[x64_malloc_call_state; x64_call_state; x64_call_sp; X64_REGS_SET_MEM; X64_REGS_SET_REG; distinctness "reg16"] THEN
      ASM_REWRITE_TAC[X64_W64_SUB_8] THEN ASM_REWRITE_TAC[GSYM x64_call_sp];
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `x64_regs (x64_malloc_call_state bias a) RSP = W64 sp` SUBST1_TAC THENL
       [REWRITE_TAC[x64_malloc_call_state; x64_call_state; x64_call_sp; X64_REGS_SET_MEM; X64_REGS_SET_REG; distinctness "reg16"] THEN
        ASM_REWRITE_TAC[X64_W64_SUB_8] THEN ASM_REWRITE_TAC[GSYM x64_call_sp];
        REWRITE_TAC[X64_LOAD_STORE_WORD]];
      ASM_REWRITE_TAC[] THEN
      TRANS_TAC EQ_TRANS `x64_load 8 (x64_dmem stop) (W64 (sp + 40))` THEN CONJ_TAC THENL
       [MATCH_MP_TAC X64_STORE_PRESERVES_DISJOINT_WORD THEN
        MATCH_MP_TAC X64_APART_LOCALS THEN REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          REWRITE_TAC[GSYM ADD_ASSOC] THEN MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 48` THEN
          ASM_REWRITE_TAC[LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
          DISJ1_TAC THEN REWRITE_TAC[LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV];
        ASM_REWRITE_TAC[]]];
    FIRST_ASSUM ACCEPT_TAC;
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC X64_STORE_DISJOINT_BYTES_BELOW THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Part 4: `X64MainReadStart.v`, `X64MainReadRequest.v`, `X64MainReadEntry.v`*)
(*         & `X64MainReadChain.v` — `malloc` return -> 14-byte NOP -> `read` *)
(* ------------------------------------------------------------------------- *)
let x64_ptr_test      = new_definition `x64_ptr_test      : byte8 list = MAP B8 [72; 133; 192]`;;
let x64_fail_disp     = new_definition `x64_fail_disp     : byte8 list = MAP B8 [46; 4; 0; 0]`;;
let x64_fail_jump     = new_definition `x64_fail_jump     : byte8 list = CONS (B8 15) (CONS (B8 132) x64_fail_disp)`;;
let x64_reset_count   = new_definition `x64_reset_count   : byte8 list = MAP B8 [69; 49; 246]`;;
let x64_double_count  = new_definition `x64_double_count  : byte8 list = MAP B8 [79; 141; 36; 54]`;;
let x64_cmp_cap       = new_definition `x64_cmp_cap       : byte8 list = MAP B8 [77; 57; 238]`;;
let x64_to_growth     = new_definition `x64_to_growth     : byte8 list = MAP B8 [116; 57]`;;

let x64_start_text = new_definition
 `x64_start_text : byte8 list =
    APPEND x64_ptr_test (APPEND x64_fail_jump (APPEND x64_save_mapping (APPEND x64_reset_count
      (APPEND x64_double_count (APPEND x64_cmp_cap (APPEND x64_to_growth x64_read_padding))))))`;;

let x64_start_at = new_definition
 `x64_start_at (m:word64->byte8 option) (bias:num) <=>
    x64_bytes_at m (W64 (1498554 + bias)) x64_start_text`;;

let X64_LEN_START_TEXT = prove
 (`LENGTH x64_start_text = 38`,
  REWRITE_TAC[x64_start_text; x64_ptr_test; x64_fail_jump; x64_fail_disp; x64_save_mapping;
              x64_reset_count; x64_double_count; x64_cmp_cap; x64_to_growth; x64_read_padding;
              LENGTH_APPEND; LENGTH_MAP; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X64_ELF_EMBEDDED_START_TEXT = prove
 (`!f bias value old.
     elf_file_at f 1494458 x64_start_text /\ 2642696 + bias < WORD64_MOD ==>
     x64_start_at (elf_install_image f bias elf_checker_relocations value old) bias`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x64_start_at] THEN
  SUBGOAL_THEN `W64 (1498554 + bias) = W64 ((1494458 + 4096) + bias)` SUBST1_TAC THENL
   [AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC X64_ELF_EMBEDDED_EXEC_SLICE THEN
    ASM_REWRITE_TAC[X64_LEN_START_TEXT] THEN CONV_TAC NUM_REDUCE_CONV]);;

let X64_START_SLICES = prove
 (`!m bias.
     x64_start_at m bias ==>
     x64_bytes_at m (W64 (1498554 + bias)) x64_ptr_test /\
     x64_bytes_at m (W64 (1498557 + bias)) x64_fail_jump /\
     x64_bytes_at m (W64 (1498563 + bias)) x64_save_mapping /\
     x64_bytes_at m (W64 (1498566 + bias)) x64_reset_count /\
     x64_bytes_at m (W64 (1498569 + bias)) x64_double_count /\
     x64_bytes_at m (W64 (1498573 + bias)) x64_cmp_cap /\
     x64_bytes_at m (W64 (1498576 + bias)) x64_to_growth /\
     x64_bytes_at m (W64 (1498578 + bias)) x64_read_padding`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_start_at; x64_start_text] THEN DISCH_TAC THEN
  let sl th =
    MP_TAC (MATCH_MP (fst (EQ_IMP_RULE (SPEC_ALL X64_BYTES_AT_APPEND))) th) THEN
    REWRITE_TAC[x64_ptr_test; x64_fail_jump; x64_fail_disp; x64_save_mapping;
                x64_reset_count; x64_double_count; x64_cmp_cap; x64_to_growth; x64_read_padding;
                LENGTH_APPEND; LENGTH_MAP; LENGTH; X64_W64_SITE_OFFSET] THEN
    CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) in
  POP_ASSUM sl THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC sl) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC sl) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC sl) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC sl) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC sl) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC sl) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_DECODE_NUM_PTR_TEST_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_ptr_test tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_ptr_test] THEN tail_decode_eval_rd);;

let X64_DECODE_EXTRA_PTR_TEST = prove
 (`!tail. x64_decode_extra (APPEND x64_ptr_test tail) = SOME (XTestSelf RAX, 3)`,
  GEN_TAC THEN REWRITE_TAC[x64_ptr_test] THEN extra_eval_rd);;

let X64_FAIL_JUMP_TARGET = prove
 (`!p tail. x64_numeric_target p (APPEND x64_fail_jump tail) = w64_add (w64_offset p 6) (W64 1070)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_target; x64_fail_jump; x64_fail_disp; MAP; APPEND] THEN
  step_eval_rd [x64_displacement_target; x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rd) THEN step_eval_rd []);;

let X64_DECODE_FAIL_JUMP = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_fail_jump tail) = SOME (XJumpIf CE [], 6)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_fail_jump; x64_fail_disp; MAP; APPEND] THEN
  step_eval_rd [x64_decode_at] THEN
  step_eval_rd [x64_relative_cond; x64_decode_cond; x64_relative] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv_rd) THEN REWRITE_TAC[] THEN
  step_eval_rd [x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rd) THEN step_eval_rd [] THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 15) (CONS (B8 132) (CONS (B8 46) (CONS (B8 4) (CONS (B8 0) (CONS (B8 0) tail)))))) =
     w64_add (w64_offset p 6) (W64 1070)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_fail_jump; x64_fail_disp; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_FAIL_JUMP_TARGET));
    REWRITE_TAC[]]);;

let X64_MAP_FRESH_RESET_COUNT = prove
 (`!p tail. x64_map_fresh p (APPEND x64_reset_count tail)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_map_fresh; x64_reset_count] THEN
  REPEAT CONJ_TAC THENL
   [tail_decode_eval_rd;
    extra_eval_rd;
    REWRITE_TAC[x64_decode_dec64; MAP; APPEND] THEN step_eval_rd [];
    REWRITE_TAC[x64_decode_test32; MAP; APPEND] THEN step_eval_rd [];
    REWRITE_TAC[x64_decode_dec32; MAP; APPEND] THEN step_eval_rd []]);;

let X64_DECODE_SCALAR_RESET_COUNT = prove
 (`!tail. x64_decode_scalar (APPEND x64_reset_count tail) = SOME (XScalarExtra (XZero32 R14), 3)`,
  GEN_TAC THEN REWRITE_TAC[x64_reset_count] THEN scalar_decode_tac);;

let X64_DECODE_DOUBLE_COUNT = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_double_count tail) = SOME (XLea R12 (MK_addr R14 (SOME (R14, Sc1)) (W64 0)), 4)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_double_count] THEN tail_decode_eval_rd);;

let X64_DECODE_CMP_CAP = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_cmp_cap tail) = SOME (XCmp (XReg R14) (XRM (XReg R13)), 3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_cmp_cap] THEN tail_decode_eval_rd);;

let X64_TO_GROWTH_TARGET = prove
 (`!p tail. x64_numeric_target p (APPEND x64_to_growth tail) = w64_add (w64_offset p 2) (W64 57)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_target; x64_to_growth; MAP; APPEND] THEN
  step_eval_rd [x64_displacement_target; x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rd) THEN step_eval_rd []);;

let X64_DECODE_TO_GROWTH = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_to_growth tail) = SOME (XJumpIf CE [], 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_to_growth; MAP; APPEND] THEN
  step_eval_rd [x64_decode_at] THEN
  step_eval_rd [x64_relative_cond; x64_decode_cond; x64_relative] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv_rd) THEN REWRITE_TAC[] THEN
  step_eval_rd [x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rd) THEN step_eval_rd [] THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 116) (CONS (B8 57) tail)) = w64_add (w64_offset p 2) (W64 57)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_to_growth; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_TO_GROWTH_TARGET));
    REWRITE_TAC[]]);;

let x64_read_doubled = new_definition
 `x64_read_doubled (d:x64_data) : x64_data =
    x64_set_reg d R12 (w64_add (x64_regs d R14) (x64_regs d R14))`;;

let x64_read_compare_cap = new_definition
 `x64_read_compare_cap (d:x64_data) : x64_data =
    x64_set_flags d (x64_sub_flags (x64_regs d R14) (x64_regs d R13)
      (w64_sub (x64_regs d R14) (x64_regs d R13)))`;;

let x64_read_started = new_definition
 `x64_read_started (d:x64_data) (af:bool) : x64_data =
    x64_read_compare_cap (x64_read_doubled (x64_narrow_result (x64_with_mapping d) R14 0 af))`;;

let X64_MAIN_POINTER_GUARD = prove
 (`!bias d Q.
     x64_start_at (x64_dmem d) bias /\
     (!af. Q (MK_x64_state (x64_set_flags d (x64_flags_from_result (x64_regs d RAX) F af F))
                (W64 ((if U64 (x64_regs d RAX) = 0 then 1499633 else 1498563) + bias)))) ==>
     x64_terminates x64_read_step Q (MK_x64_state d (W64 (1498554 + bias)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC X64_READ_TERMINATES_LIFT_OUTPUT THEN
  MP_TAC (MATCH_MP X64_START_SLICES (ASSUME `x64_start_at (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* Step 1: test rax, rax *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  SUBGOAL_THEN `?r1. x64_current_bytes (x64_dmem d) (W64 (1498554 + bias)) 15 = APPEND x64_ptr_test r1`
    (X_CHOOSE_THEN `r1:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[x64_ptr_test; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_PTR_TEST_NONE; X64_DECODE_EXTRA_PTR_TEST;
                  x64_run_extra_all; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  X_GEN_TAC `af:bool` THEN
  ABBREV_TAC `dt = x64_set_flags d (x64_flags_from_result (x64_regs d RAX) F af F)` THEN
  (* Step 2: je +1070 -> 1499633 + bias / 1498563 + bias *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r2. x64_current_bytes (x64_dmem dt) (W64 (1498557 + bias)) 15 = APPEND x64_fail_jump r2`
    (X_CHOOSE_THEN `r2:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "dt" THEN REWRITE_TAC[X64_DMEM_SET_FLAGS] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_fail_jump; x64_fail_disp; LENGTH; LENGTH_MAP] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_FAIL_JUMP; X64_FAIL_JUMP_TARGET; x64_interp_all;
                  X64_W64_SITE_OFFSET; W64_ADD_W64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `W64 ((1498563 + bias) + 1070) = W64 (1499633 + bias)` SUBST1_TAC THENL
   [AP_TERM_TAC THEN SUBGOAL_THEN `(1498563 + bias) + 1070 = (1498563 + 1070) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_test_cond CE (x64_stat dt) <=> U64 (x64_regs d RAX) = 0` SUBST1_TAC THENL
   [EXPAND_TAC "dt" THEN
    REWRITE_TAC[x64_test_cond; X64_STAT_SET_FLAGS; x64_flags_from_result; fl_zf];
    ALL_TAC] THEN
  COND_CASES_TAC THEN MATCH_MP_TAC X64_TERMINATES_BASE THEN
  EXPAND_TAC "dt" THEN
  UNDISCH_TAC `!af. (Q:x64_state->bool) (MK_x64_state (x64_set_flags d (x64_flags_from_result (x64_regs d RAX) F af F)) (W64 ((if U64 (x64_regs d RAX) = 0 then 1499633 else 1498563) + bias)))` THEN
  DISCH_THEN (MP_TAC o SPEC `af:bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC);;

let X64_MAIN_ENTER_READ = prove
 (`!bias d Q.
     x64_start_at (x64_dmem d) bias /\
     1 <= U64 (x64_regs d R13) /\
     (!af. Q (MK_x64_state (x64_read_started d af) (W64 (1498592 + bias)))) ==>
     x64_terminates x64_read_step Q (MK_x64_state d (W64 (1498563 + bias)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC (MATCH_MP X64_START_SLICES (ASSUME `x64_start_at (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* Steps 1-5 in x64_map_step -> 1498578 + bias, then Step 6 (14-byte NOP) in x64_read_step -> 1498592 + bias *)
  MATCH_MP_TAC X64_TERMINATES_BIND THEN
  EXISTS_TAC `\u. ?af. u = MK_x64_state (x64_read_started d af) (W64 (1498578 + bias))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_READ_TERMINATES_LIFT_MAP THEN
    (* Step 1: mov r15, rax *)
    MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_MAP_STEP_MONO; ALL_TAC] THEN
    MATCH_MP_TAC X64_MAP_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
    SUBGOAL_THEN `?r1. x64_current_bytes (x64_dmem d) (W64 (1498563 + bias)) 15 = APPEND x64_save_mapping r1`
      (X_CHOOSE_THEN `r1:byte8 list` ASSUME_TAC) THENL
     [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[x64_save_mapping; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    ASM_REWRITE_TAC[X64_DECODE_SAVE_MAPPING; x64_interp_all; x64_read_op_all; x64_read_rm_all;
                    X64_READ_REG64; X64_WRITE_REG64; X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN REWRITE_TAC[GSYM x64_with_mapping] THEN
    (* Step 2: xor r14d, r14d *)
    MATCH_MP_TAC X64_MAP_SCALAR_STEP THEN
    MAP_EVERY EXISTS_TAC [`1498569`; `x64_reset_count`; `XScalarExtra (XZero32 R14)`; `3`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[x64_reset_count; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
      CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[X64_MAP_FRESH_RESET_COUNT];
      REWRITE_TAC[X64_DECODE_SCALAR_RESET_COUNT];
      REWRITE_TAC[x64_with_mapping; X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[x64_run_scalar_all; x64_run_extra_all; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    X_GEN_TAC `af:bool` THEN
    REWRITE_TAC[GSYM x64_narrow_result] THEN
    ABBREV_TAC `d1 = x64_narrow_result (x64_with_mapping d) R14 0 af` THEN
    (* Step 3: lea r12, [r14 + r14] *)
    MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_MAP_STEP_MONO; ALL_TAC] THEN
    MATCH_MP_TAC X64_MAP_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
    SUBGOAL_THEN `?r3. x64_current_bytes (x64_dmem d1) (W64 (1498569 + bias)) 15 = APPEND x64_double_count r3`
      (X_CHOOSE_THEN `r3:byte8 list` ASSUME_TAC) THENL
     [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
       [EXPAND_TAC "d1" THEN REWRITE_TAC[x64_narrow_result; x64_with_mapping; X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN
        FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[x64_double_count; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    ASM_REWRITE_TAC[X64_DECODE_DOUBLE_COUNT; x64_interp_all; x64_eval_addr; x64_scale_val;
                    U64_W64; WORD64_MOD; MULT_CLAUSES; ADD_CLAUSES; X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
    REWRITE_TAC[ADD_CLAUSES; GSYM w64_add; GSYM x64_read_doubled] THEN
    ABBREV_TAC `d2 = x64_read_doubled d1` THEN
    (* Step 4: cmp r14, r13 *)
    MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_MAP_STEP_MONO; ALL_TAC] THEN
    MATCH_MP_TAC X64_MAP_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
    SUBGOAL_THEN `?r4. x64_current_bytes (x64_dmem d2) (W64 (1498573 + bias)) 15 = APPEND x64_cmp_cap r4`
      (X_CHOOSE_THEN `r4:byte8 list` ASSUME_TAC) THENL
     [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
       [EXPAND_TAC "d2" THEN EXPAND_TAC "d1" THEN
        REWRITE_TAC[x64_read_doubled; x64_narrow_result; x64_with_mapping; X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN
        FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[x64_cmp_cap; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    ASM_REWRITE_TAC[X64_DECODE_CMP_CAP; x64_interp_all; x64_read_op_all; x64_read_rm_all;
                    X64_READ_REG64; X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
    REWRITE_TAC[GSYM x64_read_compare_cap] THEN
    ABBREV_TAC `d3 = x64_read_compare_cap d2` THEN
    (* Step 5: je +57 (not taken since R14 = 0 < 1 <= R13) *)
    MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_MAP_STEP_MONO; ALL_TAC] THEN
    MATCH_MP_TAC X64_MAP_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
    SUBGOAL_THEN `?r5. x64_current_bytes (x64_dmem d3) (W64 (1498576 + bias)) 15 = APPEND x64_to_growth r5`
      (X_CHOOSE_THEN `r5:byte8 list` ASSUME_TAC) THENL
     [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
       [EXPAND_TAC "d3" THEN EXPAND_TAC "d2" THEN EXPAND_TAC "d1" THEN
        REWRITE_TAC[x64_read_compare_cap; x64_read_doubled; x64_narrow_result; x64_with_mapping;
                    X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN
        FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[x64_to_growth; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    ASM_REWRITE_TAC[X64_DECODE_TO_GROWTH; X64_TO_GROWTH_TARGET; x64_interp_all;
                    X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
    SUBGOAL_THEN `x64_test_cond CE (x64_stat d3) <=> F` SUBST1_TAC THENL
     [EXPAND_TAC "d3" THEN EXPAND_TAC "d2" THEN EXPAND_TAC "d1" THEN
      REWRITE_TAC[x64_read_compare_cap; x64_read_doubled; x64_narrow_result; x64_with_mapping;
                  X64_STAT_SET_FLAGS; X64_REGS_SET_REG; X64_REGS_SET_FLAGS; distinctness "reg16";
                  X64_CMP_EQUAL_W64; W64_EQ_IFF; U64_W64] THEN
      SUBGOAL_THEN `0 MOD WORD64_MOD = 0` SUBST1_TAC THENL
       [REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
      DISCH_THEN (fun heq -> MP_TAC (ASSUME `1 <= U64 (x64_regs d R13)`) THEN
        REWRITE_TAC[GSYM heq] THEN CONV_TAC NUM_REDUCE_CONV);
      ALL_TAC] THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC X64_TERMINATES_BASE THEN BETA_TAC THEN
    EXISTS_TAC `af:bool` THEN EXPAND_TAC "d3" THEN EXPAND_TAC "d2" THEN EXPAND_TAC "d1" THEN
    REWRITE_TAC[x64_read_started];
    ALL_TAC] THEN
  X_GEN_TAC `u:x64_state` THEN BETA_TAC THEN DISCH_THEN (X_CHOOSE_THEN `af:bool` SUBST1_TAC) THEN
  (* Step 6: 14-byte NOP at 1498578 + bias -> 1498592 + bias *)
  MATCH_MP_TAC X64_READ_NOP_STEP THEN CONJ_TAC THENL
   [REWRITE_TAC[x64_read_started; x64_read_compare_cap; x64_read_doubled; x64_narrow_result;
                x64_with_mapping; X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM MATCH_ACCEPT_TAC]);;

(* `X64MainReadRequest.v`: `1498592 + bias` -> `call read@PLT` (`2633392 + bias`) *)
let x64_dest_ptr       = new_definition `x64_dest_ptr       : byte8 list = MAP B8 [75; 141; 52; 55]`;;
let x64_capacity       = new_definition `x64_capacity       : byte8 list = MAP B8 [76; 137; 234]`;;
let x64_remaining      = new_definition `x64_remaining      : byte8 list = MAP B8 [76; 41; 242]`;;
let x64_read_disp      = new_definition `x64_read_disp      : byte8 list = MAP B8 [191; 80; 17; 0]`;;
let x64_read_call_code = new_definition `x64_read_call_code : byte8 list = CONS (B8 232) x64_read_disp`;;

let x64_read_text = new_definition
 `x64_read_text : byte8 list =
    APPEND x64_dest_ptr (APPEND x64_capacity (APPEND x64_remaining
      (APPEND x64_copy_descriptor x64_read_call_code)))`;;

let x64_read_at = new_definition
 `x64_read_at (m:word64->byte8 option) (bias:num) <=>
    x64_bytes_at m (W64 (1498592 + bias)) x64_read_text`;;

let X64_LEN_READ_TEXT = prove
 (`LENGTH x64_read_text = 17`,
  REWRITE_TAC[x64_read_text; x64_dest_ptr; x64_capacity; x64_remaining; x64_copy_descriptor;
              x64_read_call_code; x64_read_disp; LENGTH_APPEND; LENGTH_MAP; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X64_ELF_EMBEDDED_READ_TEXT = prove
 (`!f bias value old.
     elf_file_at f 1494496 x64_read_text /\ 2642696 + bias < WORD64_MOD ==>
     x64_read_at (elf_install_image f bias elf_checker_relocations value old) bias`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x64_read_at] THEN
  SUBGOAL_THEN `W64 (1498592 + bias) = W64 ((1494496 + 4096) + bias)` SUBST1_TAC THENL
   [AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC X64_ELF_EMBEDDED_EXEC_SLICE THEN
    ASM_REWRITE_TAC[X64_LEN_READ_TEXT] THEN CONV_TAC NUM_REDUCE_CONV]);;

let X64_READ_SLICES = prove
 (`!m bias.
     x64_read_at m bias ==>
     x64_bytes_at m (W64 (1498592 + bias)) x64_dest_ptr /\
     x64_bytes_at m (W64 (1498596 + bias)) x64_capacity /\
     x64_bytes_at m (W64 (1498599 + bias)) x64_remaining /\
     x64_bytes_at m (W64 (1498602 + bias)) x64_copy_descriptor /\
     x64_bytes_at m (W64 (1498604 + bias)) x64_read_call_code`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_read_at; x64_read_text] THEN DISCH_TAC THEN
  let sl th =
    MP_TAC (MATCH_MP (fst (EQ_IMP_RULE (SPEC_ALL X64_BYTES_AT_APPEND))) th) THEN
    REWRITE_TAC[x64_dest_ptr; x64_capacity; x64_remaining; x64_copy_descriptor;
                x64_read_call_code; x64_read_disp; LENGTH_APPEND; LENGTH_MAP; LENGTH; X64_W64_SITE_OFFSET] THEN
    CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) in
  POP_ASSUM sl THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC sl) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC sl) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC sl) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_DECODE_DEST_PTR = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_dest_ptr tail) = SOME (XLea RSI (MK_addr R15 (SOME (R14, Sc1)) (W64 0)), 4)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_dest_ptr] THEN tail_decode_eval_rd);;

let X64_DECODE_CAPACITY = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_capacity tail) = SOME (XMov64 (XReg RDX) (XRM (XReg R13)), 3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_capacity] THEN tail_decode_eval_rd);;

let X64_DECODE_REMAINING = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_remaining tail) = SOME (XBin XSub (XReg RDX) (XRM (XReg R14)), 3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_remaining] THEN tail_decode_eval_rd);;

let X64_READ_CALL_TARGET = prove
 (`!p tail. x64_numeric_target p (APPEND x64_read_call_code tail) = w64_add (w64_offset p 5) (W64 1134783)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_target; x64_read_call_code; x64_read_disp; MAP; APPEND] THEN
  step_eval_rd [x64_displacement_target; x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rd) THEN step_eval_rd []);;

let X64_DECODE_READ_CALL = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_read_call_code tail) = SOME (XCall [], 5)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_read_call_code; x64_read_disp; MAP; APPEND] THEN
  step_eval_rd [x64_decode_at] THEN
  step_eval_rd [x64_relative] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv_rd) THEN REWRITE_TAC[] THEN
  step_eval_rd [x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rd) THEN step_eval_rd [] THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 232) (CONS (B8 191) (CONS (B8 80) (CONS (B8 17) (CONS (B8 0) tail))))) =
     w64_add (w64_offset p 5) (W64 1134783)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_read_call_code; x64_read_disp; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_READ_CALL_TARGET));
    REWRITE_TAC[]]);;

let x64_read_set_ptr = new_definition
 `x64_read_set_ptr (d:x64_data) : x64_data =
    x64_set_reg d RSI (w64_add (x64_regs d R15) (x64_regs d R14))`;;

let x64_read_set_cap = new_definition
 `x64_read_set_cap (d:x64_data) : x64_data =
    x64_set_reg (x64_read_set_ptr d) RDX (x64_regs d R13)`;;

let x64_read_subtract_used = new_definition
 `x64_read_subtract_used (d:x64_data) : x64_data =
    let x = x64_regs d RDX in
    let y = x64_regs d R14 in
    let v = w64_sub x y in
    x64_set_reg (x64_set_flags d (x64_sub_flags x y v)) RDX v`;;

let x64_read_args = new_definition
 `x64_read_args (d:x64_data) : x64_data =
    x64_copied_fd (x64_read_subtract_used (x64_read_set_cap d))`;;

let x64_read_call_state = new_definition
 `x64_read_call_state (bias:num) (d:x64_data) : x64_data =
    x64_call_state (x64_read_args d) (W64 (1498609 + bias))`;;

let x64_read_request = new_definition
 `x64_read_request (bias:num) (sp:num) (jobs:word64) (desc:word64) (cap:word64)
                   (size:word64) (ptr:word64) (out:x64_data) <=>
    x64_regs out RDI = W64 (x64_lo32 (U64 desc)) /\
    x64_regs out RSI = w64_add ptr size /\
    x64_regs out RDX = w64_sub cap size /\
    x64_regs out RBP = desc /\
    x64_regs out R13 = cap /\
    x64_regs out R14 = size /\
    x64_regs out R15 = ptr /\
    x64_regs out RSP = W64 sp /\
    x64_load 8 (x64_dmem out) (x64_regs out RSP) = SOME (U64 (W64 (1498609 + bias))) /\
    x64_load 8 (x64_dmem out) (W64 (sp + 40)) = SOME (U64 jobs)`;;

let X64_MAIN_READ_RUN = prove
 (`!bias d Q.
     x64_read_at (x64_dmem d) bias /\
     (?v. x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME v) /\
     Q (MK_x64_state (x64_read_call_state bias d) (W64 (2633392 + bias))) ==>
     x64_terminates x64_read_step Q (MK_x64_state d (W64 (1498592 + bias)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (X_CHOOSE_THEN `old:num` ASSUME_TAC) ASSUME_TAC)) THEN
  MATCH_MP_TAC X64_READ_TERMINATES_LIFT_OUTPUT THEN
  MP_TAC (MATCH_MP X64_READ_SLICES (ASSUME `x64_read_at (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* Step 1: lea rsi, [r15 + r14] *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r1. x64_current_bytes (x64_dmem d) (W64 (1498592 + bias)) 15 = APPEND x64_dest_ptr r1`
    (X_CHOOSE_THEN `r1:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[x64_dest_ptr; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_DEST_PTR; x64_interp_all; x64_eval_addr; x64_scale_val;
                  U64_W64; WORD64_MOD; MULT_CLAUSES; ADD_CLAUSES; X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[ADD_CLAUSES; GSYM w64_add; GSYM x64_read_set_ptr] THEN
  (* Step 2: mov rdx, r13 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r2. x64_current_bytes (x64_dmem (x64_read_set_ptr d)) (W64 (1498596 + bias)) 15 = APPEND x64_capacity r2`
    (X_CHOOSE_THEN `r2:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [REWRITE_TAC[x64_read_set_ptr; X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_capacity; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_CAPACITY; x64_interp_all; x64_read_op_all; x64_read_rm_all;
                  X64_READ_REG64; X64_WRITE_REG64; X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `x64_regs (x64_read_set_ptr d) R13 = x64_regs d R13` SUBST1_TAC THENL
   [REWRITE_TAC[x64_read_set_ptr; X64_REGS_SET_REG; distinctness "reg16"]; ALL_TAC] THEN
  REWRITE_TAC[GSYM x64_read_set_cap] THEN
  (* Step 3: sub rdx, r14 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r3. x64_current_bytes (x64_dmem (x64_read_set_cap d)) (W64 (1498599 + bias)) 15 = APPEND x64_remaining r3`
    (X_CHOOSE_THEN `r3:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [REWRITE_TAC[x64_read_set_cap; x64_read_set_ptr; X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_remaining; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_REMAINING; x64_interp_all; x64_read_op_all; x64_read_rm_all;
                  X64_READ_REG64; X64_WRITE_REG64; X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN
    `x64_set_reg (x64_set_flags (x64_read_set_cap d)
       (x64_sub_flags (x64_regs (x64_read_set_cap d) RDX) (x64_regs (x64_read_set_cap d) R14)
          (w64_sub (x64_regs (x64_read_set_cap d) RDX) (x64_regs (x64_read_set_cap d) R14))))
       RDX (w64_sub (x64_regs (x64_read_set_cap d) RDX) (x64_regs (x64_read_set_cap d) R14)) =
     x64_read_subtract_used (x64_read_set_cap d)` SUBST1_TAC THENL
   [REWRITE_TAC[x64_read_subtract_used; LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN REFL_TAC;
    ALL_TAC] THEN
  (* Step 4: mov edi, ebp *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r4. x64_current_bytes (x64_dmem (x64_read_subtract_used (x64_read_set_cap d))) (W64 (1498602 + bias)) 15 = APPEND x64_copy_descriptor r4`
    (X_CHOOSE_THEN `r4:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [REWRITE_TAC[x64_read_subtract_used; x64_read_set_cap; x64_read_set_ptr; LET_DEF; LET_END_DEF] THEN
      CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
      REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_copy_descriptor; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_COPY_DESCRIPTOR; x64_interp_all; x64_read_rm_all;
                  X64_MOV32_REG_EBP; X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM x64_low_reg; GSYM x64_copied_fd; GSYM x64_read_args] THEN
  (* Step 5: call read@PLT *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r5. x64_current_bytes (x64_dmem (x64_read_args d)) (W64 (1498604 + bias)) 15 = APPEND x64_read_call_code r5`
    (X_CHOOSE_THEN `r5:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [REWRITE_TAC[x64_read_args; x64_copied_fd; x64_read_subtract_used; x64_read_set_cap;
                  x64_read_set_ptr; LET_DEF; LET_END_DEF] THEN
      CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
      REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_read_call_code; x64_read_disp; LENGTH; LENGTH_MAP] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_READ_CALL; X64_READ_CALL_TARGET; x64_interp_all;
                  x64_write_mem_all; X64_DMEM_SET_REG; X64_W64_SITE_OFFSET; W64_ADD_W64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `x64_dmem (x64_read_args d) = x64_dmem d /\ x64_regs (x64_read_args d) RSP = x64_regs d RSP`
    (CONJUNCTS_THEN ASSUME_TAC) THENL
   [REWRITE_TAC[x64_read_args; x64_copied_fd; x64_read_subtract_used; x64_read_set_cap;
                x64_read_set_ptr; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS; X64_REGS_SET_REG; X64_REGS_SET_FLAGS; distinctness "reg16"];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_load 8 (x64_dmem (x64_read_args d)) (w64_sub (x64_regs (x64_read_args d) RSP) (W64 8)) = SOME old`
    SUBST1_TAC THENL
   [ASM_REWRITE_TAC[X64_W64_SUB_8] THEN ASM_REWRITE_TAC[GSYM x64_call_sp]; ALL_TAC] THEN
  REWRITE_TAC[] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  SUBGOAL_THEN `W64 ((1498609 + bias) + 1134783) = W64 (2633392 + bias)` SUBST1_TAC THENL
   [AP_TERM_TAC THEN SUBGOAL_THEN `(1498609 + bias) + 1134783 = (1498609 + 1134783) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  MATCH_MP_TAC X64_TERMINATES_BASE THEN
  SUBGOAL_THEN
    `x64_set_mem (x64_set_reg (x64_read_args d) RSP (w64_sub (x64_regs (x64_read_args d) RSP) (W64 8)))
       (x64_store 8 (x64_dmem (x64_read_args d)) (w64_sub (x64_regs (x64_read_args d) RSP) (W64 8))
         (U64 (W64 (1498609 + bias)))) =
     x64_read_call_state bias d` SUBST1_TAC THENL
   [REWRITE_TAC[x64_read_call_state; x64_call_state; x64_call_sp; X64_DMEM_SET_REG];
    FIRST_ASSUM ACCEPT_TAC]);;

let X64_MAIN_READ_REQUEST = prove
 (`!bias sp jobs desc cap size ptr d.
     2642696 + bias <= sp /\
     sp + 48 < WORD64_MOD /\
     x64_read_at (x64_dmem d) bias /\
     x64_input_ready sp jobs size ptr d /\
     x64_regs d RBP = desc /\
     x64_regs d R13 = cap ==>
     x64_terminates x64_read_step
       (\u. x64_pc u = W64 (2633392 + bias) /\
            x64_machine u = x64_read_call_state bias d /\
            x64_read_request bias sp jobs desc cap size ptr (x64_machine u) /\
            x64_dmem (x64_machine u) = x64_store 8 (x64_dmem d) (W64 sp) (U64 (W64 (1498609 + bias))) /\
            (!base_va xs. x64_bytes_at (x64_dmem d) (W64 (base_va + bias)) xs /\ base_va + LENGTH xs <= 2642696 ==>
              x64_bytes_at (x64_dmem (x64_machine u)) (W64 (base_va + bias)) xs))
       (MK_x64_state d (W64 (1498592 + bias)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_input_ready] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))) THEN
  MATCH_MP_TAC X64_MAIN_READ_RUN THEN REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
  BETA_TAC THEN REWRITE_TAC[x64_pc; x64_machine] THEN
  SUBGOAL_THEN `x64_call_sp d = W64 sp` ASSUME_TAC THENL
   [REWRITE_TAC[x64_call_sp] THEN ASM_REWRITE_TAC[X64_W64_ADD_SUB_8; X64_W64_SUB_8]; ALL_TAC] THEN
  SUBGOAL_THEN `x64_dmem (x64_read_args d) = x64_dmem d /\ x64_call_sp (x64_read_args d) = W64 sp`
    (CONJUNCTS_THEN ASSUME_TAC) THENL
   [REWRITE_TAC[x64_read_args; x64_copied_fd; x64_read_subtract_used; x64_read_set_cap;
                x64_read_set_ptr; x64_call_sp; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS; X64_REGS_SET_REG; X64_REGS_SET_FLAGS; distinctness "reg16"] THEN
    ASM_REWRITE_TAC[X64_W64_SUB_8] THEN ASM_REWRITE_TAC[GSYM x64_call_sp];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_dmem (x64_read_call_state bias d) = x64_store 8 (x64_dmem d) (W64 sp) (U64 (W64 (1498609 + bias)))`
    ASSUME_TAC THENL
   [REWRITE_TAC[x64_read_call_state; x64_call_state; X64_DMEM_SET_MEM; X64_DMEM_SET_REG] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sp + 8 < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 48` THEN
    ASM_REWRITE_TAC[LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[x64_read_request] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[x64_read_call_state; x64_call_state; x64_read_args; x64_copied_fd;
                  x64_read_subtract_used; x64_read_set_cap; x64_read_set_ptr; x64_low_reg;
                  LET_DEF; LET_END_DEF] THEN
      CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
      REWRITE_TAC[X64_REGS_SET_MEM; X64_REGS_SET_REG; X64_REGS_SET_FLAGS; distinctness "reg16"] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[x64_read_call_state; x64_call_state; x64_read_args; x64_copied_fd;
                  x64_read_subtract_used; x64_read_set_cap; x64_read_set_ptr;
                  LET_DEF; LET_END_DEF] THEN
      CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
      REWRITE_TAC[X64_REGS_SET_MEM; X64_REGS_SET_REG; X64_REGS_SET_FLAGS; distinctness "reg16"] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[x64_read_call_state; x64_call_state; x64_read_args; x64_copied_fd;
                  x64_read_subtract_used; x64_read_set_cap; x64_read_set_ptr;
                  LET_DEF; LET_END_DEF] THEN
      CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
      REWRITE_TAC[X64_REGS_SET_MEM; X64_REGS_SET_REG; X64_REGS_SET_FLAGS; distinctness "reg16"] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[x64_read_call_state; x64_call_state; x64_read_args; x64_copied_fd;
                  x64_read_subtract_used; x64_read_set_cap; x64_read_set_ptr;
                  LET_DEF; LET_END_DEF] THEN
      CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
      REWRITE_TAC[X64_REGS_SET_MEM; X64_REGS_SET_REG; X64_REGS_SET_FLAGS; distinctness "reg16"] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[x64_read_call_state; x64_call_state; x64_read_args; x64_copied_fd;
                  x64_read_subtract_used; x64_read_set_cap; x64_read_set_ptr;
                  LET_DEF; LET_END_DEF] THEN
      CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
      REWRITE_TAC[X64_REGS_SET_MEM; X64_REGS_SET_REG; X64_REGS_SET_FLAGS; distinctness "reg16"] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[x64_read_call_state; x64_call_state; x64_read_args; x64_copied_fd;
                  x64_read_subtract_used; x64_read_set_cap; x64_read_set_ptr;
                  LET_DEF; LET_END_DEF] THEN
      CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
      REWRITE_TAC[X64_REGS_SET_MEM; X64_REGS_SET_REG; X64_REGS_SET_FLAGS; distinctness "reg16"] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[x64_read_call_state; x64_call_state; x64_read_args; x64_copied_fd;
                  x64_read_subtract_used; x64_read_set_cap; x64_read_set_ptr;
                  LET_DEF; LET_END_DEF] THEN
      CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
      REWRITE_TAC[X64_REGS_SET_MEM; X64_REGS_SET_REG; X64_REGS_SET_FLAGS; distinctness "reg16"] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[x64_read_call_state; x64_call_state; X64_REGS_SET_MEM; X64_REGS_SET_REG] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `x64_regs (x64_read_call_state bias d) RSP = W64 sp` SUBST1_TAC THENL
       [REWRITE_TAC[x64_read_call_state; x64_call_state; X64_REGS_SET_MEM; X64_REGS_SET_REG] THEN
        FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[X64_LOAD_STORE_WORD]];
      ASM_REWRITE_TAC[] THEN
      TRANS_TAC EQ_TRANS `x64_load 8 (x64_dmem d) (W64 (sp + 40))` THEN CONJ_TAC THENL
       [MATCH_MP_TAC X64_STORE_PRESERVES_DISJOINT_WORD THEN
        MATCH_MP_TAC X64_APART_LOCALS THEN REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          REWRITE_TAC[GSYM ADD_ASSOC] THEN MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 48` THEN
          ASM_REWRITE_TAC[LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
          DISJ1_TAC THEN REWRITE_TAC[LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV];
        FIRST_ASSUM ACCEPT_TAC]];
    FIRST_ASSUM ACCEPT_TAC;
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC X64_STORE_DISJOINT_BYTES_BELOW THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let x64_malloc_frame = new_definition
 `x64_malloc_frame (bias:num) (sp:num) (sent:x64_data) (stop:x64_data) (p:word64) <=>
    x64_buffer_frame bias sp sent stop p /\
    x64_regs stop R13 = x64_regs sent R13`;;

let x64_first_read = new_definition
 `x64_first_read (bias:num) (sp:num) (jobs:word64) (path:word64) (desc:word64)
                 (cap:word64) (ptr:word64) (out:x64_data) <=>
    x64_read_request bias sp jobs desc cap (W64 0) ptr out /\
    x64_regs out RSI = ptr /\
    x64_regs out RDX = cap /\
    x64_regs out RBX = path /\
    1 <= U64 cap /\ U64 cap <= WORD64_HALF`;;

let X64_W64_ADD_ZERO_R = prove
 (`!x. w64_add x (W64 0) = x`,
  GEN_TAC THEN REWRITE_TAC[w64_add; U64_W64] THEN
  SUBGOAL_THEN `0 MOD WORD64_MOD = 0` SUBST1_TAC THENL
   [REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[ADD_CLAUSES; W64_U64]]);;

let X64_W64_SUB_ZERO_R = prove
 (`!x. w64_sub x (W64 0) = x`,
  GEN_TAC THEN REWRITE_TAC[w64_sub; U64_W64] THEN
  SUBGOAL_THEN `0 MOD WORD64_MOD = 0` SUBST1_TAC THENL
   [REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[SUB_0; W64_EQ_IFF; U64_W64] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM MOD_ADD_MOD] THEN
  REWRITE_TAC[MOD_REFL; ADD_CLAUSES; MOD_MOD_REFL] THEN
  MATCH_MP_TAC MOD_LT THEN REWRITE_TAC[U64_LT]);;

let X64_MAIN_MALLOC_RETURN = prove
 (`!bias sp jobs path desc cap sent stop p.
     2642696 + bias <= sp /\
     sp + 48 < WORD64_MOD /\
     x64_start_at (x64_dmem sent) bias /\
     x64_read_at (x64_dmem sent) bias /\
     x64_malloc_request bias sp jobs path desc cap sent /\
     x64_malloc_frame bias sp sent stop p ==>
     (x64_regs stop RAX = W64 0 ==>
        x64_terminates x64_read_step
          (\u. x64_pc u = W64 (1499633 + bias) /\
               x64_regs (x64_machine u) RBX = path /\
               x64_dmem (x64_machine u) = x64_dmem stop)
          (MK_x64_state stop p)) /\
     (~(x64_regs stop RAX = W64 0) ==>
        x64_terminates x64_read_step
          (\u. x64_pc u = W64 (2633392 + bias) /\
               x64_first_read bias sp jobs path desc cap (x64_regs stop RAX) (x64_machine u) /\
               x64_dmem (x64_machine u) = x64_store 8 (x64_dmem stop) (W64 sp) (U64 (W64 (1498609 + bias))) /\
               (!base_va xs. x64_bytes_at (x64_dmem stop) (W64 (base_va + bias)) xs /\ base_va + LENGTH xs <= 2642696 ==>
                 x64_bytes_at (x64_dmem (x64_machine u)) (W64 (base_va + bias)) xs))
          (MK_x64_state stop p))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_malloc_request; x64_malloc_frame; x64_buffer_frame] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)
      (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) ASSUME_TAC)))))) THEN
  SUBGOAL_THEN `x64_start_at (x64_dmem stop) bias /\ x64_read_at (x64_dmem stop) bias`
    (CONJUNCTS_THEN ASSUME_TAC) THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[x64_start_at] THEN MATCH_MP_TAC X64_RET_FRAME_PRESERVES_BELOW THEN
      EXISTS_TAC `sent:x64_data` THEN EXISTS_TAC `p:word64` THEN
      ASM_REWRITE_TAC[GSYM x64_start_at; X64_LEN_START_TEXT] THEN CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[x64_read_at] THEN MATCH_MP_TAC X64_RET_FRAME_PRESERVES_BELOW THEN
      EXISTS_TAC `sent:x64_data` THEN EXISTS_TAC `p:word64` THEN
      ASM_REWRITE_TAC[GSYM x64_read_at; X64_LEN_READ_TEXT] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_regs (x64_ret_data stop) RSP = W64 (sp + 8)` ASSUME_TAC THENL
   [REWRITE_TAC[x64_ret_data; X64_REGS_SET_REG] THEN
    MP_TAC (REWRITE_RULE[x64_ret_frame] (ASSUME `x64_ret_frame bias sent stop p`)) THEN
    DISCH_THEN (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
    ASM_REWRITE_TAC[W64_ADD_W64];
    ALL_TAC] THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [(* NULL branch *)
    MATCH_MP_TAC X64_TERMINATES_BIND THEN
    EXISTS_TAC `\u. u = MK_x64_state (x64_ret_data stop) (W64 (1498554 + bias))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC X64_READ_TERMINATES_LIFT_TEST THEN MATCH_MP_TAC X64_POPPED_RET THEN
      EXISTS_TAC `bias:num` THEN EXISTS_TAC `sent:x64_data` THEN EXISTS_TAC `W64 (1498554 + bias)` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `u1:x64_state` THEN BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC X64_MAIN_POINTER_GUARD THEN CONJ_TAC THENL
       [REWRITE_TAC[x64_ret_data; X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `af:bool` THEN BETA_TAC THEN
        REWRITE_TAC[x64_pc; x64_machine; x64_ret_data; X64_REGS_SET_FLAGS; X64_REGS_SET_REG;
                    X64_DMEM_SET_FLAGS; X64_DMEM_SET_REG; distinctness "reg16"] THEN
        ASM_REWRITE_TAC[U64_W64] THEN
        SUBGOAL_THEN `0 MOD WORD64_MOD = 0` SUBST1_TAC THENL
         [REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV; REWRITE_TAC[]]]];
    (* Non-NULL branch *)
    SUBGOAL_THEN `~(U64 (x64_regs stop RAX) = 0)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(x64_regs stop RAX = W64 0)` THEN
      ASM_REWRITE_TAC[W64_EQ_IFF; U64_W64] THEN REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    MATCH_MP_TAC X64_TERMINATES_BIND THEN
    EXISTS_TAC `\u. u = MK_x64_state (x64_ret_data stop) (W64 (1498554 + bias)) /\
                    x64_call_sp (x64_ret_data stop) = W64 sp /\
                    x64_load 8 (x64_dmem stop) (W64 sp) = SOME (U64 (W64 (1498554 + bias)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC X64_READ_TERMINATES_LIFT_TEST THEN MATCH_MP_TAC X64_POPPED_RET THEN
      EXISTS_TAC `bias:num` THEN EXISTS_TAC `sent:x64_data` THEN EXISTS_TAC `W64 (1498554 + bias)` THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `u1:x64_state` THEN BETA_TAC THEN
    DISCH_THEN (CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    MATCH_MP_TAC X64_TERMINATES_BIND THEN
    EXISTS_TAC `\u. ?af1. u = MK_x64_state (x64_set_flags (x64_ret_data stop)
                                (x64_flags_from_result (x64_regs stop RAX) F af1 F)) (W64 (1498563 + bias))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC X64_MAIN_POINTER_GUARD THEN CONJ_TAC THENL
       [REWRITE_TAC[x64_ret_data; X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `af1:bool` THEN BETA_TAC THEN EXISTS_TAC `af1:bool` THEN
        REWRITE_TAC[x64_ret_data; X64_REGS_SET_REG; distinctness "reg16"] THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    X_GEN_TAC `u2:x64_state` THEN BETA_TAC THEN DISCH_THEN (X_CHOOSE_THEN `af1:bool` SUBST1_TAC) THEN
    ABBREV_TAC `a = x64_set_flags (x64_ret_data stop) (x64_flags_from_result (x64_regs stop RAX) F af1 F)` THEN
    MATCH_MP_TAC X64_TERMINATES_BIND THEN
    EXISTS_TAC `\u. ?af2. u = MK_x64_state (x64_read_started a af2) (W64 (1498592 + bias))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC X64_MAIN_ENTER_READ THEN REPEAT CONJ_TAC THENL
       [EXPAND_TAC "a" THEN REWRITE_TAC[x64_ret_data; X64_DMEM_SET_FLAGS; X64_DMEM_SET_REG] THEN
        FIRST_ASSUM ACCEPT_TAC;
        EXPAND_TAC "a" THEN REWRITE_TAC[x64_ret_data; X64_REGS_SET_FLAGS; X64_REGS_SET_REG; distinctness "reg16"] THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `af2:bool` THEN BETA_TAC THEN EXISTS_TAC `af2:bool` THEN REFL_TAC];
      ALL_TAC] THEN
    X_GEN_TAC `u3:x64_state` THEN BETA_TAC THEN DISCH_THEN (X_CHOOSE_THEN `af2:bool` SUBST1_TAC) THEN
    ABBREV_TAC `r = x64_read_started a af2` THEN
    SUBGOAL_THEN
      `x64_dmem r = x64_dmem stop /\
       x64_regs r R14 = W64 0 /\
       x64_regs r R15 = x64_regs stop RAX /\
       x64_regs r RSP = W64 (sp + 8) /\
       x64_regs r RBP = desc /\
       x64_regs r R13 = cap /\
       x64_regs r RBX = path`
      (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
     [EXPAND_TAC "r" THEN EXPAND_TAC "a" THEN
      REWRITE_TAC[x64_read_started; x64_read_compare_cap; x64_read_doubled; x64_narrow_result;
                  x64_with_mapping; x64_ret_data; X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS;
                  X64_REGS_SET_REG; X64_REGS_SET_FLAGS; distinctness "reg16"; x64_lo32] THEN
      SUBGOAL_THEN `0 MOD 4294967296 = 0` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
      REWRITE_TAC[REWRITE_RULE[x64_ret_data; X64_REGS_SET_REG] (ASSUME `x64_regs (x64_ret_data stop) RSP = W64 (sp + 8)`)] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC X64_TERMINATES_WEAKEN THEN
    EXISTS_TAC `\u. x64_pc u = W64 (2633392 + bias) /\
                    x64_machine u = x64_read_call_state bias r /\
                    x64_read_request bias sp jobs desc cap (W64 0) (x64_regs stop RAX) (x64_machine u) /\
                    x64_dmem (x64_machine u) = x64_store 8 (x64_dmem r) (W64 sp) (U64 (W64 (1498609 + bias))) /\
                    (!base_va xs. x64_bytes_at (x64_dmem r) (W64 (base_va + bias)) xs /\ base_va + LENGTH xs <= 2642696 ==>
                      x64_bytes_at (x64_dmem (x64_machine u)) (W64 (base_va + bias)) xs)` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `u:x64_state` THEN BETA_TAC THEN
      DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[x64_first_read] THEN
        MP_TAC (REWRITE_RULE[x64_read_request] (ASSUME `x64_read_request bias sp jobs desc cap (W64 0) (x64_regs stop RAX) (x64_machine u)`)) THEN
        DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
        REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          ASM_REWRITE_TAC[X64_W64_ADD_ZERO_R];
          ASM_REWRITE_TAC[X64_W64_SUB_ZERO_R];
          ASM_REWRITE_TAC[x64_read_call_state; x64_call_state; x64_read_args; x64_copied_fd;
                          x64_read_subtract_used; x64_read_set_cap; x64_read_set_ptr; LET_DEF; LET_END_DEF] THEN
          CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
          REWRITE_TAC[X64_REGS_SET_MEM; X64_REGS_SET_REG; X64_REGS_SET_FLAGS; distinctness "reg16"] THEN
          FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC];
        ASM_REWRITE_TAC[];
        REWRITE_TAC[GSYM (ASSUME `x64_dmem r = x64_dmem stop`)] THEN FIRST_ASSUM ACCEPT_TAC];
      MATCH_MP_TAC X64_MAIN_READ_REQUEST THEN REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
       [ASM_REWRITE_TAC[];
        REWRITE_TAC[x64_input_ready] THEN REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
         [ASM_REWRITE_TAC[];
          EXISTS_TAC `U64 (W64 (1498554 + bias))` THEN
          ASM_REWRITE_TAC[x64_call_sp; X64_W64_ADD_SUB_8; X64_W64_SUB_8]]]]]);;

(* ------------------------------------------------------------------------- *)
(* Part 5: `X64MainReadBytes.v`, `X64MainReadEOF.v`, `X64MainReadBack.v`,    *)
(*         & `X64MainReadStep.v` — Prefix Bytes, EOF/Short/Full Read Returns *)
(* ------------------------------------------------------------------------- *)
let x64_used = new_definition
 `x64_used (xs:byte8 list) : word64 = W64 (LENGTH xs)`;;

let x64_below = new_definition
 `x64_below (sp:num) (ptr:word64) (cap:word64) <=> U64 ptr + U64 cap <= sp`;;

let x64_prefix_frame = new_definition
 `x64_prefix_frame (ptr:word64) (xs:byte8 list)
                   (before:word64->byte8 option) (after:word64->byte8 option) <=>
    !i. i < LENGTH xs ==> after (w64_offset ptr i) = before (w64_offset ptr i)`;;

let x64_prefix_read = new_definition
 `x64_prefix_read (bias:num) (sp:num) (jobs:word64) (desc:word64) (cap:word64)
                  (ptr:word64) (xs:byte8 list) (sent:x64_data) <=>
    x64_read_request bias sp jobs desc cap (x64_used xs) ptr sent /\
    x64_bytes_at (x64_dmem sent) ptr xs`;;

let X64_USED_EXACT = prove
 (`!xs. LENGTH xs < WORD64_MOD ==> U64 (x64_used xs) = LENGTH xs`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x64_used; U64_W64] THEN
  MATCH_MP_TAC MOD_LT THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_USED_ADD = prove
 (`!xs ys. w64_add (x64_used ys) (x64_used xs) = x64_used (APPEND xs ys)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_used; W64_ADD_W64; LENGTH_APPEND] THEN
  AP_TERM_TAC THEN MATCH_ACCEPT_TAC ADD_SYM);;

let X64_READ_DEST = prove
 (`!ptr xs. w64_add ptr (x64_used xs) = w64_offset ptr (LENGTH xs)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_used; w64_offset] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM W64_U64] THEN
  REWRITE_TAC[W64_ADD_W64]);;

let X64_U64_SUB_EXACT = prove
 (`!a b. U64 b <= U64 a ==> U64 (w64_sub a b) = U64 a - U64 b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[w64_sub; U64_W64] THEN
  SUBGOAL_THEN `U64 a + (WORD64_MOD - U64 b) = (U64 a - U64 b) + WORD64_MOD` SUBST1_TAC THENL
   [MP_TAC (SPECL [`U64 a`; `U64 b`] SUB_ADD) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC (SPECL [`WORD64_MOD`; `U64 b`] SUB_ADD) THEN
    SUBGOAL_THEN `U64 b <= WORD64_MOD` (fun h -> REWRITE_TAC[h]) THENL
     [MATCH_MP_TAC LT_IMP_LE THEN REWRITE_TAC[U64_LT]; DISCH_TAC] THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM (ASSUME `U64 a - U64 b + U64 b = U64 a`)] THEN
    REWRITE_TAC[GSYM ADD_ASSOC] THEN AP_TERM_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [ADD_SYM] THEN FIRST_ASSUM ACCEPT_TAC;
    GEN_REWRITE_TAC LAND_CONV [GSYM MOD_ADD_MOD] THEN
    REWRITE_TAC[MOD_REFL; ADD_CLAUSES; MOD_MOD_REFL] THEN
    MATCH_MP_TAC MOD_LT THEN MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `U64 a` THEN
    REWRITE_TAC[SUB_LE; U64_LT]]);;

let X64_W64_OFFSET_ADD = prove
 (`!p a b. w64_offset (w64_offset p a) b = w64_offset p (a + b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[w64_offset; W64_EQ_IFF; U64_W64] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM MOD_ADD_MOD] THEN
  REWRITE_TAC[MOD_MOD_REFL] THEN
  GEN_REWRITE_TAC LAND_CONV [MOD_ADD_MOD] THEN
  REWRITE_TAC[ADD_ASSOC]);;

let X64_BYTES_AT_JOIN = prove
 (`!m ptr xs ys.
     x64_bytes_at m ptr xs /\ x64_bytes_at m (w64_offset ptr (LENGTH xs)) ys ==>
     x64_bytes_at m ptr (APPEND xs ys)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[X64_BYTES_AT_INDEX; LENGTH_APPEND] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  DISJ_CASES_TAC (SPECL [`i:num`; `LENGTH (xs:byte8 list)`] LTE_CASES) THENL
   [ASM_SIMP_TAC[EL_APPEND] THEN FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    SUBGOAL_THEN `~(i < LENGTH (xs:byte8 list))` ASSUME_TAC THENL
     [REWRITE_TAC[NOT_LT] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[EL_APPEND] THEN
    SUBGOAL_THEN `i - LENGTH (xs:byte8 list) < LENGTH (ys:byte8 list)` ASSUME_TAC THENL
     [SUBGOAL_THEN `LENGTH (xs:byte8 list) + (i - LENGTH xs) < LENGTH xs + LENGTH (ys:byte8 list)` MP_TAC THENL
       [MP_TAC (SPECL [`i:num`; `LENGTH (xs:byte8 list)`] SUB_ADD) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN (fun h ->
          SUBGOAL_THEN `LENGTH (xs:byte8 list) + (i - LENGTH xs) = i` SUBST1_TAC THENL
           [GEN_REWRITE_TAC LAND_CONV [ADD_SYM] THEN ACCEPT_TAC h; FIRST_ASSUM ACCEPT_TAC]);
        REWRITE_TAC[LT_ADD_LCANCEL] THEN DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    MP_TAC (SPECL [`i:num`; `LENGTH (xs:byte8 list)`] SUB_ADD) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN (fun h ->
      SUBGOAL_THEN `w64_offset ptr i = w64_offset (w64_offset ptr (LENGTH (xs:byte8 list))) (i - LENGTH xs)` SUBST1_TAC THENL
       [REWRITE_TAC[X64_W64_OFFSET_ADD] THEN AP_TERM_TAC THEN
        GEN_REWRITE_TAC RAND_CONV [ADD_SYM] THEN CONV_TAC SYM_CONV THEN ACCEPT_TAC h;
        FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC])]);;

let X64_PREFIX_FRAME_BYTES = prove
 (`!ptr xs m m'.
     x64_bytes_at m ptr xs /\ x64_prefix_frame ptr xs m m' ==>
     x64_bytes_at m' ptr xs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[X64_BYTES_AT_INDEX; x64_prefix_frame] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[]);;

let X64_AT_REPLY = prove
 (`!bias sp jobs desc cap ptr xs sent stop ys.
     x64_prefix_read bias sp jobs desc cap ptr xs sent /\
     x64_prefix_frame ptr xs (x64_dmem sent) (x64_dmem stop) /\
     x64_bytes_at (x64_dmem stop) (x64_regs sent RSI) ys ==>
     x64_bytes_at (x64_dmem stop) ptr (APPEND xs ys)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_prefix_read; x64_read_request] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) ASSUME_TAC)
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MATCH_MP_TAC X64_BYTES_AT_JOIN THEN CONJ_TAC THENL
   [MATCH_MP_TAC X64_PREFIX_FRAME_BYTES THEN EXISTS_TAC `x64_dmem sent` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    SUBGOAL_THEN `w64_offset ptr (LENGTH (xs:byte8 list)) = x64_regs sent RSI` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[X64_READ_DEST]; FIRST_ASSUM ACCEPT_TAC]]);;

let X64_STORE_BYTES_BELOW_PREFIX = prove
 (`!sp ptr cap xs m v.
     sp + 8 < WORD64_MOD /\
     x64_below sp ptr cap /\
     LENGTH xs <= U64 cap /\
     x64_bytes_at m ptr xs ==>
     x64_bytes_at (x64_store 8 m (W64 sp) (U64 v)) ptr xs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_below] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  MATCH_MP_TAC X64_PREFIX_FRAME_BYTES THEN EXISTS_TAC `m:word64->byte8 option` THEN CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[x64_prefix_frame] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC X64_STORE_OUTSIDE THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REWRITE_TAC[w64_offset; W64_EQ_IFF; U64_W64] THEN
  SUBGOAL_THEN `U64 ptr + i < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `sp:num` THEN CONJ_TAC THENL
     [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `U64 ptr + U64 cap` THEN CONJ_TAC THENL
       [REWRITE_TAC[LT_ADD_LCANCEL] THEN MATCH_MP_TAC LTE_TRANS THEN
        EXISTS_TAC `LENGTH (xs:byte8 list)` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      MATCH_MP_TAC LT_IMP_LE THEN MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 8` THEN
      ASM_REWRITE_TAC[LE_ADD]];
    ALL_TAC] THEN
  SUBGOAL_THEN `sp MOD WORD64_MOD = sp` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 8` THEN
    ASM_REWRITE_TAC[LE_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN `sp + j < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 8` THEN
    ASM_REWRITE_TAC[LT_ADD_LCANCEL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `U64 ptr + i < sp + j` MP_TAC THENL
   [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `sp:num` THEN CONJ_TAC THENL
     [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `U64 ptr + U64 cap` THEN CONJ_TAC THENL
       [REWRITE_TAC[LT_ADD_LCANCEL] THEN MATCH_MP_TAC LTE_TRANS THEN
        EXISTS_TAC `LENGTH (xs:byte8 list)` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      REWRITE_TAC[LE_ADD]];
    ASM_REWRITE_TAC[LT_REFL]]);;

let X64_READ_REQUEST_BOUNDS = prove
 (`!bias sp jobs desc cap ptr xs sent.
     x64_prefix_read bias sp jobs desc cap ptr xs sent /\
     LENGTH xs < U64 cap ==>
     x64_regs sent RSI = w64_offset ptr (LENGTH xs) /\
     U64 (x64_regs sent RDX) = U64 cap - LENGTH xs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_prefix_read; x64_read_request] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) (K ALL_TAC)) ASSUME_TAC) THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[X64_READ_DEST];
    SUBGOAL_THEN `LENGTH (xs:byte8 list) < WORD64_MOD` ASSUME_TAC THENL
     [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `U64 cap` THEN ASM_REWRITE_TAC[U64_LT]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `U64 (x64_used xs) = LENGTH (xs:byte8 list)` ASSUME_TAC THENL
     [MATCH_MP_TAC X64_USED_EXACT THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `U64 (x64_used xs) <= U64 cap` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LT_IMP_LE THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[X64_U64_SUB_EXACT]]);;

let X64_POSITIVE_COUNT = prove
 (`!ys. 0 < LENGTH ys /\ LENGTH ys < WORD64_HALF ==>
        ~w64_msb (x64_used ys) /\ ~(x64_used ys = W64 0)`,
  GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `LENGTH (ys:byte8 list) < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `WORD64_HALF` THEN ASM_REWRITE_TAC[WORD64_HALF_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `U64 (x64_used ys) = LENGTH (ys:byte8 list)` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_USED_EXACT THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[w64_msb; NOT_LE];
    ASM_REWRITE_TAC[W64_EQ_IFF; U64_W64] THEN
    SUBGOAL_THEN `0 MOD WORD64_MOD = 0` SUBST1_TAC THENL
     [REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
      DISCH_TAC THEN UNDISCH_TAC `0 < LENGTH (ys:byte8 list)` THEN
      ASM_REWRITE_TAC[LT_REFL]]]);;

(* `X64MainReadEOF.v` concrete instruction slices & decoding *)
let x64_test_read      = new_definition `x64_test_read      : byte8 list = MAP B8 [72; 133; 192]`;;
let x64_jump_count     = new_definition `x64_jump_count     : byte8 list = MAP B8 [121; 57]`;;
let x64_add_count      = new_definition `x64_add_count      : byte8 list = MAP B8 [73; 1; 198]`;;
let x64_jump_end       = new_definition `x64_jump_end       : byte8 list = MAP B8 [116; 11]`;;
let x64_end_disp       = new_definition `x64_end_disp       : byte8 list = MAP B8 [71; 80; 17; 0]`;;
let x64_end_call_code  = new_definition `x64_end_call_code  : byte8 list = CONS (B8 232) x64_end_disp`;;
let x64_sign_text      = new_definition `x64_sign_text      : byte8 list = APPEND x64_test_read x64_jump_count`;;
let x64_count_text     = new_definition `x64_count_text     : byte8 list = APPEND x64_add_count (APPEND x64_test_read x64_jump_end)`;;
let x64_end_text       = new_definition `x64_end_text       : byte8 list = APPEND x64_copy_descriptor x64_end_call_code`;;

let x64_end_file = new_definition
 `x64_end_file (f:elf_file) <=>
    elf_file_at f 1494513 x64_sign_text /\
    elf_file_at f 1494575 x64_count_text /\
    elf_file_at f 1494594 x64_end_text`;;

let x64_end_at = new_definition
 `x64_end_at (m:word64->byte8 option) (bias:num) <=>
    x64_bytes_at m (W64 (1498609 + bias)) x64_sign_text /\
    x64_bytes_at m (W64 (1498671 + bias)) x64_count_text /\
    x64_bytes_at m (W64 (1498690 + bias)) x64_end_text`;;

let X64_LEN_END_TEXTS = prove
 (`LENGTH x64_sign_text = 5 /\ LENGTH x64_count_text = 8 /\ LENGTH x64_end_text = 7`,
  REWRITE_TAC[x64_sign_text; x64_count_text; x64_end_text; x64_test_read; x64_jump_count;
              x64_add_count; x64_jump_end; x64_copy_descriptor; x64_end_call_code; x64_end_disp;
              LENGTH_APPEND; LENGTH_MAP; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X64_ELF_EMBEDDED_END_FILE = prove
 (`!f bias value old.
     x64_end_file f /\ 2642696 + bias < WORD64_MOD ==>
     x64_end_at (elf_install_image f bias elf_checker_relocations value old) bias`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_end_file; x64_end_at] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `W64 (1498609 + bias) = W64 ((1494513 + 4096) + bias)` SUBST1_TAC THENL
     [AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
      MATCH_MP_TAC X64_ELF_EMBEDDED_EXEC_SLICE THEN ASM_REWRITE_TAC[X64_LEN_END_TEXTS] THEN CONV_TAC NUM_REDUCE_CONV];
    SUBGOAL_THEN `W64 (1498671 + bias) = W64 ((1494575 + 4096) + bias)` SUBST1_TAC THENL
     [AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
      MATCH_MP_TAC X64_ELF_EMBEDDED_EXEC_SLICE THEN ASM_REWRITE_TAC[X64_LEN_END_TEXTS] THEN CONV_TAC NUM_REDUCE_CONV];
    SUBGOAL_THEN `W64 (1498690 + bias) = W64 ((1494594 + 4096) + bias)` SUBST1_TAC THENL
     [AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
      MATCH_MP_TAC X64_ELF_EMBEDDED_EXEC_SLICE THEN ASM_REWRITE_TAC[X64_LEN_END_TEXTS] THEN CONV_TAC NUM_REDUCE_CONV]]);;

let X64_END_SLICES = prove
 (`!m bias.
     x64_end_at m bias ==>
     x64_bytes_at m (W64 (1498609 + bias)) x64_test_read /\
     x64_bytes_at m (W64 (1498612 + bias)) x64_jump_count /\
     x64_bytes_at m (W64 (1498671 + bias)) x64_add_count /\
     x64_bytes_at m (W64 (1498674 + bias)) x64_test_read /\
     x64_bytes_at m (W64 (1498677 + bias)) x64_jump_end /\
     x64_bytes_at m (W64 (1498690 + bias)) x64_copy_descriptor /\
     x64_bytes_at m (W64 (1498692 + bias)) x64_end_call_code`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_end_at; x64_sign_text; x64_count_text; x64_end_text] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  let sl th =
    MP_TAC (MATCH_MP (fst (EQ_IMP_RULE (SPEC_ALL X64_BYTES_AT_APPEND))) th) THEN
    REWRITE_TAC[x64_test_read; x64_jump_count; x64_add_count; x64_jump_end;
                x64_copy_descriptor; x64_end_call_code; x64_end_disp;
                LENGTH_APPEND; LENGTH_MAP; LENGTH; X64_W64_SITE_OFFSET] THEN
    CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) in
  sl (ASSUME `x64_bytes_at m (W64 (1498609 + bias)) (APPEND x64_test_read x64_jump_count)`) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  sl (ASSUME `x64_bytes_at m (W64 (1498671 + bias)) (APPEND x64_add_count (APPEND x64_test_read x64_jump_end))`) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC sl) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  sl (ASSUME `x64_bytes_at m (W64 (1498690 + bias)) (APPEND x64_copy_descriptor x64_end_call_code)`) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_JUMP_COUNT_TARGET = prove
 (`!p tail. x64_numeric_target p (APPEND x64_jump_count tail) = w64_add (w64_offset p 2) (W64 57)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_target; x64_jump_count; MAP; APPEND] THEN
  step_eval_rd [x64_displacement_target; x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rd) THEN step_eval_rd []);;

let X64_DECODE_JUMP_COUNT = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_jump_count tail) = SOME (XJumpIf CNS [], 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_jump_count; MAP; APPEND] THEN
  step_eval_rd [x64_decode_at] THEN
  step_eval_rd [x64_relative_cond; x64_decode_cond; x64_relative] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv_rd) THEN REWRITE_TAC[] THEN
  step_eval_rd [x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rd) THEN step_eval_rd [] THEN
  SUBGOAL_THEN `x64_numeric_target p (CONS (B8 121) (CONS (B8 57) tail)) = w64_add (w64_offset p 2) (W64 57)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_jump_count; MAP; APPEND] (SPECL [`p:word64`; `tail:byte8 list`] X64_JUMP_COUNT_TARGET));
    REWRITE_TAC[]]);;

let X64_DECODE_ADD_COUNT = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_add_count tail) = SOME (XBin XAdd (XReg R14) (XRM (XReg RAX)), 3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_add_count] THEN tail_decode_eval_rd);;

let X64_JUMP_END_TARGET = prove
 (`!p tail. x64_numeric_target p (APPEND x64_jump_end tail) = w64_add (w64_offset p 2) (W64 11)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_target; x64_jump_end; MAP; APPEND] THEN
  step_eval_rd [x64_displacement_target; x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rd) THEN step_eval_rd []);;

let X64_DECODE_JUMP_END = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_jump_end tail) = SOME (XJumpIf CE [], 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_jump_end; MAP; APPEND] THEN
  step_eval_rd [x64_decode_at] THEN
  step_eval_rd [x64_relative_cond; x64_decode_cond; x64_relative] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv_rd) THEN REWRITE_TAC[] THEN
  step_eval_rd [x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rd) THEN step_eval_rd [] THEN
  SUBGOAL_THEN `x64_numeric_target p (CONS (B8 116) (CONS (B8 11) tail)) = w64_add (w64_offset p 2) (W64 11)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_jump_end; MAP; APPEND] (SPECL [`p:word64`; `tail:byte8 list`] X64_JUMP_END_TARGET));
    REWRITE_TAC[]]);;

let X64_END_CALL_TARGET = prove
 (`!p tail. x64_numeric_target p (APPEND x64_end_call_code tail) = w64_add (w64_offset p 5) (W64 1134663)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_target; x64_end_call_code; x64_end_disp; MAP; APPEND] THEN
  step_eval_rd [x64_displacement_target; x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rd) THEN step_eval_rd []);;

let X64_DECODE_END_CALL = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_end_call_code tail) = SOME (XCall [], 5)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_end_call_code; x64_end_disp; MAP; APPEND] THEN
  step_eval_rd [x64_decode_at] THEN
  step_eval_rd [x64_relative] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv_rd) THEN REWRITE_TAC[] THEN
  step_eval_rd [x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rd) THEN step_eval_rd [] THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 232) (CONS (B8 71) (CONS (B8 80) (CONS (B8 17) (CONS (B8 0) tail))))) =
     w64_add (w64_offset p 5) (W64 1134663)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_end_call_code; x64_end_disp; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_END_CALL_TARGET));
    REWRITE_TAC[]]);;

let x64_read_advanced = new_definition
 `x64_read_advanced (d:x64_data) : x64_data =
    let x = x64_regs d RAX in
    let y = x64_regs d R14 in
    let v = w64_add y x in
    x64_set_reg (x64_set_flags d (x64_add_flags x y v)) R14 v`;;

let x64_after_read = new_definition
 `x64_after_read (d:x64_data) (af1:bool) (af2:bool) : x64_data =
    let a = x64_read_advanced (x64_set_flags d (x64_flags_from_result (x64_regs d RAX) F af1 F)) in
    x64_set_flags a (x64_flags_from_result (x64_regs a RAX) F af2 F)`;;

let x64_end_call_state = new_definition
 `x64_end_call_state (bias:num) (d:x64_data) : x64_data =
    x64_call_state (x64_copied_fd d) (W64 (1498697 + bias))`;;

let x64_read_frame = new_definition
 `x64_read_frame (bias:num) (sp:num) (sent:x64_data) (stop:x64_data) (p:word64) <=>
    x64_close_frame bias sp sent stop p /\
    x64_regs stop RBP = x64_regs sent RBP /\
    x64_regs stop R13 = x64_regs sent R13`;;

let X64_MAIN_READ_RESULT = prove
 (`!bias d Q.
     x64_end_at (x64_dmem d) bias /\
     ~w64_msb (x64_regs d RAX) /\
     (!af1 af2. Q (MK_x64_state (x64_after_read d af1 af2)
                     (W64 ((if U64 (x64_regs d RAX) = 0 then 1498690 else 1498679) + bias)))) ==>
     x64_terminates x64_read_step Q (MK_x64_state d (W64 (1498609 + bias)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC X64_READ_TERMINATES_LIFT_OUTPUT THEN
  MP_TAC (MATCH_MP X64_END_SLICES (ASSUME `x64_end_at (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* Step 1: test rax, rax *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  SUBGOAL_THEN `?r1. x64_current_bytes (x64_dmem d) (W64 (1498609 + bias)) 15 = APPEND x64_ptr_test r1`
    (X_CHOOSE_THEN `r1:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [REWRITE_TAC[x64_ptr_test; GSYM x64_test_read] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_ptr_test; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_PTR_TEST_NONE; X64_DECODE_EXTRA_PTR_TEST;
                  x64_run_extra_all; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  X_GEN_TAC `af1:bool` THEN
  ABBREV_TAC `d1 = x64_set_flags d (x64_flags_from_result (x64_regs d RAX) F af1 F)` THEN
  (* Step 2: jns +57 -> 1498671 + bias *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r2. x64_current_bytes (x64_dmem d1) (W64 (1498612 + bias)) 15 = APPEND x64_jump_count r2`
    (X_CHOOSE_THEN `r2:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "d1" THEN REWRITE_TAC[X64_DMEM_SET_FLAGS] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_jump_count; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_JUMP_COUNT; X64_JUMP_COUNT_TARGET; x64_interp_all;
                  X64_W64_SITE_OFFSET; W64_ADD_W64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `x64_test_cond CNS (x64_stat d1) <=> T` SUBST1_TAC THENL
   [EXPAND_TAC "d1" THEN
    REWRITE_TAC[x64_test_cond; X64_STAT_SET_FLAGS; x64_flags_from_result; fl_sf] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `W64 ((1498614 + bias) + 57) = W64 (1498671 + bias)` SUBST1_TAC THENL
   [AP_TERM_TAC THEN SUBGOAL_THEN `(1498614 + bias) + 57 = (1498614 + 57) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  (* Step 3: add r14, rax *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r3. x64_current_bytes (x64_dmem d1) (W64 (1498671 + bias)) 15 = APPEND x64_add_count r3`
    (X_CHOOSE_THEN `r3:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "d1" THEN REWRITE_TAC[X64_DMEM_SET_FLAGS] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_add_count; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_ADD_COUNT; x64_interp_all; x64_read_op_all; x64_read_rm_all;
                  X64_READ_REG64; X64_WRITE_REG64; X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN
    `x64_set_reg (x64_set_flags d1 (x64_add_flags (x64_regs d1 RAX) (x64_regs d1 R14)
       (w64_add (x64_regs d1 R14) (x64_regs d1 RAX)))) R14 (w64_add (x64_regs d1 R14) (x64_regs d1 RAX)) =
     x64_read_advanced d1` SUBST1_TAC THENL
   [REWRITE_TAC[x64_read_advanced; LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN REFL_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `d2 = x64_read_advanced d1` THEN
  (* Step 4: test rax, rax *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  SUBGOAL_THEN `?r4. x64_current_bytes (x64_dmem d2) (W64 (1498674 + bias)) 15 = APPEND x64_ptr_test r4`
    (X_CHOOSE_THEN `r4:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "d2" THEN EXPAND_TAC "d1" THEN
      REWRITE_TAC[x64_read_advanced; LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
      REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS; x64_ptr_test; GSYM x64_test_read] THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_ptr_test; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_PTR_TEST_NONE; X64_DECODE_EXTRA_PTR_TEST;
                  x64_run_extra_all; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  X_GEN_TAC `af2:bool` THEN
  SUBGOAL_THEN `x64_set_flags d2 (x64_flags_from_result (x64_regs d2 RAX) F af2 F) = x64_after_read d af1 af2`
    SUBST1_TAC THENL
   [EXPAND_TAC "d2" THEN EXPAND_TAC "d1" THEN REWRITE_TAC[x64_after_read; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN REFL_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `d3 = x64_after_read d af1 af2` THEN
  (* Step 5: je +11 -> 1498690 + bias / 1498679 + bias *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r5. x64_current_bytes (x64_dmem d3) (W64 (1498677 + bias)) 15 = APPEND x64_jump_end r5`
    (X_CHOOSE_THEN `r5:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "d3" THEN REWRITE_TAC[x64_after_read; x64_read_advanced; LET_DEF; LET_END_DEF] THEN
      CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
      REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_jump_end; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_JUMP_END; X64_JUMP_END_TARGET; x64_interp_all;
                  X64_W64_SITE_OFFSET; W64_ADD_W64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `W64 ((1498679 + bias) + 11) = W64 (1498690 + bias)` SUBST1_TAC THENL
   [AP_TERM_TAC THEN SUBGOAL_THEN `(1498679 + bias) + 11 = (1498679 + 11) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_test_cond CE (x64_stat d3) <=> U64 (x64_regs d RAX) = 0` SUBST1_TAC THENL
   [EXPAND_TAC "d3" THEN REWRITE_TAC[x64_after_read; x64_read_advanced; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[x64_test_cond; X64_STAT_SET_FLAGS; X64_REGS_SET_REG; X64_REGS_SET_FLAGS;
                distinctness "reg16"; x64_flags_from_result; fl_zf];
    ALL_TAC] THEN
  COND_CASES_TAC THEN MATCH_MP_TAC X64_TERMINATES_BASE THEN
  EXPAND_TAC "d3" THEN
  UNDISCH_TAC `!af1 af2. (Q:x64_state->bool) (MK_x64_state (x64_after_read d af1 af2) (W64 ((if U64 (x64_regs d RAX) = 0 then 1498690 else 1498679) + bias)))` THEN
  DISCH_THEN (MP_TAC o SPECL [`af1:bool`; `af2:bool`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC);;

let X64_MAIN_END_CALL = prove
 (`!bias d Q.
     x64_end_at (x64_dmem d) bias /\
     (?v. x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME v) /\
     Q (MK_x64_state (x64_end_call_state bias d) (W64 (2633360 + bias))) ==>
     x64_terminates x64_read_step Q (MK_x64_state d (W64 (1498690 + bias)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (X_CHOOSE_THEN `old:num` ASSUME_TAC) ASSUME_TAC)) THEN
  MATCH_MP_TAC X64_READ_TERMINATES_LIFT_OUTPUT THEN
  MP_TAC (MATCH_MP X64_END_SLICES (ASSUME `x64_end_at (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* Step 1: mov edi, ebp *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r1. x64_current_bytes (x64_dmem d) (W64 (1498690 + bias)) 15 = APPEND x64_copy_descriptor r1`
    (X_CHOOSE_THEN `r1:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[x64_copy_descriptor; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_COPY_DESCRIPTOR; x64_interp_all; x64_read_rm_all;
                  X64_MOV32_REG_EBP; X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM x64_low_reg; GSYM x64_copied_fd] THEN
  (* Step 2: call close@PLT *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r2. x64_current_bytes (x64_dmem (x64_copied_fd d)) (W64 (1498692 + bias)) 15 = APPEND x64_end_call_code r2`
    (X_CHOOSE_THEN `r2:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [REWRITE_TAC[x64_copied_fd; X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_end_call_code; x64_end_disp; LENGTH; LENGTH_MAP] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_END_CALL; X64_END_CALL_TARGET; x64_interp_all;
                  x64_write_mem_all; x64_copied_fd; X64_DMEM_SET_REG;
                  X64_REGS_SET_REG; distinctness "reg16"; X64_W64_SITE_OFFSET; W64_ADD_W64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `x64_load 8 (x64_dmem d) (w64_sub (x64_regs d RSP) (W64 8)) = SOME old` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[X64_W64_SUB_8] THEN ASM_REWRITE_TAC[GSYM x64_call_sp]; ALL_TAC] THEN
  REWRITE_TAC[] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  SUBGOAL_THEN `W64 ((1498697 + bias) + 1134663) = W64 (2633360 + bias)` SUBST1_TAC THENL
   [AP_TERM_TAC THEN SUBGOAL_THEN `(1498697 + bias) + 1134663 = (1498697 + 1134663) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  MATCH_MP_TAC X64_TERMINATES_BASE THEN
  SUBGOAL_THEN
    `x64_set_mem (x64_set_reg (x64_set_reg d RDI (W64 (x64_low_reg d RBP))) RSP (w64_sub (x64_regs d RSP) (W64 8)))
       (x64_store 8 (x64_dmem d) (w64_sub (x64_regs d RSP) (W64 8)) (U64 (W64 (1498697 + bias)))) =
     x64_end_call_state bias d` SUBST1_TAC THENL
   [REWRITE_TAC[x64_end_call_state; x64_call_state; x64_call_sp; x64_copied_fd;
                X64_DMEM_SET_REG; X64_REGS_SET_REG; distinctness "reg16"];
    FIRST_ASSUM ACCEPT_TAC]);;

let X64_MAIN_READ_RETURN = prove
 (`!bias sp jobs desc cap size ptr sent stop p.
     2642696 + bias <= sp /\
     sp + 48 < WORD64_MOD /\
     x64_end_at (x64_dmem sent) bias /\
     x64_read_request bias sp jobs desc cap size ptr sent /\
     x64_read_frame bias sp sent stop p /\
     ~w64_msb (x64_regs stop RAX) ==>
     (x64_regs stop RAX = W64 0 ==>
        x64_terminates x64_read_step
          (\u. x64_pc u = W64 (2633360 + bias) /\
               x64_close_at_call F bias sp jobs desc size ptr (x64_machine u) /\
               x64_dmem (x64_machine u) = x64_store 8 (x64_dmem stop) (W64 sp) (U64 (W64 (1498697 + bias))) /\
               (!base_va xs. x64_bytes_at (x64_dmem stop) (W64 (base_va + bias)) xs /\ base_va + LENGTH xs <= 2642696 ==>
                 x64_bytes_at (x64_dmem (x64_machine u)) (W64 (base_va + bias)) xs))
          (MK_x64_state stop p)) /\
     (~(x64_regs stop RAX = W64 0) ==>
        x64_terminates x64_read_step
          (\u. x64_pc u = W64 (1498679 + bias) /\
               x64_input_ready sp jobs (w64_add (x64_regs stop RAX) size) ptr (x64_machine u) /\
               x64_regs (x64_machine u) R13 = cap /\
               x64_regs (x64_machine u) RBP = desc /\
               x64_dmem (x64_machine u) = x64_dmem stop)
          (MK_x64_state stop p))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_read_request; x64_read_frame; x64_close_frame] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)
      (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)
        (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) ASSUME_TAC))))) THEN
  SUBGOAL_THEN `x64_end_at (x64_dmem stop) bias` ASSUME_TAC THENL
   [MP_TAC (REWRITE_RULE[x64_end_at] (ASSUME `x64_end_at (x64_dmem sent) bias`)) THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    REWRITE_TAC[x64_end_at] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC X64_RET_FRAME_PRESERVES_BELOW THEN EXISTS_TAC `sent:x64_data` THEN EXISTS_TAC `p:word64` THEN
    ASM_REWRITE_TAC[X64_LEN_END_TEXTS] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `sp + 8 < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 48` THEN
    ASM_REWRITE_TAC[LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_regs (x64_ret_data stop) RSP = W64 (sp + 8)` ASSUME_TAC THENL
   [REWRITE_TAC[x64_ret_data; X64_REGS_SET_REG] THEN
    MP_TAC (REWRITE_RULE[x64_ret_frame] (ASSUME `x64_ret_frame bias sent stop p`)) THEN
    DISCH_THEN (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
    ASM_REWRITE_TAC[W64_ADD_W64];
    ALL_TAC] THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [(* EOF branch: RAX = W64 0 *)
    MATCH_MP_TAC X64_TERMINATES_BIND THEN
    EXISTS_TAC `\u. u = MK_x64_state (x64_ret_data stop) (W64 (1498609 + bias)) /\
                    x64_call_sp (x64_ret_data stop) = W64 sp /\
                    x64_load 8 (x64_dmem stop) (W64 sp) = SOME (U64 (W64 (1498609 + bias)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC X64_READ_TERMINATES_LIFT_TEST THEN MATCH_MP_TAC X64_POPPED_RET THEN
      EXISTS_TAC `bias:num` THEN EXISTS_TAC `sent:x64_data` THEN EXISTS_TAC `W64 (1498609 + bias)` THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `u1:x64_state` THEN BETA_TAC THEN
    DISCH_THEN (CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    MATCH_MP_TAC X64_TERMINATES_BIND THEN
    EXISTS_TAC `\u. ?af1 af2. u = MK_x64_state (x64_after_read (x64_ret_data stop) af1 af2) (W64 (1498690 + bias))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC X64_MAIN_READ_RESULT THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[x64_ret_data; X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[x64_ret_data; X64_REGS_SET_REG; distinctness "reg16"] THEN FIRST_ASSUM ACCEPT_TAC;
        REPEAT GEN_TAC THEN BETA_TAC THEN MAP_EVERY EXISTS_TAC [`af1:bool`; `af2:bool`] THEN
        REWRITE_TAC[x64_ret_data; X64_REGS_SET_REG; distinctness "reg16"] THEN
        ASM_REWRITE_TAC[U64_W64] THEN
        SUBGOAL_THEN `0 MOD WORD64_MOD = 0` SUBST1_TAC THENL
         [REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV; REWRITE_TAC[]]];
      ALL_TAC] THEN
    X_GEN_TAC `u2:x64_state` THEN BETA_TAC THEN
    DISCH_THEN (X_CHOOSE_THEN `af1:bool` (X_CHOOSE_THEN `af2:bool` SUBST1_TAC)) THEN
    ABBREV_TAC `a = x64_after_read (x64_ret_data stop) af1 af2` THEN
    SUBGOAL_THEN
      `x64_dmem a = x64_dmem stop /\
       x64_call_sp a = W64 sp /\
       x64_regs a RBP = desc /\
       x64_regs a R14 = size /\
       x64_regs a R15 = ptr`
      (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
     [EXPAND_TAC "a" THEN
      REWRITE_TAC[x64_after_read; x64_read_advanced; x64_call_sp; x64_ret_data; LET_DEF; LET_END_DEF] THEN
      CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
      REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS; X64_REGS_SET_REG; X64_REGS_SET_FLAGS; distinctness "reg16"] THEN
      REWRITE_TAC[REWRITE_RULE[x64_ret_data; X64_REGS_SET_REG] (ASSUME `x64_regs (x64_ret_data stop) RSP = W64 (sp + 8)`)] THEN
      ASM_REWRITE_TAC[X64_W64_ADD_ZERO_R; X64_W64_SUB_8];
      ALL_TAC] THEN
    MATCH_MP_TAC X64_MAIN_END_CALL THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      EXISTS_TAC `U64 (W64 (1498609 + bias))` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    BETA_TAC THEN REWRITE_TAC[x64_pc; x64_machine] THEN
    SUBGOAL_THEN `x64_dmem (x64_end_call_state bias a) = x64_store 8 (x64_dmem stop) (W64 sp) (U64 (W64 (1498697 + bias)))`
      ASSUME_TAC THENL
     [REWRITE_TAC[x64_end_call_state; x64_call_state; x64_call_sp; x64_copied_fd;
                  X64_DMEM_SET_MEM; X64_DMEM_SET_REG; X64_REGS_SET_REG; distinctness "reg16"] THEN
      ASM_REWRITE_TAC[X64_W64_SUB_8] THEN ASM_REWRITE_TAC[GSYM x64_call_sp];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[x64_close_at_call; x64_close_return_site] THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[x64_end_call_state; x64_call_state; x64_copied_fd; x64_low_reg;
                    X64_REGS_SET_MEM; X64_REGS_SET_REG; distinctness "reg16"] THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[x64_end_call_state; x64_call_state; x64_copied_fd;
                    X64_REGS_SET_MEM; X64_REGS_SET_REG; distinctness "reg16"] THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[x64_end_call_state; x64_call_state; x64_copied_fd;
                    X64_REGS_SET_MEM; X64_REGS_SET_REG; distinctness "reg16"] THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[x64_end_call_state; x64_call_state; x64_call_sp; x64_copied_fd;
                    X64_REGS_SET_MEM; X64_REGS_SET_REG; distinctness "reg16"] THEN ASM_REWRITE_TAC[X64_W64_SUB_8] THEN ASM_REWRITE_TAC[GSYM x64_call_sp];
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `x64_regs (x64_end_call_state bias a) RSP = W64 sp` SUBST1_TAC THENL
         [REWRITE_TAC[x64_end_call_state; x64_call_state; x64_call_sp; x64_copied_fd;
                      X64_REGS_SET_MEM; X64_REGS_SET_REG; distinctness "reg16"] THEN ASM_REWRITE_TAC[X64_W64_SUB_8] THEN ASM_REWRITE_TAC[GSYM x64_call_sp];
          REWRITE_TAC[X64_LOAD_STORE_WORD]];
        ASM_REWRITE_TAC[] THEN
        TRANS_TAC EQ_TRANS `x64_load 8 (x64_dmem stop) (W64 (sp + 40))` THEN CONJ_TAC THENL
         [MATCH_MP_TAC X64_STORE_PRESERVES_DISJOINT_WORD THEN
          MATCH_MP_TAC X64_APART_LOCALS THEN REPEAT CONJ_TAC THENL
           [FIRST_ASSUM ACCEPT_TAC;
            REWRITE_TAC[GSYM ADD_ASSOC] THEN MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 48` THEN
            ASM_REWRITE_TAC[LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
            DISJ1_TAC THEN REWRITE_TAC[LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV];
          ASM_REWRITE_TAC[]]];
      FIRST_ASSUM ACCEPT_TAC;
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC X64_STORE_DISJOINT_BYTES_BELOW THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    (* Positive read branch: RAX <> W64 0 *)
    SUBGOAL_THEN `~(U64 (x64_regs stop RAX) = 0)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(x64_regs stop RAX = W64 0)` THEN
      ASM_REWRITE_TAC[W64_EQ_IFF; U64_W64] THEN REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    MATCH_MP_TAC X64_TERMINATES_BIND THEN
    EXISTS_TAC `\u. u = MK_x64_state (x64_ret_data stop) (W64 (1498609 + bias)) /\
                    x64_call_sp (x64_ret_data stop) = W64 sp /\
                    x64_load 8 (x64_dmem stop) (W64 sp) = SOME (U64 (W64 (1498609 + bias)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC X64_READ_TERMINATES_LIFT_TEST THEN MATCH_MP_TAC X64_POPPED_RET THEN
      EXISTS_TAC `bias:num` THEN EXISTS_TAC `sent:x64_data` THEN EXISTS_TAC `W64 (1498609 + bias)` THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `u1:x64_state` THEN BETA_TAC THEN
    DISCH_THEN (CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    MATCH_MP_TAC X64_MAIN_READ_RESULT THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[x64_ret_data; X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_ret_data; X64_REGS_SET_REG; distinctness "reg16"] THEN FIRST_ASSUM ACCEPT_TAC;
      REPEAT GEN_TAC THEN BETA_TAC THEN
      REWRITE_TAC[x64_pc; x64_machine; x64_input_ready; x64_after_read; x64_read_advanced;
                  x64_ret_data; x64_call_sp; LET_DEF; LET_END_DEF] THEN
      CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
      REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS; X64_REGS_SET_REG; X64_REGS_SET_FLAGS; distinctness "reg16"] THEN
      ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[w64_add] THEN AP_TERM_TAC THEN MATCH_ACCEPT_TAC ADD_SYM;
        REWRITE_TAC[REWRITE_RULE[x64_ret_data; X64_REGS_SET_REG] (ASSUME `x64_regs (x64_ret_data stop) RSP = W64 (sp + 8)`)];
        EXISTS_TAC `U64 (W64 (1498609 + bias))` THEN
        SUBGOAL_THEN `w64_sub (w64_add (x64_regs stop RSP) (W64 8)) (W64 8) = W64 sp` SUBST1_TAC THENL
         [REWRITE_TAC[REWRITE_RULE[x64_ret_data; X64_REGS_SET_REG] (ASSUME `x64_regs (x64_ret_data stop) RSP = W64 (sp + 8)`)] THEN
          REWRITE_TAC[X64_W64_ADD_SUB_8; X64_W64_SUB_8];
          FIRST_ASSUM ACCEPT_TAC]]]]);;

(* `X64MainReadBack.v`: `1498679 + bias` -> loop back (`1498592`) or grow (`1498635`) *)
let x64_to_read    = new_definition `x64_to_read    : byte8 list = MAP B8 [117; 160]`;;
let x64_to_realloc = new_definition `x64_to_realloc : byte8 list = MAP B8 [235; 201]`;;
let x64_back_text  = new_definition
 `x64_back_text : byte8 list =
    APPEND x64_double_count (APPEND x64_cmp_cap (APPEND x64_to_read x64_to_realloc))`;;

let x64_back_at = new_definition
 `x64_back_at (m:word64->byte8 option) (bias:num) <=>
    x64_bytes_at m (W64 (1498679 + bias)) x64_back_text`;;

let X64_LEN_BACK_TEXT = prove
 (`LENGTH x64_back_text = 11`,
  REWRITE_TAC[x64_back_text; x64_double_count; x64_cmp_cap; x64_to_read; x64_to_realloc;
              LENGTH_APPEND; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;

let X64_ELF_EMBEDDED_BACK_TEXT = prove
 (`!f bias value old.
     elf_file_at f 1494583 x64_back_text /\ 2642696 + bias < WORD64_MOD ==>
     x64_back_at (elf_install_image f bias elf_checker_relocations value old) bias`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x64_back_at] THEN
  SUBGOAL_THEN `W64 (1498679 + bias) = W64 ((1494583 + 4096) + bias)` SUBST1_TAC THENL
   [AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC X64_ELF_EMBEDDED_EXEC_SLICE THEN
    ASM_REWRITE_TAC[X64_LEN_BACK_TEXT] THEN CONV_TAC NUM_REDUCE_CONV]);;

let X64_BACK_SLICES = prove
 (`!m bias.
     x64_back_at m bias ==>
     x64_bytes_at m (W64 (1498679 + bias)) x64_double_count /\
     x64_bytes_at m (W64 (1498683 + bias)) x64_cmp_cap /\
     x64_bytes_at m (W64 (1498686 + bias)) x64_to_read /\
     x64_bytes_at m (W64 (1498688 + bias)) x64_to_realloc`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_back_at; x64_back_text] THEN DISCH_TAC THEN
  let sl th =
    MP_TAC (MATCH_MP (fst (EQ_IMP_RULE (SPEC_ALL X64_BYTES_AT_APPEND))) th) THEN
    REWRITE_TAC[x64_double_count; x64_cmp_cap; x64_to_read; x64_to_realloc;
                LENGTH_APPEND; LENGTH_MAP; LENGTH; X64_W64_SITE_OFFSET] THEN
    CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) in
  POP_ASSUM sl THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC sl) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC sl) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_TO_READ_TARGET = prove
 (`!p tail. x64_numeric_target p (APPEND x64_to_read tail) = w64_add (w64_offset p 2) (W64 (WORD64_MOD - 96))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_target; x64_to_read; MAP; APPEND] THEN
  step_eval_rd [x64_displacement_target; x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rd) THEN step_eval_rd []);;

let X64_DECODE_TO_READ = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_to_read tail) = SOME (XJumpIf CNE [], 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_to_read; MAP; APPEND] THEN
  step_eval_rd [x64_decode_at] THEN
  step_eval_rd [x64_relative_cond; x64_decode_cond; x64_relative] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv_rd) THEN REWRITE_TAC[] THEN
  step_eval_rd [x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rd) THEN step_eval_rd [] THEN
  SUBGOAL_THEN `x64_numeric_target p (CONS (B8 117) (CONS (B8 160) tail)) = w64_add (w64_offset p 2) (W64 (WORD64_MOD - 96))` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_to_read; MAP; APPEND] (SPECL [`p:word64`; `tail:byte8 list`] X64_TO_READ_TARGET));
    REWRITE_TAC[WORD64_MOD] THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN REWRITE_TAC[]]);;

let X64_TO_REALLOC_TARGET = prove
 (`!p tail. x64_numeric_target p (APPEND x64_to_realloc tail) = w64_add (w64_offset p 2) (W64 (WORD64_MOD - 55))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_target; x64_to_realloc; MAP; APPEND] THEN
  step_eval_rd [x64_displacement_target; x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rd) THEN step_eval_rd []);;

let X64_DECODE_TO_REALLOC = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_to_realloc tail) = SOME (XJump [], 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_to_realloc; MAP; APPEND] THEN
  step_eval_rd [x64_decode_at] THEN
  step_eval_rd [x64_relative] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv_rd) THEN REWRITE_TAC[] THEN
  step_eval_rd [x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rd) THEN step_eval_rd [] THEN
  SUBGOAL_THEN `x64_numeric_target p (CONS (B8 235) (CONS (B8 201) tail)) = w64_add (w64_offset p 2) (W64 (WORD64_MOD - 55))` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_to_realloc; MAP; APPEND] (SPECL [`p:word64`; `tail:byte8 list`] X64_TO_REALLOC_TARGET));
    REWRITE_TAC[WORD64_MOD] THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN REWRITE_TAC[]]);;

let x64_read_checked = new_definition
 `x64_read_checked (d:x64_data) : x64_data = x64_read_compare_cap (x64_read_doubled d)`;;

let X64_MAIN_READ_BACK_RUN = prove
 (`!bias d.
     x64_back_at (x64_dmem d) bias ==>
     (~(x64_regs d R14 = x64_regs d R13) ==>
        x64_terminates x64_read_step (\u. u = MK_x64_state (x64_read_checked d) (W64 (1498592 + bias)))
          (MK_x64_state d (W64 (1498679 + bias)))) /\
     (x64_regs d R14 = x64_regs d R13 ==>
        x64_terminates x64_read_step (\u. u = MK_x64_state (x64_read_checked d) (W64 (1498635 + bias)))
          (MK_x64_state d (W64 (1498679 + bias))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC (MATCH_MP X64_BACK_SLICES (ASSUME `x64_back_at (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
    `x64_terminates x64_output_step
       (\u. u = MK_x64_state (x64_read_checked d)
                  (W64 ((if ~(x64_regs d R14 = x64_regs d R13) then 1498592 else 1498688) + bias)))
       (MK_x64_state d (W64 (1498679 + bias)))` ASSUME_TAC THENL
   [(* Step 1: lea r12, [r14+r14] *)
    MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
    MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
    SUBGOAL_THEN `?r1. x64_current_bytes (x64_dmem d) (W64 (1498679 + bias)) 15 = APPEND x64_double_count r1`
      (X_CHOOSE_THEN `r1:byte8 list` ASSUME_TAC) THENL
     [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[x64_double_count; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    ASM_REWRITE_TAC[X64_DECODE_DOUBLE_COUNT; x64_interp_all; x64_eval_addr; x64_scale_val;
                    U64_W64; WORD64_MOD; MULT_CLAUSES; ADD_CLAUSES; X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
    REWRITE_TAC[ADD_CLAUSES; GSYM w64_add; GSYM x64_read_doubled] THEN
    ABBREV_TAC `d1 = x64_read_doubled d` THEN
    (* Step 2: cmp r14, r13 *)
    MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
    MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
    SUBGOAL_THEN `?r2. x64_current_bytes (x64_dmem d1) (W64 (1498683 + bias)) 15 = APPEND x64_cmp_cap r2`
      (X_CHOOSE_THEN `r2:byte8 list` ASSUME_TAC) THENL
     [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
       [EXPAND_TAC "d1" THEN REWRITE_TAC[x64_read_doubled; X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[x64_cmp_cap; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    ASM_REWRITE_TAC[X64_DECODE_CMP_CAP; x64_interp_all; x64_read_op_all; x64_read_rm_all;
                    X64_READ_REG64; X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
    REWRITE_TAC[GSYM x64_read_compare_cap] THEN
    SUBGOAL_THEN `x64_read_compare_cap d1 = x64_read_checked d` SUBST1_TAC THENL
     [EXPAND_TAC "d1" THEN REWRITE_TAC[x64_read_checked]; ALL_TAC] THEN
    (* Step 3: jne -96 -> 1498592 + bias / 1498688 + bias *)
    MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
    MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
    SUBGOAL_THEN `?r3. x64_current_bytes (x64_dmem (x64_read_checked d)) (W64 (1498686 + bias)) 15 = APPEND x64_to_read r3`
      (X_CHOOSE_THEN `r3:byte8 list` ASSUME_TAC) THENL
     [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
       [REWRITE_TAC[x64_read_checked; x64_read_compare_cap; x64_read_doubled; X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN
        FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[x64_to_read; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    ASM_REWRITE_TAC[X64_DECODE_TO_READ; X64_TO_READ_TARGET; x64_interp_all;
                    X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
    SUBGOAL_THEN `w64_add (W64 (1498688 + bias)) (W64 (WORD64_MOD - 96)) = W64 (1498592 + bias)` SUBST1_TAC THENL
     [SUBGOAL_THEN `1498688 = 1498592 + 96` SUBST1_TAC THENL
       [CONV_TAC NUM_REDUCE_CONV;
        SUBGOAL_THEN `(1498592 + 96) + bias = (1498592 + bias) + 96` SUBST1_TAC THENL
         [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
          REWRITE_TAC[W64_ADD_W64; GSYM ADD_ASSOC] THEN
          SUBGOAL_THEN `96 + (WORD64_MOD - 96) = WORD64_MOD` SUBST1_TAC THENL
           [REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
            REWRITE_TAC[W64_EQ_IFF; U64_W64; ADD_ASSOC] THEN GEN_REWRITE_TAC LAND_CONV [GSYM MOD_ADD_MOD] THEN
            REWRITE_TAC[MOD_REFL; ADD_CLAUSES; MOD_MOD_REFL]]]];
      ALL_TAC] THEN
    SUBGOAL_THEN `x64_test_cond CNE (x64_stat (x64_read_checked d)) <=> ~(x64_regs d R14 = x64_regs d R13)` SUBST1_TAC THENL
     [REWRITE_TAC[x64_read_checked; x64_read_compare_cap; x64_read_doubled; X64_STAT_SET_FLAGS;
                  X64_REGS_SET_REG; distinctness "reg16"; x64_test_cond;
                  GSYM (REWRITE_RULE[x64_test_cond] X64_CMP_EQUAL_W64)];
      ALL_TAC] THEN
    COND_CASES_TAC THEN MATCH_MP_TAC X64_TERMINATES_BASE THEN BETA_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [(* Not full -> 1498592 *)
    MATCH_MP_TAC X64_READ_TERMINATES_LIFT_OUTPUT THEN
    MATCH_MP_TAC X64_TERMINATES_WEAKEN THEN
    EXISTS_TAC `\u. u = MK_x64_state (x64_read_checked d) (W64 ((if ~(x64_regs d R14 = x64_regs d R13) then 1498592 else 1498688) + bias))` THEN
    CONJ_TAC THENL [X_GEN_TAC `u:x64_state` THEN BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]; FIRST_ASSUM ACCEPT_TAC];
    (* Full -> 1498688 -> jmp -55 -> 1498635 *)
    MATCH_MP_TAC X64_READ_TERMINATES_LIFT_OUTPUT THEN
    MATCH_MP_TAC X64_TERMINATES_BIND THEN
    EXISTS_TAC `\u. u = MK_x64_state (x64_read_checked d) (W64 (1498688 + bias))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC X64_TERMINATES_WEAKEN THEN
      EXISTS_TAC `\u. u = MK_x64_state (x64_read_checked d) (W64 ((if ~(x64_regs d R14 = x64_regs d R13) then 1498592 else 1498688) + bias))` THEN
      CONJ_TAC THENL [X_GEN_TAC `u:x64_state` THEN BETA_TAC THEN ASM_REWRITE_TAC[]; FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    X_GEN_TAC `u:x64_state` THEN BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
    MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
    SUBGOAL_THEN `?r4. x64_current_bytes (x64_dmem (x64_read_checked d)) (W64 (1498688 + bias)) 15 = APPEND x64_to_realloc r4`
      (X_CHOOSE_THEN `r4:byte8 list` ASSUME_TAC) THENL
     [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
       [REWRITE_TAC[x64_read_checked; x64_read_compare_cap; x64_read_doubled; X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN
        FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[x64_to_realloc; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    ASM_REWRITE_TAC[X64_DECODE_TO_REALLOC; X64_TO_REALLOC_TARGET; x64_interp_all;
                    X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
    SUBGOAL_THEN `w64_add (W64 (1498690 + bias)) (W64 (WORD64_MOD - 55)) = W64 (1498635 + bias)` SUBST1_TAC THENL
     [SUBGOAL_THEN `1498690 = 1498635 + 55` SUBST1_TAC THENL
       [CONV_TAC NUM_REDUCE_CONV;
        SUBGOAL_THEN `(1498635 + 55) + bias = (1498635 + bias) + 55` SUBST1_TAC THENL
         [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
          REWRITE_TAC[W64_ADD_W64; GSYM ADD_ASSOC] THEN
          SUBGOAL_THEN `55 + (WORD64_MOD - 55) = WORD64_MOD` SUBST1_TAC THENL
           [REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
            REWRITE_TAC[W64_EQ_IFF; U64_W64; ADD_ASSOC] THEN GEN_REWRITE_TAC LAND_CONV [GSYM MOD_ADD_MOD] THEN
            REWRITE_TAC[MOD_REFL; ADD_CLAUSES; MOD_MOD_REFL]]]];
      MATCH_MP_TAC X64_TERMINATES_BASE THEN BETA_TAC THEN REFL_TAC]]);;

(* `X64MainReadStep.v`: `copied`, `next_request`, `exactly_full`, `end_request` *)
let x64_loop_loaded = new_definition
 `x64_loop_loaded (m:word64->byte8 option) (bias:num) <=>
    x64_end_at m bias /\ x64_back_at m bias /\ x64_read_at m bias`;;

let x64_copied = new_definition
 `x64_copied (bias:num) (sp:num) (ptr:word64) (xs:byte8 list) (ys:byte8 list)
             (sent:x64_data) (stop:x64_data) (p:word64) <=>
    x64_read_frame bias sp sent stop p /\
    x64_regs stop RAX = x64_used ys /\
    x64_prefix_frame ptr xs (x64_dmem sent) (x64_dmem stop) /\
    x64_bytes_at (x64_dmem stop) (x64_regs sent RSI) ys`;;

let X64_MAIN_READ_ADVANCE = prove
 (`!bias sp jobs desc cap ptr xs sent ys stop p.
     2642696 + bias <= sp /\
     sp + 48 < WORD64_MOD /\
     x64_end_at (x64_dmem sent) bias /\
     x64_prefix_read bias sp jobs desc cap ptr xs sent /\
     x64_copied bias sp ptr xs ys sent stop p /\
     0 < LENGTH ys /\
     LENGTH ys < WORD64_HALF ==>
     x64_terminates x64_read_step
       (\u. x64_pc u = W64 (1498679 + bias) /\
            x64_input_ready sp jobs (x64_used (APPEND xs ys)) ptr (x64_machine u) /\
            x64_regs (x64_machine u) R13 = cap /\
            x64_regs (x64_machine u) RBP = desc /\
            x64_dmem (x64_machine u) = x64_dmem stop /\
            x64_bytes_at (x64_dmem (x64_machine u)) ptr (APPEND xs ys))
       (MK_x64_state stop p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_copied] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)
      (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))))) THEN
  MP_TAC (MATCH_MP X64_AT_REPLY
    (CONJ (ASSUME `x64_prefix_read bias sp jobs desc cap ptr xs sent`)
      (CONJ (ASSUME `x64_prefix_frame ptr xs (x64_dmem sent) (x64_dmem stop)`)
        (ASSUME `x64_bytes_at (x64_dmem stop) (x64_regs sent RSI) ys`)))) THEN
  DISCH_TAC THEN
  MP_TAC (MATCH_MP X64_POSITIVE_COUNT
    (CONJ (ASSUME `0 < LENGTH (ys:byte8 list)`) (ASSUME `LENGTH (ys:byte8 list) < WORD64_HALF`))) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC (MATCH_MP X64_MAIN_READ_RETURN
    (CONJ (ASSUME `2642696 + bias <= sp`)
      (CONJ (ASSUME `sp + 48 < WORD64_MOD`)
        (CONJ (ASSUME `x64_end_at (x64_dmem sent) bias`)
          (CONJ (CONJUNCT1 (REWRITE_RULE[x64_prefix_read] (ASSUME `x64_prefix_read bias sp jobs desc cap ptr xs sent`)))
            (CONJ (ASSUME `x64_read_frame bias sp sent stop p`)
              (REWRITE_RULE[GSYM (ASSUME `x64_regs stop RAX = x64_used ys`)] (ASSUME `~w64_msb (x64_used ys)`)))))))) THEN
  DISCH_THEN (MP_TAC o CONJUNCT2) THEN
  DISCH_THEN (fun h -> MP_TAC (MATCH_MP h
    (REWRITE_RULE[GSYM (ASSUME `x64_regs stop RAX = x64_used ys`)] (ASSUME `~(x64_used ys = W64 0)`)))) THEN
  DISCH_TAC THEN
  MATCH_MP_TAC X64_TERMINATES_WEAKEN THEN
  EXISTS_TAC `\u. x64_pc u = W64 (1498679 + bias) /\
                  x64_input_ready sp jobs (w64_add (x64_regs stop RAX) (x64_used xs)) ptr (x64_machine u) /\
                  x64_regs (x64_machine u) R13 = cap /\
                  x64_regs (x64_machine u) RBP = desc /\
                  x64_dmem (x64_machine u) = x64_dmem stop` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `u:x64_state` THEN BETA_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
     [ACCEPT_TAC (REWRITE_RULE[ASSUME `x64_regs stop RAX = x64_used ys`; X64_USED_ADD]
        (ASSUME `x64_input_ready sp jobs (w64_add (x64_regs stop RAX) (x64_used xs)) ptr (x64_machine u)`));
      ASM_REWRITE_TAC[]];
    FIRST_ASSUM ACCEPT_TAC]);;

let X64_MAIN_READ_SHORT = prove
 (`!bias sp jobs desc cap ptr xs sent ys stop p.
     2642696 + bias <= sp /\
     sp + 48 < WORD64_MOD /\
     x64_loop_loaded (x64_dmem sent) bias /\
     x64_below sp ptr cap /\
     LENGTH ys < WORD64_HALF /\
     x64_prefix_read bias sp jobs desc cap ptr xs sent /\
     x64_copied bias sp ptr xs ys sent stop p /\
     0 < LENGTH ys /\
     LENGTH (APPEND xs ys) < U64 cap ==>
     x64_terminates x64_read_step
       (\u. x64_pc u = W64 (2633392 + bias) /\
            x64_prefix_read bias sp jobs desc cap ptr (APPEND xs ys) (x64_machine u) /\
            x64_regs (x64_machine u) RSI = w64_offset ptr (LENGTH (APPEND xs ys)) /\
            U64 (x64_regs (x64_machine u) RDX) = U64 cap - LENGTH (APPEND xs ys) /\
            x64_dmem (x64_machine u) = x64_store 8 (x64_dmem stop) (W64 sp) (U64 (W64 (1498609 + bias))) /\
            (!base_va zs. x64_bytes_at (x64_dmem stop) (W64 (base_va + bias)) zs /\ base_va + LENGTH zs <= 2642696 ==>
              x64_bytes_at (x64_dmem (x64_machine u)) (W64 (base_va + bias)) zs))
       (MK_x64_state stop p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_loop_loaded] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))))))) THEN
  SUBGOAL_THEN `x64_ret_frame bias sent stop p` ASSUME_TAC THENL
   [MP_TAC (REWRITE_RULE[x64_copied; x64_read_frame; x64_close_frame] (ASSUME `x64_copied bias sp ptr xs ys sent stop p`)) THEN
    DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_back_at (x64_dmem stop) bias /\ x64_read_at (x64_dmem stop) bias`
    (CONJUNCTS_THEN ASSUME_TAC) THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[x64_back_at] THEN MATCH_MP_TAC X64_RET_FRAME_PRESERVES_BELOW THEN
      EXISTS_TAC `sent:x64_data` THEN EXISTS_TAC `p:word64` THEN
      ASM_REWRITE_TAC[GSYM x64_back_at; X64_LEN_BACK_TEXT] THEN CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[x64_read_at] THEN MATCH_MP_TAC X64_RET_FRAME_PRESERVES_BELOW THEN
      EXISTS_TAC `sent:x64_data` THEN EXISTS_TAC `p:word64` THEN
      ASM_REWRITE_TAC[GSYM x64_read_at; X64_LEN_READ_TEXT] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN `sp + 8 < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 48` THEN
    ASM_REWRITE_TAC[LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  (* Step 1: advance to 1498679 + bias *)
  MATCH_MP_TAC X64_TERMINATES_BIND THEN
  EXISTS_TAC `\u. x64_pc u = W64 (1498679 + bias) /\
                  x64_input_ready sp jobs (x64_used (APPEND xs ys)) ptr (x64_machine u) /\
                  x64_regs (x64_machine u) R13 = cap /\
                  x64_regs (x64_machine u) RBP = desc /\
                  x64_dmem (x64_machine u) = x64_dmem stop /\
                  x64_bytes_at (x64_dmem (x64_machine u)) ptr (APPEND xs ys)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_MAIN_READ_ADVANCE THEN EXISTS_TAC `sent:x64_data` THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `u1:x64_state` THEN BETA_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))) THEN
  SUBGOAL_THEN `u1 = MK_x64_state (x64_machine u1) (W64 (1498679 + bias))` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM (ASSUME `x64_pc u1 = W64 (1498679 + bias)`); X64_STATE_ETA]; ALL_TAC] THEN
  ABBREV_TAC `d = x64_machine u1` THEN
  SUBGOAL_THEN `~(x64_regs d R14 = x64_regs d R13)` ASSUME_TAC THENL
   [MP_TAC (REWRITE_RULE[x64_input_ready] (ASSUME `x64_input_ready sp jobs (x64_used (APPEND xs ys)) ptr d`)) THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `LENGTH (APPEND xs ys : byte8 list) < WORD64_MOD` ASSUME_TAC THENL
     [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `U64 cap` THEN ASM_REWRITE_TAC[U64_LT]; ALL_TAC] THEN
    MP_TAC (AP_TERM `U64` (ASSUME `x64_used (APPEND xs ys) = cap`)) THEN
    ASM_SIMP_TAC[X64_USED_EXACT] THEN DISCH_TAC THEN
    UNDISCH_TAC `LENGTH (APPEND xs ys : byte8 list) < U64 cap` THEN ASM_REWRITE_TAC[LT_REFL];
    ALL_TAC] THEN
  (* Step 2: back_run -> 1498592 + bias *)
  MATCH_MP_TAC X64_TERMINATES_BIND THEN
  EXISTS_TAC `\u. u = MK_x64_state (x64_read_checked d) (W64 (1498592 + bias))` THEN
  CONJ_TAC THENL
   [MP_TAC (MATCH_MP X64_MAIN_READ_BACK_RUN (REWRITE_RULE[GSYM (ASSUME `x64_dmem d = x64_dmem stop`)] (ASSUME `x64_back_at (x64_dmem stop) bias`))) THEN
    DISCH_THEN (fun h -> MATCH_MP_TAC (CONJUNCT1 h) THEN FIRST_ASSUM ACCEPT_TAC);
    ALL_TAC] THEN
  X_GEN_TAC `u2:x64_state` THEN BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN
  (* Step 3: read_request -> 2633392 + bias *)
  SUBGOAL_THEN `x64_dmem (x64_read_checked d) = x64_dmem stop` ASSUME_TAC THENL
   [REWRITE_TAC[x64_read_checked; x64_read_compare_cap; x64_read_doubled; X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC X64_TERMINATES_WEAKEN THEN
  EXISTS_TAC `\u. x64_pc u = W64 (2633392 + bias) /\
                  x64_machine u = x64_read_call_state bias (x64_read_checked d) /\
                  x64_read_request bias sp jobs desc cap (x64_used (APPEND xs ys)) ptr (x64_machine u) /\
                  x64_dmem (x64_machine u) = x64_store 8 (x64_dmem (x64_read_checked d)) (W64 sp) (U64 (W64 (1498609 + bias))) /\
                  (!base_va zs. x64_bytes_at (x64_dmem (x64_read_checked d)) (W64 (base_va + bias)) zs /\ base_va + LENGTH zs <= 2642696 ==>
                    x64_bytes_at (x64_dmem (x64_machine u)) (W64 (base_va + bias)) zs)` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `u:x64_state` THEN BETA_TAC THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
    SUBGOAL_THEN `x64_prefix_read bias sp jobs desc cap ptr (APPEND xs ys) (x64_machine u)` ASSUME_TAC THENL
     [REWRITE_TAC[x64_prefix_read] THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC X64_STORE_BYTES_BELOW_PREFIX THEN
        EXISTS_TAC `cap:word64` THEN REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
         [MATCH_MP_TAC LT_IMP_LE THEN FIRST_ASSUM ACCEPT_TAC;
          REWRITE_TAC[GSYM (ASSUME `x64_dmem d = x64_dmem stop`)] THEN FIRST_ASSUM ACCEPT_TAC]];
      ALL_TAC] THEN
    MP_TAC (MATCH_MP X64_READ_REQUEST_BOUNDS
      (CONJ (ASSUME `x64_prefix_read bias sp jobs desc cap ptr (APPEND xs ys) (x64_machine u)`)
        (ASSUME `LENGTH (APPEND xs ys : byte8 list) < U64 cap`))) THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
     [ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM (ASSUME `x64_dmem (x64_read_checked d) = x64_dmem stop`)] THEN FIRST_ASSUM ACCEPT_TAC];
    MATCH_MP_TAC X64_MAIN_READ_REQUEST THEN REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
     [ASM_REWRITE_TAC[];
      MP_TAC (REWRITE_RULE[x64_input_ready] (ASSUME `x64_input_ready sp jobs (x64_used (APPEND xs ys)) ptr d`)) THEN
      DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      REWRITE_TAC[x64_input_ready; x64_read_checked; x64_read_compare_cap; x64_read_doubled;
                  x64_call_sp; X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS; X64_REGS_SET_REG;
                  X64_REGS_SET_FLAGS; distinctness "reg16"] THEN
      REWRITE_TAC[GSYM x64_call_sp] THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[x64_read_checked; x64_read_compare_cap; x64_read_doubled;
                  X64_REGS_SET_REG; X64_REGS_SET_FLAGS; distinctness "reg16"] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_read_checked; x64_read_compare_cap; x64_read_doubled;
                  X64_REGS_SET_REG; X64_REGS_SET_FLAGS; distinctness "reg16"] THEN FIRST_ASSUM ACCEPT_TAC]]);;

let X64_MAIN_READ_EXACTLY_FULL = prove
 (`!bias sp jobs desc cap ptr xs sent ys stop p.
     2642696 + bias <= sp /\
     sp + 48 < WORD64_MOD /\
     x64_loop_loaded (x64_dmem sent) bias /\
     x64_prefix_read bias sp jobs desc cap ptr xs sent /\
     x64_copied bias sp ptr xs ys sent stop p /\
     0 < LENGTH ys /\
     LENGTH ys < WORD64_HALF /\
     LENGTH (APPEND xs ys) = U64 cap ==>
     x64_terminates x64_read_step
       (\u. x64_pc u = W64 (1498635 + bias) /\
            x64_regs (x64_machine u) R14 = cap /\
            x64_regs (x64_machine u) R12 = w64_add cap cap /\
            x64_input_ready sp jobs cap ptr (x64_machine u) /\
            x64_regs (x64_machine u) R13 = cap /\
            x64_regs (x64_machine u) RBP = desc /\
            x64_dmem (x64_machine u) = x64_dmem stop /\
            x64_bytes_at (x64_dmem (x64_machine u)) ptr (APPEND xs ys))
       (MK_x64_state stop p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_loop_loaded] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))))) THEN
  SUBGOAL_THEN `x64_ret_frame bias sent stop p` ASSUME_TAC THENL
   [MP_TAC (REWRITE_RULE[x64_copied; x64_read_frame; x64_close_frame] (ASSUME `x64_copied bias sp ptr xs ys sent stop p`)) THEN
    DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_back_at (x64_dmem stop) bias` ASSUME_TAC THENL
   [REWRITE_TAC[x64_back_at] THEN MATCH_MP_TAC X64_RET_FRAME_PRESERVES_BELOW THEN
    EXISTS_TAC `sent:x64_data` THEN EXISTS_TAC `p:word64` THEN
    ASM_REWRITE_TAC[GSYM x64_back_at; X64_LEN_BACK_TEXT] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_used (APPEND xs ys) = cap` ASSUME_TAC THENL
   [REWRITE_TAC[x64_used] THEN ASM_REWRITE_TAC[W64_U64]; ALL_TAC] THEN
  MATCH_MP_TAC X64_TERMINATES_BIND THEN
  EXISTS_TAC `\u. x64_pc u = W64 (1498679 + bias) /\
                  x64_input_ready sp jobs (x64_used (APPEND xs ys)) ptr (x64_machine u) /\
                  x64_regs (x64_machine u) R13 = cap /\
                  x64_regs (x64_machine u) RBP = desc /\
                  x64_dmem (x64_machine u) = x64_dmem stop /\
                  x64_bytes_at (x64_dmem (x64_machine u)) ptr (APPEND xs ys)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_MAIN_READ_ADVANCE THEN EXISTS_TAC `sent:x64_data` THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `u1:x64_state` THEN BETA_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))) THEN
  SUBGOAL_THEN `u1 = MK_x64_state (x64_machine u1) (W64 (1498679 + bias))` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM (ASSUME `x64_pc u1 = W64 (1498679 + bias)`); X64_STATE_ETA]; ALL_TAC] THEN
  ABBREV_TAC `d = x64_machine u1` THEN
  MP_TAC (REWRITE_RULE[x64_input_ready; ASSUME `x64_used (APPEND xs ys) = cap`]
    (ASSUME `x64_input_ready sp jobs (x64_used (APPEND xs ys)) ptr d`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC X64_TERMINATES_WEAKEN THEN
  EXISTS_TAC `\u. u = MK_x64_state (x64_read_checked d) (W64 (1498635 + bias))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `u:x64_state` THEN BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[x64_pc; x64_machine; x64_input_ready; x64_read_checked; x64_read_compare_cap;
                x64_read_doubled; x64_call_sp; X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS;
                X64_REGS_SET_REG; X64_REGS_SET_FLAGS; distinctness "reg16"] THEN
    REWRITE_TAC[GSYM x64_call_sp] THEN ASM_REWRITE_TAC[];
    MP_TAC (MATCH_MP X64_MAIN_READ_BACK_RUN (REWRITE_RULE[GSYM (ASSUME `x64_dmem d = x64_dmem stop`)] (ASSUME `x64_back_at (x64_dmem stop) bias`))) THEN
    DISCH_THEN (fun h -> MATCH_MP_TAC (CONJUNCT2 h) THEN ASM_REWRITE_TAC[])]);;

let X64_MAIN_READ_END_REQUEST = prove
 (`!bias sp jobs desc cap ptr xs sent stop p.
     2642696 + bias <= sp /\
     sp + 48 < WORD64_MOD /\
     x64_end_at (x64_dmem sent) bias /\
     x64_below sp ptr cap /\
     LENGTH xs < U64 cap /\
     x64_prefix_read bias sp jobs desc cap ptr xs sent /\
     x64_copied bias sp ptr xs [] sent stop p ==>
     x64_terminates x64_read_step
       (\u. x64_pc u = W64 (2633360 + bias) /\
            x64_close_at_call F bias sp jobs desc (x64_used xs) ptr (x64_machine u) /\
            x64_dmem (x64_machine u) = x64_store 8 (x64_dmem stop) (W64 sp) (U64 (W64 (1498697 + bias))) /\
            x64_bytes_at (x64_dmem (x64_machine u)) ptr xs /\
            (!base_va zs. x64_bytes_at (x64_dmem stop) (W64 (base_va + bias)) zs /\ base_va + LENGTH zs <= 2642696 ==>
              x64_bytes_at (x64_dmem (x64_machine u)) (W64 (base_va + bias)) zs))
       (MK_x64_state stop p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_prefix_read; x64_copied] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)
        (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))))))) THEN
  SUBGOAL_THEN `x64_regs stop RAX = W64 0` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[x64_used; LENGTH]; ALL_TAC] THEN
  SUBGOAL_THEN `~w64_msb (x64_regs stop RAX)` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `x64_regs stop RAX = W64 0`; w64_msb; NOT_LE; U64_W64; WORD64_HALF; WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `sp + 8 < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 48` THEN
    ASM_REWRITE_TAC[LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC (MATCH_MP X64_MAIN_READ_RETURN
    (CONJ (ASSUME `2642696 + bias <= sp`)
      (CONJ (ASSUME `sp + 48 < WORD64_MOD`)
        (CONJ (ASSUME `x64_end_at (x64_dmem sent) bias`)
          (CONJ (ASSUME `x64_read_request bias sp jobs desc cap (x64_used xs) ptr sent`)
            (CONJ (ASSUME `x64_read_frame bias sp sent stop p`)
              (ASSUME `~w64_msb (x64_regs stop RAX)`))))))) THEN
  DISCH_THEN (fun h -> MP_TAC (MATCH_MP (CONJUNCT1 h) (ASSUME `x64_regs stop RAX = W64 0`))) THEN
  DISCH_TAC THEN
  MATCH_MP_TAC X64_TERMINATES_WEAKEN THEN
  EXISTS_TAC `\u. x64_pc u = W64 (2633360 + bias) /\
                  x64_close_at_call F bias sp jobs desc (x64_used xs) ptr (x64_machine u) /\
                  x64_dmem (x64_machine u) = x64_store 8 (x64_dmem stop) (W64 sp) (U64 (W64 (1498697 + bias))) /\
                  (!base_va zs. x64_bytes_at (x64_dmem stop) (W64 (base_va + bias)) zs /\ base_va + LENGTH zs <= 2642696 ==>
                    x64_bytes_at (x64_dmem (x64_machine u)) (W64 (base_va + bias)) zs)` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `u:x64_state` THEN BETA_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC X64_STORE_BYTES_BELOW_PREFIX THEN
    EXISTS_TAC `cap:word64` THEN REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
     [MATCH_MP_TAC LT_IMP_LE THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC X64_PREFIX_FRAME_BYTES THEN EXISTS_TAC `x64_dmem sent` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Part 6: `X64MainGrowCode.v`, `X64MainGrowCall.v`, `X64MainGrowBranch.v`,  *)
(*         `X64MainGrowReturn.v`, `X64MainGrowNext.v`, `X64MainGrowLoop.v`,  *)
(*         & `X64MainReadComplete.v` — Exact-Fill `realloc` Doubling & Full  *)
(*         Concrete Buffered Fallback (`X64_MAIN_FALLBACK_TO_CLOSE`)         *)
(* ------------------------------------------------------------------------- *)
let x64_overflow_disp     = new_definition `x64_overflow_disp     : byte8 list = MAP B8 [244; 3; 0; 0]`;;
let x64_overflow_jump     = new_definition `x64_overflow_jump     : byte8 list = CONS (B8 15) (CONS (B8 136) x64_overflow_disp)`;;
let x64_pass_old          = new_definition `x64_pass_old          : byte8 list = MAP B8 [76; 137; 255]`;;
let x64_pass_double       = new_definition `x64_pass_double       : byte8 list = MAP B8 [76; 137; 230]`;;
let x64_realloc_disp      = new_definition `x64_realloc_disp      : byte8 list = MAP B8 [177; 80; 17; 0]`;;
let x64_realloc_call_code = new_definition `x64_realloc_call_code : byte8 list = CONS (B8 232) x64_realloc_disp`;;
let x64_replace_cap       = new_definition `x64_replace_cap       : byte8 list = MAP B8 [77; 137; 229]`;;
let x64_use_new           = new_definition `x64_use_new           : byte8 list = MAP B8 [117; 182]`;;
let x64_to_failure        = new_definition `x64_to_failure        : byte8 list = MAP B8 [233; 194; 3; 0; 0]`;;

let x64_grow_text = new_definition
 `x64_grow_text : byte8 list =
    APPEND x64_test_size (APPEND x64_overflow_jump (APPEND x64_pass_old (APPEND x64_pass_double
      (APPEND x64_realloc_call_code (APPEND x64_save_mapping (APPEND x64_replace_cap
        (APPEND x64_ptr_test (APPEND x64_use_new x64_to_failure))))))))`;;

let x64_grow_at = new_definition
 `x64_grow_at (m:word64->byte8 option) (bias:num) <=>
    x64_bytes_at m (W64 (1498635 + bias)) x64_grow_text`;;

let x64_grow_loaded = new_definition
 `x64_grow_loaded (m:word64->byte8 option) (bias:num) <=>
    x64_loop_loaded m bias /\ x64_grow_at m bias /\
    x64_bytes_at m (W64 (1499878 + bias)) x64_out_return_accept`;;

let x64_read_all_loaded = new_definition
 `x64_read_all_loaded (m:word64->byte8 option) (bias:num) <=>
    x64_fallback_at m bias /\ x64_size_at m bias /\ x64_start_at m bias /\
    x64_read_at m bias /\ x64_end_at m bias /\ x64_back_at m bias /\ x64_grow_at m bias /\
    x64_bytes_at m (W64 (1499878 + bias)) x64_out_return_accept`;;

let X64_LEN_GROW_TEXT = prove
 (`LENGTH x64_grow_text = 36`,
  REWRITE_TAC[x64_grow_text; x64_test_size; x64_overflow_jump; x64_overflow_disp; x64_pass_old;
              x64_pass_double; x64_realloc_call_code; x64_realloc_disp; x64_save_mapping;
              x64_replace_cap; x64_ptr_test; x64_use_new; x64_to_failure;
              LENGTH_APPEND; LENGTH_MAP; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X64_ELF_EMBEDDED_GROW_TEXT = prove
 (`!f bias value old.
     elf_file_at f 1494539 x64_grow_text /\ 2642696 + bias < WORD64_MOD ==>
     x64_grow_at (elf_install_image f bias elf_checker_relocations value old) bias`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x64_grow_at] THEN
  SUBGOAL_THEN `W64 (1498635 + bias) = W64 ((1494539 + 4096) + bias)` SUBST1_TAC THENL
   [AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC X64_ELF_EMBEDDED_EXEC_SLICE THEN
    ASM_REWRITE_TAC[X64_LEN_GROW_TEXT] THEN CONV_TAC NUM_REDUCE_CONV]);;

let X64_GROW_SLICES = prove
 (`!m bias.
     x64_grow_at m bias ==>
     x64_bytes_at m (W64 (1498635 + bias)) x64_test_size /\
     x64_bytes_at m (W64 (1498638 + bias)) x64_overflow_jump /\
     x64_bytes_at m (W64 (1498644 + bias)) x64_pass_old /\
     x64_bytes_at m (W64 (1498647 + bias)) x64_pass_double /\
     x64_bytes_at m (W64 (1498650 + bias)) x64_realloc_call_code /\
     x64_bytes_at m (W64 (1498655 + bias)) x64_save_mapping /\
     x64_bytes_at m (W64 (1498658 + bias)) x64_replace_cap /\
     x64_bytes_at m (W64 (1498661 + bias)) x64_ptr_test /\
     x64_bytes_at m (W64 (1498664 + bias)) x64_use_new /\
     x64_bytes_at m (W64 (1498666 + bias)) x64_to_failure`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_grow_at; x64_grow_text] THEN DISCH_TAC THEN
  let sl th =
    MP_TAC (MATCH_MP (fst (EQ_IMP_RULE (SPEC_ALL X64_BYTES_AT_APPEND))) th) THEN
    REWRITE_TAC[x64_test_size; x64_overflow_jump; x64_overflow_disp; x64_pass_old;
                x64_pass_double; x64_realloc_call_code; x64_realloc_disp; x64_save_mapping;
                x64_replace_cap; x64_ptr_test; x64_use_new; x64_to_failure;
                LENGTH_APPEND; LENGTH_MAP; LENGTH; X64_W64_SITE_OFFSET] THEN
    CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) in
  POP_ASSUM sl THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC sl) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC sl) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC sl) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC sl) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC sl) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC sl) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC sl) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC sl) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_OVERFLOW_JUMP_TARGET = prove
 (`!p tail. x64_numeric_target p (APPEND x64_overflow_jump tail) = w64_add (w64_offset p 6) (W64 1012)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_target; x64_overflow_jump; x64_overflow_disp; MAP; APPEND] THEN
  step_eval_rd [x64_displacement_target; x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rd) THEN step_eval_rd []);;

let X64_DECODE_OVERFLOW_JUMP = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_overflow_jump tail) = SOME (XJumpIf CS [], 6)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_overflow_jump; x64_overflow_disp; MAP; APPEND] THEN
  step_eval_rd [x64_decode_at] THEN
  step_eval_rd [x64_relative_cond; x64_decode_cond; x64_relative] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv_rd) THEN REWRITE_TAC[] THEN
  step_eval_rd [x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rd) THEN step_eval_rd [] THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 15) (CONS (B8 136) (CONS (B8 244) (CONS (B8 3) (CONS (B8 0) (CONS (B8 0) tail)))))) =
     w64_add (w64_offset p 6) (W64 1012)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_overflow_jump; x64_overflow_disp; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_OVERFLOW_JUMP_TARGET));
    REWRITE_TAC[]]);;

let X64_DECODE_PASS_OLD = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_pass_old tail) = SOME (XMov64 (XReg RDI) (XRM (XReg R15)), 3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_pass_old] THEN tail_decode_eval_rd);;

let X64_DECODE_PASS_DOUBLE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_pass_double tail) = SOME (XMov64 (XReg RSI) (XRM (XReg R12)), 3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_pass_double] THEN tail_decode_eval_rd);;

let X64_REALLOC_CALL_TARGET = prove
 (`!p tail. x64_numeric_target p (APPEND x64_realloc_call_code tail) = w64_add (w64_offset p 5) (W64 1134769)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_target; x64_realloc_call_code; x64_realloc_disp; MAP; APPEND] THEN
  step_eval_rd [x64_displacement_target; x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rd) THEN step_eval_rd []);;

let X64_DECODE_REALLOC_CALL = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_realloc_call_code tail) = SOME (XCall [], 5)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_realloc_call_code; x64_realloc_disp; MAP; APPEND] THEN
  step_eval_rd [x64_decode_at] THEN
  step_eval_rd [x64_relative] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv_rd) THEN REWRITE_TAC[] THEN
  step_eval_rd [x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rd) THEN step_eval_rd [] THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 232) (CONS (B8 177) (CONS (B8 80) (CONS (B8 17) (CONS (B8 0) tail))))) =
     w64_add (w64_offset p 5) (W64 1134769)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_realloc_call_code; x64_realloc_disp; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_REALLOC_CALL_TARGET));
    REWRITE_TAC[]]);;

let X64_DECODE_REPLACE_CAP = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_replace_cap tail) = SOME (XMov64 (XReg R13) (XRM (XReg R12)), 3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_replace_cap] THEN tail_decode_eval_rd);;

let X64_USE_NEW_TARGET = prove
 (`!p tail. x64_numeric_target p (APPEND x64_use_new tail) = w64_add (w64_offset p 2) (W64 (WORD64_MOD - 74))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_target; x64_use_new; MAP; APPEND] THEN
  step_eval_rd [x64_displacement_target; x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rd) THEN step_eval_rd []);;

let X64_DECODE_USE_NEW = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_use_new tail) = SOME (XJumpIf CNE [], 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_use_new; MAP; APPEND] THEN
  step_eval_rd [x64_decode_at] THEN
  step_eval_rd [x64_relative_cond; x64_decode_cond; x64_relative] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv_rd) THEN REWRITE_TAC[] THEN
  step_eval_rd [x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rd) THEN step_eval_rd [] THEN
  SUBGOAL_THEN `x64_numeric_target p (CONS (B8 117) (CONS (B8 182) tail)) = w64_add (w64_offset p 2) (W64 (WORD64_MOD - 74))` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_use_new; MAP; APPEND] (SPECL [`p:word64`; `tail:byte8 list`] X64_USE_NEW_TARGET));
    REWRITE_TAC[WORD64_MOD] THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN REWRITE_TAC[]]);;

let X64_TO_FAILURE_TARGET = prove
 (`!p tail. x64_numeric_target p (APPEND x64_to_failure tail) = w64_add (w64_offset p 5) (W64 962)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_target; x64_to_failure; MAP; APPEND] THEN
  step_eval_rd [x64_displacement_target; x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rd) THEN step_eval_rd []);;

let X64_DECODE_TO_FAILURE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_to_failure tail) = SOME (XJump [], 5)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_to_failure; MAP; APPEND] THEN
  step_eval_rd [x64_decode_at] THEN
  step_eval_rd [x64_relative] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv_rd) THEN REWRITE_TAC[] THEN
  step_eval_rd [x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rd) THEN step_eval_rd [] THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 233) (CONS (B8 194) (CONS (B8 3) (CONS (B8 0) (CONS (B8 0) tail))))) =
     w64_add (w64_offset p 5) (W64 962)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_to_failure; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_TO_FAILURE_TARGET));
    REWRITE_TAC[]]);;

let x64_grow_args = new_definition
 `x64_grow_args (d:x64_data) : x64_data =
    x64_set_reg (x64_set_reg d RDI (x64_regs d R15)) RSI (x64_regs d R12)`;;

let x64_grow_call_state = new_definition
 `x64_grow_call_state (bias:num) (d:x64_data) : x64_data =
    x64_call_state (x64_grow_args d) (W64 (1498655 + bias))`;;

let x64_grow_enlarged = new_definition
 `x64_grow_enlarged (d:x64_data) : x64_data =
    x64_set_reg (x64_set_reg d R15 (x64_regs d RAX)) R13 (x64_regs d R12)`;;

let X64_DOUBLED_EXACT = prove
 (`!cap. U64 cap < WORD64_HALF ==> U64 (w64_add cap cap) = U64 cap + U64 cap`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[w64_add; U64_W64] THEN
  MATCH_MP_TAC MOD_LT THEN
  MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `WORD64_HALF + WORD64_HALF` THEN CONJ_TAC THENL
   [MATCH_MP_TAC LT_ADD2 THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[WORD64_HALF; WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV]);;

let X64_MAIN_GROW_CHECK_RUN = prove
 (`!bias d Q.
     x64_grow_at (x64_dmem d) bias /\
     (!af. Q (MK_x64_state (x64_set_flags d (x64_flags_from_result (x64_regs d R14) F af F))
               (W64 ((if WORD64_HALF <= U64 (x64_regs d R14) then 1499656 else 1498644) + bias)))) ==>
     x64_terminates x64_read_step Q (MK_x64_state d (W64 (1498635 + bias)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC X64_READ_TERMINATES_LIFT_MAP THEN
  MP_TAC (MATCH_MP X64_GROW_SLICES (ASSUME `x64_grow_at (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* Step 1: test r14, r14 *)
  MATCH_MP_TAC X64_MAP_SCALAR_STEP THEN
  MAP_EVERY EXISTS_TAC [`1498638`; `x64_test_size`; `XScalarExtra (XTestSelf R14)`; `3`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[x64_test_size; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[X64_FRESH_TEST_SIZE];
    REWRITE_TAC[X64_DECODE_SCALAR_TEST_SIZE];
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[x64_run_scalar_all; x64_run_extra_all; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  X_GEN_TAC `af:bool` THEN
  ABBREV_TAC `dt = x64_set_flags d (x64_flags_from_result (x64_regs d R14) F af F)` THEN
  (* Step 2: js +1012 -> 1499656 + bias / 1498644 + bias *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_MAP_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_MAP_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r2. x64_current_bytes (x64_dmem dt) (W64 (1498638 + bias)) 15 = APPEND x64_overflow_jump r2`
    (X_CHOOSE_THEN `r2:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "dt" THEN REWRITE_TAC[X64_DMEM_SET_FLAGS] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_overflow_jump; x64_overflow_disp; LENGTH; LENGTH_MAP] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_OVERFLOW_JUMP; X64_OVERFLOW_JUMP_TARGET; x64_interp_all;
                  X64_W64_SITE_OFFSET; W64_ADD_W64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `W64 ((1498644 + bias) + 1012) = W64 (1499656 + bias)` SUBST1_TAC THENL
   [AP_TERM_TAC THEN SUBGOAL_THEN `(1498644 + bias) + 1012 = (1498644 + 1012) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_test_cond CS (x64_stat dt) <=> WORD64_HALF <= U64 (x64_regs d R14)` SUBST1_TAC THENL
   [EXPAND_TAC "dt" THEN REWRITE_TAC[x64_test_cond; X64_STAT_SET_FLAGS; x64_flags_from_result; fl_sf; w64_msb];
    ALL_TAC] THEN
  COND_CASES_TAC THEN MATCH_MP_TAC X64_TERMINATES_BASE THEN
  EXPAND_TAC "dt" THEN
  UNDISCH_TAC `!af. (Q:x64_state->bool) (MK_x64_state (x64_set_flags d (x64_flags_from_result (x64_regs d R14) F af F)) (W64 ((if WORD64_HALF <= U64 (x64_regs d R14) then 1499656 else 1498644) + bias)))` THEN
  DISCH_THEN (MP_TAC o SPEC `af:bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC);;

let X64_MAIN_GROW_SEND_RUN = prove
 (`!bias d Q.
     x64_grow_at (x64_dmem d) bias /\
     (?v. x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME v) /\
     Q (MK_x64_state (x64_grow_call_state bias d) (W64 (2633424 + bias))) ==>
     x64_terminates x64_read_step Q (MK_x64_state d (W64 (1498644 + bias)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (X_CHOOSE_THEN `old:num` ASSUME_TAC) ASSUME_TAC)) THEN
  MATCH_MP_TAC X64_READ_TERMINATES_LIFT_OUTPUT THEN
  MP_TAC (MATCH_MP X64_GROW_SLICES (ASSUME `x64_grow_at (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* Step 1: mov rdi, r15 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r1. x64_current_bytes (x64_dmem d) (W64 (1498644 + bias)) 15 = APPEND x64_pass_old r1`
    (X_CHOOSE_THEN `r1:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[x64_pass_old; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_PASS_OLD; x64_interp_all; x64_read_op_all; x64_read_rm_all;
                  X64_READ_REG64; X64_WRITE_REG64; X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  ABBREV_TAC `d1 = x64_set_reg d RDI (x64_regs d R15)` THEN
  (* Step 2: mov rsi, r12 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r2. x64_current_bytes (x64_dmem d1) (W64 (1498647 + bias)) 15 = APPEND x64_pass_double r2`
    (X_CHOOSE_THEN `r2:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "d1" THEN REWRITE_TAC[X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_pass_double; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_PASS_DOUBLE; x64_interp_all; x64_read_op_all; x64_read_rm_all;
                  X64_READ_REG64; X64_WRITE_REG64; X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `x64_set_reg d1 RSI (x64_regs d1 R12) = x64_grow_args d` SUBST1_TAC THENL
   [EXPAND_TAC "d1" THEN REWRITE_TAC[x64_grow_args; X64_REGS_SET_REG; distinctness "reg16"]; ALL_TAC] THEN
  (* Step 3: call realloc@PLT *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r3. x64_current_bytes (x64_dmem (x64_grow_args d)) (W64 (1498650 + bias)) 15 = APPEND x64_realloc_call_code r3`
    (X_CHOOSE_THEN `r3:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [REWRITE_TAC[x64_grow_args; X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_realloc_call_code; x64_realloc_disp; LENGTH; LENGTH_MAP] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_REALLOC_CALL; X64_REALLOC_CALL_TARGET; x64_interp_all;
                  x64_write_mem_all; x64_grow_args; X64_DMEM_SET_REG;
                  X64_REGS_SET_REG; distinctness "reg16"; X64_W64_SITE_OFFSET; W64_ADD_W64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  EXPAND_TAC "d1" THEN REWRITE_TAC[X64_DMEM_SET_REG; X64_REGS_SET_REG; distinctness "reg16"] THEN
  SUBGOAL_THEN `x64_load 8 (x64_dmem d) (w64_sub (x64_regs d RSP) (W64 8)) = SOME old` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[X64_W64_SUB_8] THEN ASM_REWRITE_TAC[GSYM x64_call_sp]; ALL_TAC] THEN
  REWRITE_TAC[] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  SUBGOAL_THEN `W64 ((1498655 + bias) + 1134769) = W64 (2633424 + bias)` SUBST1_TAC THENL
   [AP_TERM_TAC THEN SUBGOAL_THEN `(1498655 + bias) + 1134769 = (1498655 + 1134769) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  MATCH_MP_TAC X64_TERMINATES_BASE THEN
  SUBGOAL_THEN
    `x64_set_mem (x64_set_reg (x64_set_reg (x64_set_reg d RDI (x64_regs d R15)) RSI (x64_regs d R12))
       RSP (w64_sub (x64_regs d RSP) (W64 8)))
       (x64_store 8 (x64_dmem d) (w64_sub (x64_regs d RSP) (W64 8)) (U64 (W64 (1498655 + bias)))) =
     x64_grow_call_state bias d` SUBST1_TAC THENL
   [REWRITE_TAC[x64_grow_call_state; x64_call_state; x64_call_sp; x64_grow_args;
                X64_DMEM_SET_REG; X64_REGS_SET_REG; distinctness "reg16"];
    FIRST_ASSUM ACCEPT_TAC]);;

let x64_reallocation = new_definition
 `x64_reallocation (bias:num) (sp:num) (jobs:word64) (desc:word64) (cap:word64)
                   (ptr:word64) (xs:byte8 list) (req:x64_data) <=>
    x64_regs req RDI = ptr /\
    x64_regs req RSI = w64_add cap cap /\
    U64 (x64_regs req RSI) = U64 cap + U64 cap /\
    x64_regs req R14 = cap /\
    x64_regs req R12 = w64_add cap cap /\
    x64_regs req RBP = desc /\
    x64_regs req RSP = W64 sp /\
    x64_load 8 (x64_dmem req) (x64_regs req RSP) = SOME (U64 (W64 (1498655 + bias))) /\
    x64_load 8 (x64_dmem req) (W64 (sp + 40)) = SOME (U64 jobs) /\
    LENGTH xs = U64 cap /\
    x64_bytes_at (x64_dmem req) ptr xs`;;

let X64_MAIN_GROW_FULL_RETURN = prove
 (`!bias sp jobs desc cap ptr xs sent ys stop p.
     2642696 + bias <= sp /\
     sp + 48 < WORD64_MOD /\
     x64_grow_loaded (x64_dmem sent) bias /\
     x64_below sp ptr cap /\
     x64_prefix_read bias sp jobs desc cap ptr xs sent /\
     x64_copied bias sp ptr xs ys sent stop p /\
     0 < LENGTH ys /\
     LENGTH ys < WORD64_HALF /\
     LENGTH (APPEND xs ys) = U64 cap ==>
     (WORD64_HALF <= U64 cap ==>
        x64_terminates x64_read_step
          (\u. x64_pc u = W64 (1499656 + bias) /\
               x64_dmem (x64_machine u) = x64_dmem stop /\
               x64_bytes_at (x64_dmem (x64_machine u)) ptr (APPEND xs ys))
          (MK_x64_state stop p)) /\
     (U64 cap < WORD64_HALF ==>
        x64_terminates x64_read_step
          (\u. x64_pc u = W64 (2633424 + bias) /\
               x64_reallocation bias sp jobs desc cap ptr (APPEND xs ys) (x64_machine u) /\
               x64_dmem (x64_machine u) = x64_store 8 (x64_dmem stop) (W64 sp) (U64 (W64 (1498655 + bias))) /\
               (!base_va zs. x64_bytes_at (x64_dmem stop) (W64 (base_va + bias)) zs /\ base_va + LENGTH zs <= 2642696 ==>
                 x64_bytes_at (x64_dmem (x64_machine u)) (W64 (base_va + bias)) zs))
          (MK_x64_state stop p))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_grow_loaded] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))))))) THEN
  SUBGOAL_THEN `x64_ret_frame bias sent stop p` ASSUME_TAC THENL
   [MP_TAC (REWRITE_RULE[x64_copied; x64_read_frame; x64_close_frame] (ASSUME `x64_copied bias sp ptr xs ys sent stop p`)) THEN
    DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_grow_at (x64_dmem stop) bias` ASSUME_TAC THENL
   [REWRITE_TAC[x64_grow_at] THEN MATCH_MP_TAC X64_RET_FRAME_PRESERVES_BELOW THEN
    EXISTS_TAC `sent:x64_data` THEN EXISTS_TAC `p:word64` THEN
    ASM_REWRITE_TAC[GSYM x64_grow_at; X64_LEN_GROW_TEXT] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `sp + 8 < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 48` THEN
    ASM_REWRITE_TAC[LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC (MATCH_MP X64_MAIN_READ_EXACTLY_FULL
    (CONJ (ASSUME `2642696 + bias <= sp`)
      (CONJ (ASSUME `sp + 48 < WORD64_MOD`)
        (CONJ (ASSUME `x64_loop_loaded (x64_dmem sent) bias`)
          (CONJ (ASSUME `x64_prefix_read bias sp jobs desc cap ptr xs sent`)
            (CONJ (ASSUME `x64_copied bias sp ptr xs ys sent stop p`)
              (CONJ (ASSUME `0 < LENGTH (ys:byte8 list)`)
                (CONJ (ASSUME `LENGTH (ys:byte8 list) < WORD64_HALF`)
                  (ASSUME `LENGTH (APPEND xs ys : byte8 list) = U64 cap`))))))))) THEN
  DISCH_TAC THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [(* Overflow branch: WORD64_HALF <= U64 cap *)
    MATCH_MP_TAC X64_TERMINATES_BIND THEN
    EXISTS_TAC `\u. x64_pc u = W64 (1498635 + bias) /\
                    x64_regs (x64_machine u) R14 = cap /\
                    x64_regs (x64_machine u) R12 = w64_add cap cap /\
                    x64_input_ready sp jobs cap ptr (x64_machine u) /\
                    x64_regs (x64_machine u) R13 = cap /\
                    x64_regs (x64_machine u) RBP = desc /\
                    x64_dmem (x64_machine u) = x64_dmem stop /\
                    x64_bytes_at (x64_dmem (x64_machine u)) ptr (APPEND xs ys)` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `u1:x64_state` THEN BETA_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN `u1 = MK_x64_state (x64_machine u1) (W64 (1498635 + bias))` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM (ASSUME `x64_pc u1 = W64 (1498635 + bias)`); X64_STATE_ETA]; ALL_TAC] THEN
    MATCH_MP_TAC X64_MAIN_GROW_CHECK_RUN THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      X_GEN_TAC `af:bool` THEN BETA_TAC THEN REWRITE_TAC[x64_pc; x64_machine; X64_DMEM_SET_FLAGS] THEN
      ASM_REWRITE_TAC[]];
    (* Safe doubling branch: U64 cap < WORD64_HALF *)
    MATCH_MP_TAC X64_TERMINATES_BIND THEN
    EXISTS_TAC `\u. x64_pc u = W64 (1498635 + bias) /\
                    x64_regs (x64_machine u) R14 = cap /\
                    x64_regs (x64_machine u) R12 = w64_add cap cap /\
                    x64_input_ready sp jobs cap ptr (x64_machine u) /\
                    x64_regs (x64_machine u) R13 = cap /\
                    x64_regs (x64_machine u) RBP = desc /\
                    x64_dmem (x64_machine u) = x64_dmem stop /\
                    x64_bytes_at (x64_dmem (x64_machine u)) ptr (APPEND xs ys)` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `u1:x64_state` THEN BETA_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN `u1 = MK_x64_state (x64_machine u1) (W64 (1498635 + bias))` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM (ASSUME `x64_pc u1 = W64 (1498635 + bias)`); X64_STATE_ETA]; ALL_TAC] THEN
    ABBREV_TAC `d = x64_machine u1` THEN
    MP_TAC (REWRITE_RULE[x64_input_ready] (ASSUME `x64_input_ready sp jobs cap ptr d`)) THEN
    DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN `~(WORD64_HALF <= U64 cap)` ASSUME_TAC THENL
     [REWRITE_TAC[NOT_LE] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC X64_TERMINATES_BIND THEN
    EXISTS_TAC `\u. ?af. u = MK_x64_state (x64_set_flags d (x64_flags_from_result cap F af F)) (W64 (1498644 + bias))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC X64_MAIN_GROW_CHECK_RUN THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        X_GEN_TAC `af:bool` THEN BETA_TAC THEN EXISTS_TAC `af:bool` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    X_GEN_TAC `u2:x64_state` THEN BETA_TAC THEN DISCH_THEN (X_CHOOSE_THEN `af:bool` SUBST1_TAC) THEN
    ABBREV_TAC `a = x64_set_flags d (x64_flags_from_result cap F af F)` THEN
    SUBGOAL_THEN `x64_call_sp a = W64 sp` ASSUME_TAC THENL
     [EXPAND_TAC "a" THEN REWRITE_TAC[x64_call_sp; X64_REGS_SET_FLAGS] THEN
      ASM_REWRITE_TAC[X64_W64_ADD_SUB_8; X64_W64_SUB_8];
      ALL_TAC] THEN
    MATCH_MP_TAC X64_MAIN_GROW_SEND_RUN THEN REPEAT CONJ_TAC THENL
     [EXPAND_TAC "a" THEN ASM_REWRITE_TAC[X64_DMEM_SET_FLAGS];
      EXPAND_TAC "a" THEN REWRITE_TAC[X64_DMEM_SET_FLAGS; x64_call_sp; X64_REGS_SET_FLAGS] THEN
      REWRITE_TAC[GSYM x64_call_sp] THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    BETA_TAC THEN REWRITE_TAC[x64_pc; x64_machine] THEN
    SUBGOAL_THEN `x64_dmem (x64_grow_call_state bias a) = x64_store 8 (x64_dmem stop) (W64 sp) (U64 (W64 (1498655 + bias)))`
      ASSUME_TAC THENL
     [REWRITE_TAC[x64_grow_call_state; x64_call_state; x64_grow_args; x64_call_sp;
                  X64_DMEM_SET_MEM; X64_DMEM_SET_REG; X64_REGS_SET_REG; distinctness "reg16"] THEN
      REWRITE_TAC[GSYM x64_call_sp] THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "a" THEN ASM_REWRITE_TAC[X64_DMEM_SET_FLAGS];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[x64_reallocation] THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[x64_grow_call_state; x64_call_state; x64_grow_args; X64_REGS_SET_MEM; X64_REGS_SET_REG; distinctness "reg16"] THEN
        EXPAND_TAC "a" THEN ASM_REWRITE_TAC[X64_REGS_SET_FLAGS];
        REWRITE_TAC[x64_grow_call_state; x64_call_state; x64_grow_args; X64_REGS_SET_MEM; X64_REGS_SET_REG; distinctness "reg16"] THEN
        EXPAND_TAC "a" THEN ASM_REWRITE_TAC[X64_REGS_SET_FLAGS];
        REWRITE_TAC[x64_grow_call_state; x64_call_state; x64_grow_args; X64_REGS_SET_MEM; X64_REGS_SET_REG; distinctness "reg16"] THEN
        EXPAND_TAC "a" THEN ASM_REWRITE_TAC[X64_REGS_SET_FLAGS] THEN
        MATCH_MP_TAC X64_DOUBLED_EXACT THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[x64_grow_call_state; x64_call_state; x64_grow_args; X64_REGS_SET_MEM; X64_REGS_SET_REG; distinctness "reg16"] THEN
        EXPAND_TAC "a" THEN ASM_REWRITE_TAC[X64_REGS_SET_FLAGS];
        REWRITE_TAC[x64_grow_call_state; x64_call_state; x64_grow_args; X64_REGS_SET_MEM; X64_REGS_SET_REG; distinctness "reg16"] THEN
        EXPAND_TAC "a" THEN ASM_REWRITE_TAC[X64_REGS_SET_FLAGS];
        REWRITE_TAC[x64_grow_call_state; x64_call_state; x64_grow_args; X64_REGS_SET_MEM; X64_REGS_SET_REG; distinctness "reg16"] THEN
        EXPAND_TAC "a" THEN ASM_REWRITE_TAC[X64_REGS_SET_FLAGS];
        REWRITE_TAC[x64_grow_call_state; x64_call_state; x64_grow_args; x64_call_sp;
                    X64_REGS_SET_MEM; X64_REGS_SET_REG; distinctness "reg16"] THEN
        REWRITE_TAC[GSYM x64_call_sp] THEN FIRST_ASSUM ACCEPT_TAC;
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `x64_regs (x64_grow_call_state bias a) RSP = W64 sp` SUBST1_TAC THENL
         [REWRITE_TAC[x64_grow_call_state; x64_call_state; x64_grow_args; x64_call_sp;
                      X64_REGS_SET_MEM; X64_REGS_SET_REG; distinctness "reg16"] THEN
          REWRITE_TAC[GSYM x64_call_sp] THEN FIRST_ASSUM ACCEPT_TAC;
          REWRITE_TAC[X64_LOAD_STORE_WORD]];
        ASM_REWRITE_TAC[] THEN
        TRANS_TAC EQ_TRANS `x64_load 8 (x64_dmem stop) (W64 (sp + 40))` THEN CONJ_TAC THENL
         [MATCH_MP_TAC X64_STORE_PRESERVES_DISJOINT_WORD THEN
          MATCH_MP_TAC X64_APART_LOCALS THEN REPEAT CONJ_TAC THENL
           [FIRST_ASSUM ACCEPT_TAC;
            REWRITE_TAC[GSYM ADD_ASSOC] THEN MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 48` THEN
            ASM_REWRITE_TAC[LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
            DISJ1_TAC THEN REWRITE_TAC[LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV];
          SUBST1_TAC (SYM (ASSUME `x64_dmem d = x64_dmem stop`)) THEN ASM_REWRITE_TAC[]];
        FIRST_ASSUM ACCEPT_TAC;
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC X64_STORE_BYTES_BELOW_PREFIX THEN
        EXISTS_TAC `cap:word64` THEN REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
         [ASM_REWRITE_TAC[LE_REFL];
          REWRITE_TAC[GSYM (ASSUME `x64_dmem d = x64_dmem stop`)] THEN FIRST_ASSUM ACCEPT_TAC]];
      FIRST_ASSUM ACCEPT_TAC;
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC X64_STORE_DISJOINT_BYTES_BELOW THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

(* `X64MainGrowBranch.v` & `X64MainGrowReturn.v` *)
let X64_MAIN_GROW_RESULT_RUN = prove
 (`!bias d Q.
     x64_grow_at (x64_dmem d) bias /\
     (!af. Q (MK_x64_state (x64_set_flags (x64_grow_enlarged d)
                              (x64_flags_from_result (x64_regs d RAX) F af F))
               (W64 ((if x64_regs d RAX = W64 0 then 1499633 else 1498592) + bias)))) ==>
     x64_terminates x64_read_step Q (MK_x64_state d (W64 (1498655 + bias)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC X64_READ_TERMINATES_LIFT_OUTPUT THEN
  MP_TAC (MATCH_MP X64_GROW_SLICES (ASSUME `x64_grow_at (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* Step 1: mov r15, rax *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r1. x64_current_bytes (x64_dmem d) (W64 (1498655 + bias)) 15 = APPEND x64_save_mapping r1`
    (X_CHOOSE_THEN `r1:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[x64_save_mapping; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_SAVE_MAPPING; x64_interp_all; x64_read_op_all; x64_read_rm_all;
                  X64_READ_REG64; X64_WRITE_REG64; X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  ABBREV_TAC `d1 = x64_set_reg d R15 (x64_regs d RAX)` THEN
  (* Step 2: mov r13, r12 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r2. x64_current_bytes (x64_dmem d1) (W64 (1498658 + bias)) 15 = APPEND x64_replace_cap r2`
    (X_CHOOSE_THEN `r2:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "d1" THEN REWRITE_TAC[X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_replace_cap; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_REPLACE_CAP; x64_interp_all; x64_read_op_all; x64_read_rm_all;
                  X64_READ_REG64; X64_WRITE_REG64; X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `x64_set_reg d1 R13 (x64_regs d1 R12) = x64_grow_enlarged d` SUBST1_TAC THENL
   [EXPAND_TAC "d1" THEN REWRITE_TAC[x64_grow_enlarged; X64_REGS_SET_REG; distinctness "reg16"]; ALL_TAC] THEN
  (* Step 3: test rax, rax *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  SUBGOAL_THEN `?r3. x64_current_bytes (x64_dmem (x64_grow_enlarged d)) (W64 (1498661 + bias)) 15 = APPEND x64_ptr_test r3`
    (X_CHOOSE_THEN `r3:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [REWRITE_TAC[x64_grow_enlarged; X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_ptr_test; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_PTR_TEST_NONE; X64_DECODE_EXTRA_PTR_TEST;
                  x64_run_extra_all; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  X_GEN_TAC `af:bool` THEN
  SUBGOAL_THEN `x64_regs (x64_grow_enlarged d) RAX = x64_regs d RAX` SUBST1_TAC THENL
   [REWRITE_TAC[x64_grow_enlarged; X64_REGS_SET_REG; distinctness "reg16"]; ALL_TAC] THEN
  ABBREV_TAC `dt = x64_set_flags (x64_grow_enlarged d) (x64_flags_from_result (x64_regs d RAX) F af F)` THEN
  (* Step 4: jne -74 -> 1498592 + bias / 1498666 + bias *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r4. x64_current_bytes (x64_dmem dt) (W64 (1498664 + bias)) 15 = APPEND x64_use_new r4`
    (X_CHOOSE_THEN `r4:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "dt" THEN REWRITE_TAC[x64_grow_enlarged; X64_DMEM_SET_FLAGS; X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_use_new; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_USE_NEW; X64_USE_NEW_TARGET; x64_interp_all;
                  X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `w64_add (W64 (1498666 + bias)) (W64 (WORD64_MOD - 74)) = W64 (1498592 + bias)` SUBST1_TAC THENL
   [SUBGOAL_THEN `1498666 = 1498592 + 74` SUBST1_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV;
      SUBGOAL_THEN `(1498592 + 74) + bias = (1498592 + bias) + 74` SUBST1_TAC THENL
       [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
        REWRITE_TAC[W64_ADD_W64; GSYM ADD_ASSOC] THEN
        SUBGOAL_THEN `74 + (WORD64_MOD - 74) = WORD64_MOD` SUBST1_TAC THENL
         [REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
          REWRITE_TAC[W64_EQ_IFF; U64_W64; ADD_ASSOC] THEN GEN_REWRITE_TAC LAND_CONV [GSYM MOD_ADD_MOD] THEN
          REWRITE_TAC[MOD_REFL; ADD_CLAUSES; MOD_MOD_REFL]]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_test_cond CNE (x64_stat dt) <=> ~(x64_regs d RAX = W64 0)` SUBST1_TAC THENL
   [EXPAND_TAC "dt" THEN
    REWRITE_TAC[x64_test_cond; X64_STAT_SET_FLAGS; x64_flags_from_result; fl_zf; W64_EQ_IFF; U64_W64] THEN
    SUBGOAL_THEN `0 MOD WORD64_MOD = 0` SUBST1_TAC THENL
     [REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV; REFL_TAC];
    ALL_TAC] THEN
  DISJ_CASES_TAC (SPEC `x64_regs d RAX = W64 0` EXCLUDED_MIDDLE) THEN ASM_REWRITE_TAC[] THENL
   [(* NULL -> Step 5: jmp +962 -> 1499633 + bias *)
    MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
    MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
    SUBGOAL_THEN `?r5. x64_current_bytes (x64_dmem dt) (W64 (1498666 + bias)) 15 = APPEND x64_to_failure r5`
      (X_CHOOSE_THEN `r5:byte8 list` ASSUME_TAC) THENL
     [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
       [EXPAND_TAC "dt" THEN REWRITE_TAC[x64_grow_enlarged; X64_DMEM_SET_FLAGS; X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[x64_to_failure; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    ASM_REWRITE_TAC[X64_DECODE_TO_FAILURE; X64_TO_FAILURE_TARGET; x64_interp_all;
                    X64_W64_SITE_OFFSET; W64_ADD_W64; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
    SUBGOAL_THEN `W64 ((1498671 + bias) + 962) = W64 (1499633 + bias)` SUBST1_TAC THENL
     [AP_TERM_TAC THEN SUBGOAL_THEN `(1498671 + bias) + 962 = (1498671 + 962) + bias` SUBST1_TAC THENL
       [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
        AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    MATCH_MP_TAC X64_TERMINATES_BASE THEN EXPAND_TAC "dt" THEN
    UNDISCH_TAC `!af. Q (MK_x64_state (x64_set_flags (x64_grow_enlarged d) (x64_flags_from_result (x64_regs d RAX) F af F)) (W64 ((if x64_regs d RAX = W64 0 then 1499633 else 1498592) + bias)))` THEN
    DISCH_THEN (MP_TAC o SPEC `af:bool`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC;
    (* Non-NULL -> already at 1498592 + bias *)
    MATCH_MP_TAC X64_TERMINATES_BASE THEN EXPAND_TAC "dt" THEN
    UNDISCH_TAC `!af. Q (MK_x64_state (x64_set_flags (x64_grow_enlarged d) (x64_flags_from_result (x64_regs d RAX) F af F)) (W64 ((if x64_regs d RAX = W64 0 then 1499633 else 1498592) + bias)))` THEN
    DISCH_THEN (MP_TAC o SPEC `af:bool`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC]);;

let x64_grow_frame = new_definition
 `x64_grow_frame (bias:num) (sp:num) (req:x64_data) (stop:x64_data) (p:word64) <=>
    x64_ret_frame bias req stop p /\
    x64_regs stop R14 = x64_regs req R14 /\
    x64_regs stop R12 = x64_regs req R12 /\
    x64_regs stop RBP = x64_regs req RBP /\
    x64_load 8 (x64_dmem stop) (W64 (sp + 40)) = x64_load 8 (x64_dmem req) (W64 (sp + 40))`;;

let x64_moved = new_definition
 `x64_moved (cap:word64) (req:x64_data) (stop:x64_data) <=>
    !i. i < U64 cap ==>
        x64_dmem stop (w64_offset (x64_regs stop RAX) i) =
        x64_dmem req (w64_offset (x64_regs req RDI) i)`;;

let x64_grow_success = new_definition
 `x64_grow_success (sp:num) (cap:word64) (req:x64_data) (stop:x64_data) <=>
    ~(x64_regs stop RAX = W64 0) /\
    x64_below sp (x64_regs stop RAX) (w64_add cap cap) /\
    x64_moved cap req stop`;;

let X64_MOVED_BYTES = prove
 (`!bias sp jobs desc cap ptr xs req stop.
     x64_reallocation bias sp jobs desc cap ptr xs req /\
     x64_moved cap req stop ==>
     x64_bytes_at (x64_dmem stop) (x64_regs stop RAX) xs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_reallocation; x64_moved; X64_BYTES_AT_INDEX] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) ASSUME_TAC) THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `i < U64 cap` ASSUME_TAC THENL
   [SUBST1_TAC (SYM (ASSUME `LENGTH (xs:byte8 list) = U64 cap`)) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

let X64_MAIN_REALLOC_RETURN = prove
 (`!bias sp jobs desc cap ptr xs req stop p.
     2642696 + bias <= sp /\
     sp + 48 < WORD64_MOD /\
     x64_grow_at (x64_dmem req) bias /\
     x64_read_at (x64_dmem req) bias /\
     x64_reallocation bias sp jobs desc cap ptr xs req /\
     x64_grow_frame bias sp req stop p ==>
     (x64_regs stop RAX = W64 0 ==>
        x64_terminates x64_read_step
          (\u. x64_pc u = W64 (1499633 + bias) /\
               x64_regs (x64_machine u) R15 = W64 0 /\
               x64_dmem (x64_machine u) = x64_dmem stop /\
               (x64_prefix_frame ptr xs (x64_dmem req) (x64_dmem stop) ==>
                  x64_bytes_at (x64_dmem (x64_machine u)) ptr xs))
          (MK_x64_state stop p)) /\
     (x64_grow_success sp cap req stop /\ 0 < U64 cap ==>
        x64_terminates x64_read_step
          (\u. x64_pc u = W64 (2633392 + bias) /\
               x64_prefix_read bias sp jobs desc (w64_add cap cap) (x64_regs stop RAX) xs (x64_machine u) /\
               x64_regs (x64_machine u) RSI = w64_offset (x64_regs stop RAX) (LENGTH xs) /\
               U64 (x64_regs (x64_machine u) RDX) = U64 cap /\
               x64_dmem (x64_machine u) = x64_store 8 (x64_dmem stop) (W64 sp) (U64 (W64 (1498609 + bias))) /\
               (!base_va zs. x64_bytes_at (x64_dmem stop) (W64 (base_va + bias)) zs /\ base_va + LENGTH zs <= 2642696 ==>
                 x64_bytes_at (x64_dmem (x64_machine u)) (W64 (base_va + bias)) zs))
          (MK_x64_state stop p))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))) THEN
  MP_TAC (REWRITE_RULE[x64_reallocation] (ASSUME `x64_reallocation bias sp jobs desc cap ptr xs req`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (REWRITE_RULE[x64_grow_frame] (ASSUME `x64_grow_frame bias sp req stop p`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `x64_grow_at (x64_dmem stop) bias /\ x64_read_at (x64_dmem stop) bias`
    (CONJUNCTS_THEN ASSUME_TAC) THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[x64_grow_at] THEN MATCH_MP_TAC X64_RET_FRAME_PRESERVES_BELOW THEN
      EXISTS_TAC `req:x64_data` THEN EXISTS_TAC `p:word64` THEN
      ASM_REWRITE_TAC[GSYM x64_grow_at; X64_LEN_GROW_TEXT] THEN CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[x64_read_at] THEN MATCH_MP_TAC X64_RET_FRAME_PRESERVES_BELOW THEN
      EXISTS_TAC `req:x64_data` THEN EXISTS_TAC `p:word64` THEN
      ASM_REWRITE_TAC[GSYM x64_read_at; X64_LEN_READ_TEXT] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_regs (x64_ret_data stop) RSP = W64 (sp + 8)` ASSUME_TAC THENL
   [REWRITE_TAC[x64_ret_data; X64_REGS_SET_REG] THEN
    MP_TAC (REWRITE_RULE[x64_ret_frame] (ASSUME `x64_ret_frame bias req stop p`)) THEN
    DISCH_THEN (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
    ASM_REWRITE_TAC[W64_ADD_W64];
    ALL_TAC] THEN
  SUBGOAL_THEN `sp + 8 < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 48` THEN
    ASM_REWRITE_TAC[LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [(* NULL branch *)
    DISCH_TAC THEN MATCH_MP_TAC X64_TERMINATES_BIND THEN
    EXISTS_TAC `\u. u = MK_x64_state (x64_ret_data stop) (W64 (1498655 + bias))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC X64_READ_TERMINATES_LIFT_TEST THEN MATCH_MP_TAC X64_POPPED_RET THEN
      EXISTS_TAC `bias:num` THEN EXISTS_TAC `req:x64_data` THEN EXISTS_TAC `W64 (1498655 + bias)` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `u1:x64_state` THEN BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC X64_MAIN_GROW_RESULT_RUN THEN CONJ_TAC THENL
       [REWRITE_TAC[x64_ret_data; X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `af:bool` THEN BETA_TAC THEN
        REWRITE_TAC[x64_pc; x64_machine; x64_grow_enlarged; x64_ret_data;
                    X64_DMEM_SET_FLAGS; X64_DMEM_SET_REG; X64_REGS_SET_FLAGS; X64_REGS_SET_REG;
                    distinctness "reg16"] THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        MATCH_MP_TAC X64_PREFIX_FRAME_BYTES THEN EXISTS_TAC `x64_dmem req` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
    (* Success branch *)
    REWRITE_TAC[x64_grow_success] THEN
    DISCH_THEN (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) ASSUME_TAC) THEN
    MP_TAC (MATCH_MP X64_MOVED_BYTES
      (CONJ (ASSUME `x64_reallocation bias sp jobs desc cap ptr xs req`) (ASSUME `x64_moved cap req stop`))) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `U64 (w64_add cap cap) = U64 cap + U64 cap` ASSUME_TAC THENL
     [SUBST1_TAC (SYM (ASSUME `x64_regs req RSI = w64_add cap cap`)) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `LENGTH (xs:byte8 list) < U64 (w64_add cap cap)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM ADD_0] THEN REWRITE_TAC[LT_ADD_LCANCEL] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `cap = x64_used xs` ASSUME_TAC THENL
     [REWRITE_TAC[x64_used] THEN ASM_REWRITE_TAC[W64_U64]; ALL_TAC] THEN
    MATCH_MP_TAC X64_TERMINATES_BIND THEN
    EXISTS_TAC `\u. u = MK_x64_state (x64_ret_data stop) (W64 (1498655 + bias)) /\
                    x64_call_sp (x64_ret_data stop) = W64 sp /\
                    x64_load 8 (x64_dmem stop) (W64 sp) = SOME (U64 (W64 (1498655 + bias)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC X64_READ_TERMINATES_LIFT_TEST THEN MATCH_MP_TAC X64_POPPED_RET THEN
      EXISTS_TAC `bias:num` THEN EXISTS_TAC `req:x64_data` THEN EXISTS_TAC `W64 (1498655 + bias)` THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `u1:x64_state` THEN BETA_TAC THEN
    DISCH_THEN (CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    MATCH_MP_TAC X64_TERMINATES_BIND THEN
    EXISTS_TAC `\u. ?af. u = MK_x64_state (x64_set_flags (x64_grow_enlarged (x64_ret_data stop))
                                (x64_flags_from_result (x64_regs stop RAX) F af F)) (W64 (1498592 + bias))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC X64_MAIN_GROW_RESULT_RUN THEN CONJ_TAC THENL
       [REWRITE_TAC[x64_ret_data; X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `af:bool` THEN BETA_TAC THEN EXISTS_TAC `af:bool` THEN
        REWRITE_TAC[x64_ret_data; X64_REGS_SET_REG; distinctness "reg16"] THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    X_GEN_TAC `u2:x64_state` THEN BETA_TAC THEN DISCH_THEN (X_CHOOSE_THEN `af:bool` SUBST1_TAC) THEN
    ABBREV_TAC `a = x64_set_flags (x64_grow_enlarged (x64_ret_data stop)) (x64_flags_from_result (x64_regs stop RAX) F af F)` THEN
    SUBGOAL_THEN
      `x64_dmem a = x64_dmem stop /\
       x64_regs a R14 = x64_used xs /\
       x64_regs a R15 = x64_regs stop RAX /\
       x64_regs a RSP = W64 (sp + 8) /\
       x64_regs a RBP = desc /\
       x64_regs a R13 = w64_add cap cap`
      (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
     [EXPAND_TAC "a" THEN
      REWRITE_TAC[x64_grow_enlarged; x64_ret_data; X64_DMEM_SET_FLAGS; X64_DMEM_SET_REG;
                  X64_REGS_SET_FLAGS; X64_REGS_SET_REG; distinctness "reg16"] THEN
      REWRITE_TAC[REWRITE_RULE[x64_ret_data; X64_REGS_SET_REG] (ASSUME `x64_regs (x64_ret_data stop) RSP = W64 (sp + 8)`)] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC X64_TERMINATES_WEAKEN THEN
    EXISTS_TAC `\u. x64_pc u = W64 (2633392 + bias) /\
                    x64_machine u = x64_read_call_state bias a /\
                    x64_read_request bias sp jobs desc (w64_add cap cap) (x64_used xs) (x64_regs stop RAX) (x64_machine u) /\
                    x64_dmem (x64_machine u) = x64_store 8 (x64_dmem a) (W64 sp) (U64 (W64 (1498609 + bias))) /\
                    (!base_va zs. x64_bytes_at (x64_dmem a) (W64 (base_va + bias)) zs /\ base_va + LENGTH zs <= 2642696 ==>
                      x64_bytes_at (x64_dmem (x64_machine u)) (W64 (base_va + bias)) zs)` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `u:x64_state` THEN BETA_TAC THEN
      DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
      SUBGOAL_THEN `x64_prefix_read bias sp jobs desc (w64_add cap cap) (x64_regs stop RAX) xs (x64_machine u)` ASSUME_TAC THENL
       [REWRITE_TAC[x64_prefix_read] THEN CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          ASM_REWRITE_TAC[] THEN MATCH_MP_TAC X64_STORE_BYTES_BELOW_PREFIX THEN
          EXISTS_TAC `w64_add cap cap` THEN REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
          MATCH_MP_TAC LT_IMP_LE THEN FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      MP_TAC (MATCH_MP X64_READ_REQUEST_BOUNDS
        (CONJ (ASSUME `x64_prefix_read bias sp jobs desc (w64_add cap cap) (x64_regs stop RAX) xs (x64_machine u)`)
          (ASSUME `LENGTH (xs:byte8 list) < U64 (w64_add cap cap)`))) THEN
      DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
      REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
       [ASM_REWRITE_TAC[ADD_SUB];
        ASM_REWRITE_TAC[];
        REWRITE_TAC[GSYM (ASSUME `x64_dmem a = x64_dmem stop`)] THEN FIRST_ASSUM ACCEPT_TAC];
      MATCH_MP_TAC X64_MAIN_READ_REQUEST THEN REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
       [ASM_REWRITE_TAC[];
        REWRITE_TAC[x64_input_ready] THEN REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
         [ASM_REWRITE_TAC[];
          EXISTS_TAC `U64 (W64 (1498655 + bias))` THEN
          ASM_REWRITE_TAC[x64_call_sp; X64_W64_ADD_SUB_8; X64_W64_SUB_8]]]]]);;

(* `X64MainGrowNext.v`, `X64MainGrowLoop.v`, & `X64MainReadComplete.v` *)
let x64_read_cursor = new_definition
 `x64_read_cursor (bias:num) (sp:num) (jobs:word64) (desc:word64) (cap:word64)
                  (ptr:word64) (xs:byte8 list) (sent:x64_data) <=>
    x64_prefix_read bias sp jobs desc cap ptr xs sent /\
    x64_grow_loaded (x64_dmem sent) bias /\
    2642696 + bias <= U64 ptr /\
    x64_below sp ptr cap /\
    LENGTH xs < U64 cap`;;

let x64_located = new_definition
 `x64_located (bias:num) (sp:num) (ptr:word64) (input:byte8 list) <=>
    2642696 + bias <= U64 ptr /\ U64 ptr + LENGTH input < sp`;;

let x64_delivered = new_definition
 `x64_delivered (act:num->byte8 list->x64_state->x64_state->bool) (bias:num) (sp:num)
                (ptr:word64) (xs:byte8 list) (ys:byte8 list) (sent:x64_data) (stop:x64_data) (p:word64) <=>
    act (LENGTH xs) ys (MK_x64_state sent (W64 (2633392 + bias))) (MK_x64_state stop p) /\
    x64_copied bias sp ptr xs ys sent stop p`;;

let x64_grows = new_definition
 `x64_grows (grow:x64_state->x64_state->bool) (bias:num) (sp:num) (jobs:word64) (desc:word64) (input:byte8 list) <=>
    !xs suffix cap ptr req.
      input = APPEND xs suffix /\
      2642696 + bias <= U64 ptr /\
      x64_below sp ptr cap /\
      x64_grow_loaded (x64_dmem req) bias /\
      x64_reallocation bias sp jobs desc cap ptr xs req /\
      0 < U64 cap /\ U64 cap < WORD64_HALF ==>
      ?stop p. grow (MK_x64_state req (W64 (2633424 + bias))) (MK_x64_state stop p) /\
               x64_grow_frame bias sp req stop p /\
               x64_grow_success sp cap req stop /\
               2642696 + bias <= U64 (x64_regs stop RAX)`;;

let x64_feeds = new_definition
 `x64_feeds (act:num->byte8 list->x64_state->x64_state->bool) (bias:num) (sp:num) (jobs:word64) (desc:word64) (input:byte8 list) <=>
    !cap ptr xs pending sent.
      input = APPEND xs pending /\ ~(pending = []) /\
      x64_read_cursor bias sp jobs desc cap ptr xs sent /\
      x64_regs sent RSI = w64_offset ptr (LENGTH xs) /\
      U64 (x64_regs sent RDX) = U64 cap - LENGTH xs ==>
      ?ys tail stop p.
        pending = APPEND ys tail /\ 0 < LENGTH ys /\
        LENGTH ys <= U64 (x64_regs sent RDX) /\
        x64_delivered act bias sp ptr xs ys sent stop p`;;

let x64_eof = new_definition
 `x64_eof (act:num->byte8 list->x64_state->x64_state->bool) (bias:num) (sp:num) (jobs:word64) (desc:word64) (input:byte8 list) <=>
    !cap ptr sent.
      x64_read_cursor bias sp jobs desc cap ptr input sent /\
      x64_regs sent RSI = w64_offset ptr (LENGTH input) /\
      U64 (x64_regs sent RDX) = U64 cap - LENGTH input ==>
      ?stop p. x64_delivered act bias sp ptr input [] sent stop p`;;

let x64_stream_base = new_definition
 `x64_stream_base act bias sp jobs desc input cap ptr xs sent P <=>
    xs = input /\
    x64_read_cursor bias sp jobs desc cap ptr input sent /\
    (?stop p.
       x64_delivered act bias sp ptr input [] sent stop p /\
       x64_terminates x64_read_step
         (\u. x64_pc u = W64 (2633360 + bias) /\
              x64_close_at_call F bias sp jobs desc (x64_used input) ptr (x64_machine u) /\
              x64_dmem (x64_machine u) = x64_store 8 (x64_dmem stop) (W64 sp) (U64 (W64 (1498697 + bias))) /\
              x64_bytes_at (x64_dmem (x64_machine u)) ptr input /\
              x64_located bias sp ptr input /\
              P ptr (x64_machine u))
         (MK_x64_state stop p))`;;

let x64_stream_run_raw = new_recursive_definition num_RECURSION
 `(!act grow bias sp jobs desc input cap ptr xs sent P.
     x64_stream_run 0 act grow bias sp jobs desc input cap ptr xs sent P <=>
       x64_stream_base act bias sp jobs desc input cap ptr xs sent P) /\
  (!k act grow bias sp jobs desc input cap ptr xs sent P.
     x64_stream_run (SUC k) act grow bias sp jobs desc input cap ptr xs sent P <=>
       x64_stream_base act bias sp jobs desc input cap ptr xs sent P \/
       (x64_read_cursor bias sp jobs desc cap ptr xs sent /\
        (?ys stop p.
           0 < LENGTH ys /\
           LENGTH ys <= U64 (x64_regs sent RDX) /\
           x64_delivered act bias sp ptr xs ys sent stop p /\
           ((LENGTH (APPEND xs ys) < U64 cap /\
             x64_terminates x64_read_step
               (\u. x64_pc u = W64 (2633392 + bias) /\
                    x64_dmem (x64_machine u) = x64_store 8 (x64_dmem stop) (W64 sp) (U64 (W64 (1498609 + bias))) /\
                    x64_stream_run k act grow bias sp jobs desc input cap ptr (APPEND xs ys) (x64_machine u) P)
               (MK_x64_state stop p)) \/
            (LENGTH (APPEND xs ys) = U64 cap /\
             x64_terminates x64_read_step
               (\u. x64_pc u = W64 (2633424 + bias) /\
                    x64_reallocation bias sp jobs desc cap ptr (APPEND xs ys) (x64_machine u) /\
                    x64_dmem (x64_machine u) = x64_store 8 (x64_dmem stop) (W64 sp) (U64 (W64 (1498655 + bias))) /\
                    (?reply q.
                       grow (MK_x64_state (x64_machine u) (W64 (2633424 + bias))) (MK_x64_state reply q) /\
                       x64_grow_frame bias sp (x64_machine u) reply q /\
                       x64_grow_success sp cap (x64_machine u) reply /\
                       x64_terminates x64_read_step
                         (\v. x64_pc v = W64 (2633392 + bias) /\
                              x64_dmem (x64_machine v) = x64_store 8 (x64_dmem reply) (W64 sp) (U64 (W64 (1498609 + bias))) /\
                              x64_stream_run k act grow bias sp jobs desc input
                                (w64_add cap cap) (x64_regs reply RAX) (APPEND xs ys) (x64_machine v) P)
                         (MK_x64_state reply q)))
               (MK_x64_state stop p))))))`;;

let x64_stream_run = prove
 (`(!act grow bias sp jobs desc input cap ptr xs sent P.
     x64_stream_run 0 act grow bias sp jobs desc input cap ptr xs sent P <=>
       xs = input /\
       x64_read_cursor bias sp jobs desc cap ptr input sent /\
       (?stop p.
          x64_delivered act bias sp ptr input [] sent stop p /\
          x64_terminates x64_read_step
            (\u. x64_pc u = W64 (2633360 + bias) /\
                 x64_close_at_call F bias sp jobs desc (x64_used input) ptr (x64_machine u) /\
                 x64_dmem (x64_machine u) = x64_store 8 (x64_dmem stop) (W64 sp) (U64 (W64 (1498697 + bias))) /\
                 x64_bytes_at (x64_dmem (x64_machine u)) ptr input /\
                 x64_located bias sp ptr input /\
                 P ptr (x64_machine u))
            (MK_x64_state stop p))) /\
   (!k act grow bias sp jobs desc input cap ptr xs sent P.
     x64_stream_run (SUC k) act grow bias sp jobs desc input cap ptr xs sent P <=>
       x64_stream_run 0 act grow bias sp jobs desc input cap ptr xs sent P \/
       (x64_read_cursor bias sp jobs desc cap ptr xs sent /\
        (?ys stop p.
           0 < LENGTH ys /\
           LENGTH ys <= U64 (x64_regs sent RDX) /\
           x64_delivered act bias sp ptr xs ys sent stop p /\
           ((LENGTH (APPEND xs ys) < U64 cap /\
             x64_terminates x64_read_step
               (\u. x64_pc u = W64 (2633392 + bias) /\
                    x64_dmem (x64_machine u) = x64_store 8 (x64_dmem stop) (W64 sp) (U64 (W64 (1498609 + bias))) /\
                    x64_stream_run k act grow bias sp jobs desc input cap ptr (APPEND xs ys) (x64_machine u) P)
               (MK_x64_state stop p)) \/
            (LENGTH (APPEND xs ys) = U64 cap /\
             x64_terminates x64_read_step
               (\u. x64_pc u = W64 (2633424 + bias) /\
                    x64_reallocation bias sp jobs desc cap ptr (APPEND xs ys) (x64_machine u) /\
                    x64_dmem (x64_machine u) = x64_store 8 (x64_dmem stop) (W64 sp) (U64 (W64 (1498655 + bias))) /\
                    (?reply q.
                       grow (MK_x64_state (x64_machine u) (W64 (2633424 + bias))) (MK_x64_state reply q) /\
                       x64_grow_frame bias sp (x64_machine u) reply q /\
                       x64_grow_success sp cap (x64_machine u) reply /\
                       x64_terminates x64_read_step
                         (\v. x64_pc v = W64 (2633392 + bias) /\
                              x64_dmem (x64_machine v) = x64_store 8 (x64_dmem reply) (W64 sp) (U64 (W64 (1498609 + bias))) /\
                              x64_stream_run k act grow bias sp jobs desc input
                                (w64_add cap cap) (x64_regs reply RAX) (APPEND xs ys) (x64_machine v) P)
                         (MK_x64_state reply q)))
               (MK_x64_state stop p))))))`,
  CONJ_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[x64_stream_run_raw; x64_stream_base];
    ONCE_REWRITE_TAC[x64_stream_run_raw] THEN REWRITE_TAC[]]);;

let X64_GROW_LOADED_FRAME = prove
 (`!bias m1 m2.
     x64_grow_loaded m1 bias /\
     (!base_va zs. x64_bytes_at m1 (W64 (base_va + bias)) zs /\ base_va + LENGTH zs <= 2642696 ==>
       x64_bytes_at m2 (W64 (base_va + bias)) zs) ==>
     x64_grow_loaded m2 bias`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_grow_loaded; x64_loop_loaded; x64_end_at; x64_back_at; x64_read_at; x64_grow_at] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) ASSUME_TAC) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[X64_LEN_END_TEXTS; X64_LEN_BACK_TEXT; X64_LEN_READ_TEXT; X64_LEN_GROW_TEXT;
                  x64_out_return_accept; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X64_GROW_LOADED_RET_FRAME = prove
 (`!bias sent stop p.
     x64_grow_loaded (x64_dmem sent) bias /\ x64_ret_frame bias sent stop p ==>
     x64_grow_loaded (x64_dmem stop) bias`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_grow_loaded; x64_loop_loaded; x64_end_at; x64_back_at; x64_read_at; x64_grow_at] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) ASSUME_TAC) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC X64_RET_FRAME_PRESERVES_BELOW THEN
  EXISTS_TAC `sent:x64_data` THEN EXISTS_TAC `p:word64` THEN
  ASM_REWRITE_TAC[X64_LEN_END_TEXTS; X64_LEN_BACK_TEXT; X64_LEN_READ_TEXT; X64_LEN_GROW_TEXT;
                  x64_out_return_accept; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X64_READ_ALL_LOADED_FRAME = prove
 (`!bias m1 m2.
     x64_read_all_loaded m1 bias /\
     (!base_va zs. x64_bytes_at m1 (W64 (base_va + bias)) zs /\ base_va + LENGTH zs <= 2642696 ==>
       x64_bytes_at m2 (W64 (base_va + bias)) zs) ==>
     x64_read_all_loaded m2 bias`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_read_all_loaded; x64_fallback_at; x64_size_at; x64_start_at;
              x64_read_at; x64_end_at; x64_back_at; x64_grow_at] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) ASSUME_TAC) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[X64_LEN_FALLBACK_TEXT; X64_LEN_SIZE_TEXT; X64_LEN_START_TEXT;
                  X64_LEN_READ_TEXT; X64_LEN_END_TEXTS; X64_LEN_BACK_TEXT; X64_LEN_GROW_TEXT;
                  x64_out_return_accept; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X64_READ_ALL_LOADED_RET_FRAME = prove
 (`!bias sent stop p.
     x64_read_all_loaded (x64_dmem sent) bias /\ x64_ret_frame bias sent stop p ==>
     x64_read_all_loaded (x64_dmem stop) bias`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_read_all_loaded; x64_fallback_at; x64_size_at; x64_start_at;
              x64_read_at; x64_end_at; x64_back_at; x64_grow_at] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) ASSUME_TAC) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC X64_RET_FRAME_PRESERVES_BELOW THEN
  EXISTS_TAC `sent:x64_data` THEN EXISTS_TAC `p:word64` THEN
  ASM_REWRITE_TAC[X64_LEN_FALLBACK_TEXT; X64_LEN_SIZE_TEXT; X64_LEN_START_TEXT;
                  X64_LEN_READ_TEXT; X64_LEN_END_TEXTS; X64_LEN_BACK_TEXT; X64_LEN_GROW_TEXT;
                  x64_out_return_accept; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X64_MAIN_CONSUME_ALL = prove
 (`!act grow bias sp jobs desc input P.
     2642696 + bias <= sp /\
     sp + 48 < WORD64_MOD /\
     x64_grows grow bias sp jobs desc input /\
     x64_feeds act bias sp jobs desc input /\
     x64_eof act bias sp jobs desc input /\
     LENGTH input < WORD64_HALF /\
     (!result out. x64_located bias sp result input /\
                   x64_close_at_call F bias sp jobs desc (x64_used input) result out /\
                   x64_bytes_at (x64_dmem out) result input /\
                   x64_bytes_at (x64_dmem out) (W64 (1499878 + bias)) x64_out_return_accept ==> P result out) ==>
     !n cap ptr xs pending sent.
       LENGTH pending < n /\
       input = APPEND xs pending /\
       x64_read_cursor bias sp jobs desc cap ptr xs sent ==>
       x64_stream_run n act grow bias sp jobs desc input cap ptr xs sent P`,
  REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))))) THEN
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[LT]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MP_TAC (REWRITE_RULE[x64_read_cursor] (ASSUME `x64_read_cursor bias sp jobs desc cap ptr xs sent`)) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
  MP_TAC (MATCH_MP X64_READ_REQUEST_BOUNDS
    (CONJ (ASSUME `x64_prefix_read bias sp jobs desc cap ptr xs sent`) (ASSUME `LENGTH (xs:byte8 list) < U64 cap`))) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `hd:byte8` (X_CHOOSE_THEN `tl:byte8 list` SUBST_ALL_TAC))
    (ISPEC `pending:byte8 list` list_CASES) THENL
   [(* Base case: pending = [] -> EOF *)
    SUBGOAL_THEN `xs:byte8 list = input` SUBST_ALL_TAC THENL
     [ASM_REWRITE_TAC[APPEND_NIL]; ALL_TAC] THEN
    ONCE_REWRITE_TAC[x64_stream_run] THEN DISJ1_TAC THEN REWRITE_TAC[x64_stream_run] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC (REWRITE_RULE[x64_eof] (ASSUME `x64_eof act bias sp jobs desc input`)) THEN
    DISCH_THEN (fun he -> MP_TAC (SPECL [`cap:word64`; `ptr:word64`; `sent:x64_data`] he)) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN (X_CHOOSE_THEN `stop:x64_data` (X_CHOOSE_THEN `p:word64` ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`stop:x64_data`; `p:word64`] THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `x64_located bias sp ptr input` ASSUME_TAC THENL
     [REWRITE_TAC[x64_located] THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MP_TAC (REWRITE_RULE[x64_below] (ASSUME `x64_below sp ptr cap`)) THEN DISCH_TAC THEN
        MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `U64 ptr + U64 cap` THEN
        ASM_REWRITE_TAC[LT_ADD_LCANCEL]];
      ALL_TAC] THEN
    MATCH_MP_TAC X64_TERMINATES_WEAKEN THEN
    EXISTS_TAC `\u. x64_pc u = W64 (2633360 + bias) /\
                    x64_close_at_call F bias sp jobs desc (x64_used input) ptr (x64_machine u) /\
                    x64_dmem (x64_machine u) = x64_store 8 (x64_dmem stop) (W64 sp) (U64 (W64 (1498697 + bias))) /\
                    x64_bytes_at (x64_dmem (x64_machine u)) ptr input /\
                    (!base_va zs. x64_bytes_at (x64_dmem stop) (W64 (base_va + bias)) zs /\ base_va + LENGTH zs <= 2642696 ==>
                      x64_bytes_at (x64_dmem (x64_machine u)) (W64 (base_va + bias)) zs)` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `u:x64_state` THEN BETA_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
      FIRST_ASSUM MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
      FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC X64_RET_FRAME_PRESERVES_BELOW THEN EXISTS_TAC `sent:x64_data` THEN EXISTS_TAC `p:word64` THEN
        CONJ_TAC THENL
         [MP_TAC (REWRITE_RULE[x64_delivered; x64_copied; x64_read_frame; x64_close_frame]
            (ASSUME `x64_delivered act bias sp ptr input [] sent stop p`)) THEN
          DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          CONJ_TAC THENL
           [MP_TAC (REWRITE_RULE[x64_grow_loaded] (ASSUME `x64_grow_loaded (x64_dmem sent) bias`)) THEN
            DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
            REWRITE_TAC[x64_out_return_accept; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV]];
        REWRITE_TAC[x64_out_return_accept; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
      MATCH_MP_TAC X64_MAIN_READ_END_REQUEST THEN EXISTS_TAC `cap:word64` THEN EXISTS_TAC `sent:x64_data` THEN
      REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
       [MP_TAC (REWRITE_RULE[x64_grow_loaded; x64_loop_loaded] (ASSUME `x64_grow_loaded (x64_dmem sent) bias`)) THEN
        DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        MP_TAC (REWRITE_RULE[x64_delivered] (ASSUME `x64_delivered act bias sp ptr input [] sent stop p`)) THEN
        DISCH_THEN (ACCEPT_TAC o CONJUNCT2)]];
    (* Step case: pending = CONS hd tl -> feed ys *)
    MP_TAC (REWRITE_RULE[x64_feeds] (ASSUME `x64_feeds act bias sp jobs desc input`)) THEN
    DISCH_THEN (fun hf -> MP_TAC (SPECL [`cap:word64`; `ptr:word64`; `xs:byte8 list`; `CONS (hd:byte8) tl`; `sent:x64_data`] hf)) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN REWRITE_TAC[NOT_CONS_NIL]; ALL_TAC] THEN
    DISCH_THEN (X_CHOOSE_THEN `ys:byte8 list` (X_CHOOSE_THEN `suffix:byte8 list`
      (X_CHOOSE_THEN `stop:x64_data` (X_CHOOSE_THEN `p:word64`
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))))) THEN
    SUBGOAL_THEN `input = APPEND (APPEND (xs:byte8 list) ys) suffix` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[APPEND_ASSOC]; ALL_TAC] THEN
    SUBGOAL_THEN `LENGTH (suffix:byte8 list) < n` ASSUME_TAC THENL
     [UNDISCH_TAC `LENGTH (CONS (hd:byte8) tl) < SUC n` THEN
      ASM_REWRITE_TAC[LENGTH_APPEND; LT_SUC_LE] THEN DISCH_TAC THEN
      MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `LENGTH (ys:byte8 list) + LENGTH (suffix:byte8 list)` THEN
      CONJ_TAC THENL
       [GEN_REWRITE_TAC LAND_CONV [GSYM ADD_0] THEN GEN_REWRITE_TAC LAND_CONV [ADD_SYM] THEN
        REWRITE_TAC[LT_ADD_RCANCEL] THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `LENGTH (APPEND (xs:byte8 list) ys) < WORD64_HALF` ASSUME_TAC THENL
     [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `LENGTH (input:byte8 list)` THEN
      ASM_REWRITE_TAC[LENGTH_APPEND; ADD_ASSOC; LE_ADD];
      ALL_TAC] THEN
    SUBGOAL_THEN `LENGTH (ys:byte8 list) < WORD64_HALF` ASSUME_TAC THENL
     [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `LENGTH (APPEND (xs:byte8 list) ys)` THEN
      ASM_REWRITE_TAC[LENGTH_APPEND; LE_ADDR];
      ALL_TAC] THEN
    SUBGOAL_THEN `LENGTH (APPEND (xs:byte8 list) ys) <= U64 cap` ASSUME_TAC THENL
     [REWRITE_TAC[LENGTH_APPEND] THEN
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `LENGTH (xs:byte8 list) + (U64 cap - LENGTH (xs:byte8 list))` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[LE_ADD_LCANCEL] THEN
        REWRITE_TAC[GSYM (ASSUME `U64 (x64_regs sent RDX) = U64 cap - LENGTH (xs:byte8 list)`)] THEN
        FIRST_ASSUM ACCEPT_TAC;
        GEN_REWRITE_TAC LAND_CONV [ADD_SYM] THEN
        MP_TAC (SPECL [`U64 cap`; `LENGTH (xs:byte8 list)`] SUB_ADD) THEN
        ANTS_TAC THENL [MATCH_MP_TAC LT_IMP_LE THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LE_REFL]]];
      ALL_TAC] THEN
    SUBGOAL_THEN `x64_copied bias sp ptr xs ys sent stop p` ASSUME_TAC THENL
     [MP_TAC (REWRITE_RULE[x64_delivered] (ASSUME `x64_delivered act bias sp ptr xs ys sent stop p`)) THEN
      DISCH_THEN (ACCEPT_TAC o CONJUNCT2);
      ALL_TAC] THEN
    SUBGOAL_THEN `x64_ret_frame bias sent stop p` ASSUME_TAC THENL
     [MP_TAC (REWRITE_RULE[x64_copied; x64_read_frame; x64_close_frame] (ASSUME `x64_copied bias sp ptr xs ys sent stop p`)) THEN
      DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `x64_grow_loaded (x64_dmem stop) bias` ASSUME_TAC THENL
     [MATCH_MP_TAC X64_GROW_LOADED_RET_FRAME THEN EXISTS_TAC `sent:x64_data` THEN EXISTS_TAC `p:word64` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[x64_stream_run] THEN DISJ2_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`ys:byte8 list`; `stop:x64_data`; `p:word64`] THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    MP_TAC (REWRITE_RULE[LE_LT] (ASSUME `LENGTH (APPEND (xs:byte8 list) ys) <= U64 cap`)) THEN
    DISCH_THEN (DISJ_CASES_THEN ASSUME_TAC) THENL
     [(* Reuse branch: LENGTH (xs ++ ys) < U64 cap *)
      DISJ1_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC X64_TERMINATES_WEAKEN THEN
      EXISTS_TAC `\u. x64_pc u = W64 (2633392 + bias) /\
                      x64_prefix_read bias sp jobs desc cap ptr (APPEND xs ys) (x64_machine u) /\
                      x64_regs (x64_machine u) RSI = w64_offset ptr (LENGTH (APPEND xs ys)) /\
                      U64 (x64_regs (x64_machine u) RDX) = U64 cap - LENGTH (APPEND xs ys) /\
                      x64_dmem (x64_machine u) = x64_store 8 (x64_dmem stop) (W64 sp) (U64 (W64 (1498609 + bias))) /\
                      (!base_va zs. x64_bytes_at (x64_dmem stop) (W64 (base_va + bias)) zs /\ base_va + LENGTH zs <= 2642696 ==>
                        x64_bytes_at (x64_dmem (x64_machine u)) (W64 (base_va + bias)) zs)` THEN
      CONJ_TAC THENL
       [X_GEN_TAC `u:x64_state` THEN BETA_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
        REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
        FIRST_ASSUM (fun ih ->
          MATCH_MP_TAC (SPECL [`cap:word64`; `ptr:word64`; `APPEND (xs:byte8 list) ys`; `suffix:byte8 list`; `x64_machine u`] ih)) THEN
        REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
        REWRITE_TAC[x64_read_cursor] THEN REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
        MATCH_MP_TAC X64_GROW_LOADED_FRAME THEN EXISTS_TAC `x64_dmem stop` THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC X64_MAIN_READ_SHORT THEN EXISTS_TAC `sent:x64_data` THEN
        REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
        MP_TAC (REWRITE_RULE[x64_grow_loaded] (ASSUME `x64_grow_loaded (x64_dmem sent) bias`)) THEN
        DISCH_THEN (ACCEPT_TAC o CONJUNCT1)];
      (* Resize branch: LENGTH (xs ++ ys) = U64 cap *)
      DISJ2_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `0 < U64 cap` ASSUME_TAC THENL
       [REWRITE_TAC[GSYM (ASSUME `LENGTH (APPEND (xs:byte8 list) ys) = U64 cap`)] THEN
        MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `LENGTH (ys:byte8 list)` THEN
        REWRITE_TAC[LENGTH_APPEND; LE_ADDR] THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `U64 cap < WORD64_HALF` ASSUME_TAC THENL
       [SUBST1_TAC (SYM (ASSUME `LENGTH (APPEND (xs:byte8 list) ys) = U64 cap`)) THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC X64_TERMINATES_WEAKEN THEN
      EXISTS_TAC `\u. x64_pc u = W64 (2633424 + bias) /\
                      x64_reallocation bias sp jobs desc cap ptr (APPEND xs ys) (x64_machine u) /\
                      x64_dmem (x64_machine u) = x64_store 8 (x64_dmem stop) (W64 sp) (U64 (W64 (1498655 + bias))) /\
                      (!base_va zs. x64_bytes_at (x64_dmem stop) (W64 (base_va + bias)) zs /\ base_va + LENGTH zs <= 2642696 ==>
                        x64_bytes_at (x64_dmem (x64_machine u)) (W64 (base_va + bias)) zs)` THEN
      CONJ_TAC THENL
       [X_GEN_TAC `u:x64_state` THEN BETA_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
        REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
        SUBGOAL_THEN `x64_grow_loaded (x64_dmem (x64_machine u)) bias` ASSUME_TAC THENL
         [MATCH_MP_TAC X64_GROW_LOADED_FRAME THEN EXISTS_TAC `x64_dmem stop` THEN
          CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          ALL_TAC] THEN
        MP_TAC (REWRITE_RULE[x64_grows] (ASSUME `x64_grows grow bias sp jobs desc input`)) THEN
        DISCH_THEN (fun hg ->
          MP_TAC (SPECL [`APPEND (xs:byte8 list) ys`; `suffix:byte8 list`; `cap:word64`; `ptr:word64`; `x64_machine u`] hg)) THEN
        ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN (X_CHOOSE_THEN `reply:x64_data` (X_CHOOSE_THEN `q:word64`
          (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))) THEN
        MAP_EVERY EXISTS_TAC [`reply:x64_data`; `q:word64`] THEN
        REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
        SUBGOAL_THEN `x64_grow_loaded (x64_dmem reply) bias` ASSUME_TAC THENL
         [MATCH_MP_TAC X64_GROW_LOADED_RET_FRAME THEN EXISTS_TAC `x64_machine u` THEN EXISTS_TAC `q:word64` THEN
          CONJ_TAC THENL
           [FIRST_ASSUM ACCEPT_TAC;
            MP_TAC (REWRITE_RULE[x64_grow_frame] (ASSUME `x64_grow_frame bias sp (x64_machine u) reply q`)) THEN
            DISCH_THEN (ACCEPT_TAC o CONJUNCT1)];
          ALL_TAC] THEN
        MATCH_MP_TAC X64_TERMINATES_WEAKEN THEN
        EXISTS_TAC `\v. x64_pc v = W64 (2633392 + bias) /\
                        x64_prefix_read bias sp jobs desc (w64_add cap cap) (x64_regs reply RAX) (APPEND xs ys) (x64_machine v) /\
                        x64_regs (x64_machine v) RSI = w64_offset (x64_regs reply RAX) (LENGTH (APPEND xs ys)) /\
                        U64 (x64_regs (x64_machine v) RDX) = U64 cap /\
                        x64_dmem (x64_machine v) = x64_store 8 (x64_dmem reply) (W64 sp) (U64 (W64 (1498609 + bias))) /\
                        (!base_va zs. x64_bytes_at (x64_dmem reply) (W64 (base_va + bias)) zs /\ base_va + LENGTH zs <= 2642696 ==>
                          x64_bytes_at (x64_dmem (x64_machine v)) (W64 (base_va + bias)) zs)` THEN
        CONJ_TAC THENL
         [X_GEN_TAC `v:x64_state` THEN BETA_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
          REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
          FIRST_ASSUM (fun ih ->
            MATCH_MP_TAC (SPECL [`w64_add cap cap`; `x64_regs reply RAX`; `APPEND (xs:byte8 list) ys`; `suffix:byte8 list`; `x64_machine v`] ih)) THEN
          REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
          REWRITE_TAC[x64_read_cursor] THEN REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
           [MATCH_MP_TAC X64_GROW_LOADED_FRAME THEN EXISTS_TAC `x64_dmem reply` THEN
            CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
            MP_TAC (REWRITE_RULE[x64_grow_success] (ASSUME `x64_grow_success sp cap (x64_machine u) reply`)) THEN
            DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
            SUBGOAL_THEN `U64 (w64_add cap cap) = U64 cap + U64 cap` SUBST1_TAC THENL
             [MATCH_MP_TAC X64_DOUBLED_EXACT THEN FIRST_ASSUM ACCEPT_TAC;
              SUBST1_TAC (ASSUME `LENGTH (APPEND (xs:byte8 list) ys) = U64 cap`) THEN
              GEN_REWRITE_TAC LAND_CONV [GSYM ADD_0] THEN
              REWRITE_TAC[LT_ADD_LCANCEL] THEN FIRST_ASSUM ACCEPT_TAC]];
          MP_TAC (MATCH_MP X64_MAIN_REALLOC_RETURN
            (CONJ (ASSUME `2642696 + bias <= sp`)
              (CONJ (ASSUME `sp + 48 < WORD64_MOD`)
                (CONJ (CONJUNCT1 (CONJUNCT2 (REWRITE_RULE[x64_grow_loaded] (ASSUME `x64_grow_loaded (x64_dmem (x64_machine u)) bias`))))
                  (CONJ (CONJUNCT2 (CONJUNCT2 (CONJUNCT1 (REWRITE_RULE[x64_grow_loaded; x64_loop_loaded] (ASSUME `x64_grow_loaded (x64_dmem (x64_machine u)) bias`)))))
                    (CONJ (ASSUME `x64_reallocation bias sp jobs desc cap ptr (APPEND xs ys) (x64_machine u)`)
                      (ASSUME `x64_grow_frame bias sp (x64_machine u) reply q`))))))) THEN
          DISCH_THEN (fun h -> MATCH_MP_TAC (CONJUNCT2 h)) THEN
          CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
        MP_TAC (MATCH_MP X64_MAIN_GROW_FULL_RETURN
          (CONJ (ASSUME `2642696 + bias <= sp`)
            (CONJ (ASSUME `sp + 48 < WORD64_MOD`)
              (CONJ (ASSUME `x64_grow_loaded (x64_dmem sent) bias`)
                (CONJ (ASSUME `x64_below sp ptr cap`)
                  (CONJ (ASSUME `x64_prefix_read bias sp jobs desc cap ptr xs sent`)
                    (CONJ (ASSUME `x64_copied bias sp ptr xs ys sent stop p`)
                      (CONJ (ASSUME `0 < LENGTH (ys:byte8 list)`)
                        (CONJ (ASSUME `LENGTH (ys:byte8 list) < WORD64_HALF`)
                          (ASSUME `LENGTH (APPEND (xs:byte8 list) ys) = U64 cap`)))))))))) THEN
        DISCH_THEN (fun h -> MATCH_MP_TAC (CONJUNCT2 h)) THEN
        FIRST_ASSUM ACCEPT_TAC]]]);;

(* `X64MainReadComplete.v`: `Reports`, `Buffers`, `Closes`, `ReadPath`, `fallback_to_close` *)
let x64_read_reports = new_definition
 `x64_read_reports (report:x64_state->x64_state->bool) (bias:num) (sp:num) (jobs:word64) (path:word64) (desc:word64) <=>
    !stat.
      x64_second_request bias sp jobs path desc stat /\
      x64_bytes_at (x64_dmem stat) (W64 (1499878 + bias)) x64_out_return_accept ==>
      ?reply p size.
        report (MK_x64_state stat (W64 (2633328 + bias))) (MK_x64_state reply p) /\
        x64_buffer_frame bias sp stat reply p /\
        x64_load 8 (x64_dmem reply) (W64 (sp + 240)) = SOME (U64 size)`;;

let x64_read_buffers = new_definition
 `x64_read_buffers (report:x64_state->x64_state->bool) (alloc:x64_state->x64_state->bool)
                   (bias:num) (sp:num) (jobs:word64) (path:word64) (desc:word64) <=>
    !stat reply p size req.
      x64_second_request bias sp jobs path desc stat /\
      report (MK_x64_state stat (W64 (2633328 + bias))) (MK_x64_state reply p) /\
      x64_load 8 (x64_dmem reply) (W64 (sp + 240)) = SOME (U64 size) /\
      x64_malloc_request bias sp jobs path desc (x64_wanted (x64_low_reg reply RAX) size) req /\
      x64_bytes_at (x64_dmem req) (W64 (1499878 + bias)) x64_out_return_accept ==>
      ?stop q.
        alloc (MK_x64_state req (W64 (2633376 + bias))) (MK_x64_state stop q) /\
        x64_malloc_frame bias sp req stop q /\
        2642696 + bias <= U64 (x64_regs stop RAX) /\
        x64_below sp (x64_regs stop RAX) (x64_wanted (x64_low_reg reply RAX) size)`;;

let x64_read_closes = new_definition
 `x64_read_closes (finish:x64_state->x64_state->bool) (bias:num) (sp:num) (jobs:word64) (desc:word64) (input:byte8 list) <=>
    !result out.
      x64_located bias sp result input /\
      x64_close_at_call F bias sp jobs desc (x64_used input) result out /\
      x64_bytes_at (x64_dmem out) result input /\
      x64_bytes_at (x64_dmem out) (W64 (1499878 + bias)) x64_out_return_accept ==>
      ?stop p.
        finish (MK_x64_state out (W64 (2633360 + bias))) (MK_x64_state stop p) /\
        x64_close_frame bias sp out stop p /\
        x64_prefix_frame result input (x64_dmem out) (x64_dmem stop) /\
        (?x. x64_load 8 (x64_dmem stop) (W64 (sp + 16)) = SOME x)`;;

let x64_read_path = new_definition
 `x64_read_path (report:x64_state->x64_state->bool) (alloc:x64_state->x64_state->bool)
                (act:num->byte8 list->x64_state->x64_state->bool) (grow:x64_state->x64_state->bool)
                (finish:x64_state->x64_state->bool)
                (bias:num) (sp:num) (jobs:word64) (path:word64) (desc:word64)
                (input:byte8 list) (d:x64_data) <=>
    x64_terminates x64_read_step
      (\u1. x64_pc u1 = W64 (2633328 + bias) /\
            x64_second_request bias sp jobs path desc (x64_machine u1) /\
            x64_dmem (x64_machine u1) = x64_store 8 (x64_dmem d) (W64 sp) (U64 (W64 (1498516 + bias))) /\
            (?reply p size.
               report (MK_x64_state (x64_machine u1) (W64 (2633328 + bias))) (MK_x64_state reply p) /\
               x64_buffer_frame bias sp (x64_machine u1) reply p /\
               x64_load 8 (x64_dmem reply) (W64 (sp + 240)) = SOME (U64 size) /\
               x64_terminates x64_read_step
                 (\u2. x64_pc u2 = W64 (2633376 + bias) /\
                       x64_malloc_request bias sp jobs path desc (x64_wanted (x64_low_reg reply RAX) size) (x64_machine u2) /\
                       x64_dmem (x64_machine u2) = x64_store 8 (x64_dmem reply) (W64 sp) (U64 (W64 (1498554 + bias))) /\
                       (?stop q.
                          alloc (MK_x64_state (x64_machine u2) (W64 (2633376 + bias))) (MK_x64_state stop q) /\
                          x64_malloc_frame bias sp (x64_machine u2) stop q /\
                          x64_terminates x64_read_step
                            (\u3. x64_pc u3 = W64 (2633392 + bias) /\
                                  x64_first_read bias sp jobs path desc (x64_wanted (x64_low_reg reply RAX) size) (x64_regs stop RAX) (x64_machine u3) /\
                                  x64_dmem (x64_machine u3) = x64_store 8 (x64_dmem stop) (W64 sp) (U64 (W64 (1498609 + bias))) /\
                                  x64_stream_run (SUC (LENGTH input)) act grow bias sp jobs desc input
                                    (x64_wanted (x64_low_reg reply RAX) size) (x64_regs stop RAX) [] (x64_machine u3)
                                    (\result out.
                                       ?closed pc.
                                         finish (MK_x64_state out (W64 (2633360 + bias))) (MK_x64_state closed pc) /\
                                         x64_close_frame bias sp out closed pc /\
                                         x64_prefix_frame result input (x64_dmem out) (x64_dmem closed) /\
                                         x64_bytes_at (x64_dmem closed) result input /\
                                         (?x. x64_load 8 (x64_dmem closed) (W64 (sp + 16)) = SOME x)))
                            (MK_x64_state stop q)))
                 (MK_x64_state reply p)))
      (MK_x64_state d (W64 (1498498 + bias)))`;;

let X64_MAIN_FALLBACK_TO_CLOSE = prove
 (`!report alloc act grow finish bias sp jobs path desc m d input.
     2642696 + bias <= sp /\
     sp + 48 < WORD64_MOD /\
     x64_fallback_state sp jobs path desc m d /\
     x64_read_all_loaded m bias /\
     LENGTH input < WORD64_HALF /\
     x64_read_reports report bias sp jobs path desc /\
     x64_read_buffers report alloc bias sp jobs path desc /\
     x64_feeds act bias sp jobs desc input /\
     x64_eof act bias sp jobs desc input /\
     x64_grows grow bias sp jobs desc input /\
     x64_read_closes finish bias sp jobs desc input ==>
     x64_read_path report alloc act grow finish bias sp jobs path desc input d`,
  REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))))))))) THEN
  SUBGOAL_THEN `x64_dmem d = m` ASSUME_TAC THENL
   [MP_TAC (REWRITE_RULE[x64_fallback_state] (ASSUME `x64_fallback_state sp jobs path desc m d`)) THEN
    DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[x64_read_path] THEN
  MATCH_MP_TAC X64_TERMINATES_WEAKEN THEN
  EXISTS_TAC `\u1. x64_pc u1 = W64 (2633328 + bias) /\
                   x64_second_request bias sp jobs path desc (x64_machine u1) /\
                   x64_dmem (x64_machine u1) = x64_store 8 m (W64 sp) (U64 (W64 (1498516 + bias))) /\
                   (!base_va xs. x64_bytes_at m (W64 (base_va + bias)) xs /\ base_va + LENGTH xs <= 2642696 ==>
                     x64_bytes_at (x64_dmem (x64_machine u1)) (W64 (base_va + bias)) xs)` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `u1:x64_state` THEN BETA_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `x64_read_all_loaded (x64_dmem (x64_machine u1)) bias` ASSUME_TAC THENL
     [MATCH_MP_TAC X64_READ_ALL_LOADED_FRAME THEN EXISTS_TAC `m:word64->byte8 option` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC (REWRITE_RULE[x64_read_reports] (ASSUME `x64_read_reports report bias sp jobs path desc`)) THEN
    DISCH_THEN (fun hr -> MP_TAC (SPEC `x64_machine u1` hr)) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MP_TAC (REWRITE_RULE[x64_read_all_loaded] (ASSUME `x64_read_all_loaded (x64_dmem (x64_machine u1)) bias`)) THEN
        DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_THEN (X_CHOOSE_THEN `reply:x64_data` (X_CHOOSE_THEN `p:word64` (X_CHOOSE_THEN `size:word64`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))) THEN
    MAP_EVERY EXISTS_TAC [`reply:x64_data`; `p:word64`; `size:word64`] THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    SUBGOAL_THEN `x64_read_all_loaded (x64_dmem reply) bias` ASSUME_TAC THENL
     [MATCH_MP_TAC X64_READ_ALL_LOADED_RET_FRAME THEN EXISTS_TAC `x64_machine u1` THEN EXISTS_TAC `p:word64` THEN
      CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MP_TAC (REWRITE_RULE[x64_buffer_frame] (ASSUME `x64_buffer_frame bias sp (x64_machine u1) reply p`)) THEN
        DISCH_THEN (ACCEPT_TAC o CONJUNCT1)];
      ALL_TAC] THEN
    MATCH_MP_TAC X64_TERMINATES_WEAKEN THEN
    EXISTS_TAC `\u2. x64_pc u2 = W64 (2633376 + bias) /\
                     x64_malloc_request bias sp jobs path desc (x64_wanted (x64_low_reg reply RAX) size) (x64_machine u2) /\
                     x64_dmem (x64_machine u2) = x64_store 8 (x64_dmem reply) (W64 sp) (U64 (W64 (1498554 + bias))) /\
                     (!base_va xs. x64_bytes_at (x64_dmem reply) (W64 (base_va + bias)) xs /\ base_va + LENGTH xs <= 2642696 ==>
                       x64_bytes_at (x64_dmem (x64_machine u2)) (W64 (base_va + bias)) xs)` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `u2:x64_state` THEN BETA_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
      SUBGOAL_THEN `x64_read_all_loaded (x64_dmem (x64_machine u2)) bias` ASSUME_TAC THENL
       [MATCH_MP_TAC X64_READ_ALL_LOADED_FRAME THEN EXISTS_TAC `x64_dmem reply` THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      MP_TAC (REWRITE_RULE[x64_read_buffers] (ASSUME `x64_read_buffers report alloc bias sp jobs path desc`)) THEN
      DISCH_THEN (fun hb ->
        MP_TAC (SPECL [`x64_machine u1`; `reply:x64_data`; `p:word64`; `size:word64`; `x64_machine u2`] hb)) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
        MP_TAC (REWRITE_RULE[x64_read_all_loaded] (ASSUME `x64_read_all_loaded (x64_dmem (x64_machine u2)) bias`)) THEN
        DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      DISCH_THEN (X_CHOOSE_THEN `stop:x64_data` (X_CHOOSE_THEN `q:word64`
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))) THEN
      MAP_EVERY EXISTS_TAC [`stop:x64_data`; `q:word64`] THEN
      REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
      SUBGOAL_THEN `x64_read_all_loaded (x64_dmem stop) bias` ASSUME_TAC THENL
       [MATCH_MP_TAC X64_READ_ALL_LOADED_RET_FRAME THEN EXISTS_TAC `x64_machine u2` THEN EXISTS_TAC `q:word64` THEN
        CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          MP_TAC (REWRITE_RULE[x64_malloc_frame; x64_buffer_frame] (ASSUME `x64_malloc_frame bias sp (x64_machine u2) stop q`)) THEN
          DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      SUBGOAL_THEN `~(x64_regs stop RAX = W64 0)` ASSUME_TAC THENL
       [DISCH_TAC THEN
        UNDISCH_TAC `2642696 + bias <= U64 (x64_regs stop RAX)` THEN
        ASM_REWRITE_TAC[U64_W64] THEN
        SUBGOAL_THEN `0 MOD WORD64_MOD = 0` SUBST1_TAC THENL
         [REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
          REWRITE_TAC[LE; ADD_EQ_0] THEN CONV_TAC NUM_REDUCE_CONV];
        ALL_TAC] THEN
      MATCH_MP_TAC X64_TERMINATES_WEAKEN THEN
      EXISTS_TAC `\u3. x64_pc u3 = W64 (2633392 + bias) /\
                       x64_first_read bias sp jobs path desc (x64_wanted (x64_low_reg reply RAX) size) (x64_regs stop RAX) (x64_machine u3) /\
                       x64_dmem (x64_machine u3) = x64_store 8 (x64_dmem stop) (W64 sp) (U64 (W64 (1498609 + bias))) /\
                       (!base_va xs. x64_bytes_at (x64_dmem stop) (W64 (base_va + bias)) xs /\ base_va + LENGTH xs <= 2642696 ==>
                         x64_bytes_at (x64_dmem (x64_machine u3)) (W64 (base_va + bias)) xs)` THEN
      CONJ_TAC THENL
       [X_GEN_TAC `u3:x64_state` THEN BETA_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
        REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
        SUBGOAL_THEN `x64_read_all_loaded (x64_dmem (x64_machine u3)) bias` ASSUME_TAC THENL
         [MATCH_MP_TAC X64_READ_ALL_LOADED_FRAME THEN EXISTS_TAC `x64_dmem stop` THEN
          CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          ALL_TAC] THEN
        MP_TAC (REWRITE_RULE[x64_first_read]
          (ASSUME `x64_first_read bias sp jobs path desc (x64_wanted (x64_low_reg reply RAX) size) (x64_regs stop RAX) (x64_machine u3)`)) THEN
        DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
        MP_TAC (SPECL [`act:num->byte8 list->x64_state->x64_state->bool`; `grow:x64_state->x64_state->bool`;
                       `bias:num`; `sp:num`; `jobs:word64`; `desc:word64`; `input:byte8 list`;
                       `\result out. ?closed pc.
                          finish (MK_x64_state out (W64 (2633360 + bias))) (MK_x64_state closed pc) /\
                          x64_close_frame bias sp out closed pc /\
                          x64_prefix_frame result input (x64_dmem out) (x64_dmem closed) /\
                          x64_bytes_at (x64_dmem closed) result input /\
                          (?x. x64_load 8 (x64_dmem closed) (W64 (sp + 16)) = SOME x)`]
                 X64_MAIN_CONSUME_ALL) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
          X_GEN_TAC `result:word64` THEN X_GEN_TAC `out:x64_data` THEN
          DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
          BETA_TAC THEN
          MP_TAC (REWRITE_RULE[x64_read_closes] (ASSUME `x64_read_closes finish bias sp jobs desc input`)) THEN
          DISCH_THEN (fun hc -> MP_TAC (SPECL [`result:word64`; `out:x64_data`] hc)) THEN
          ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
          DISCH_THEN (X_CHOOSE_THEN `closed:x64_data` (X_CHOOSE_THEN `pc:word64`
            (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))) THEN
          MAP_EVERY EXISTS_TAC [`closed:x64_data`; `pc:word64`] THEN
          REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
          MATCH_MP_TAC X64_PREFIX_FRAME_BYTES THEN EXISTS_TAC `x64_dmem out` THEN
          CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          ALL_TAC] THEN
        DISCH_THEN (fun h ->
          MATCH_MP_TAC (SPECL [`SUC (LENGTH (input:byte8 list))`; `x64_wanted (x64_low_reg reply RAX) size`;
                               `x64_regs stop RAX`; `[]:byte8 list`; `input:byte8 list`; `x64_machine u3`] h)) THEN
        REPEAT CONJ_TAC THENL
         [REWRITE_TAC[LT_SUC_LE; LE_REFL];
          REWRITE_TAC[APPEND];
          REWRITE_TAC[x64_read_cursor; x64_prefix_read; x64_used; LENGTH; x64_bytes_at] THEN
          REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
           [MP_TAC (REWRITE_RULE[x64_read_all_loaded] (ASSUME `x64_read_all_loaded (x64_dmem (x64_machine u3)) bias`)) THEN
            DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
            REWRITE_TAC[x64_grow_loaded; x64_loop_loaded] THEN
            REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
            MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `1` THEN
            ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV]];
        MP_TAC (MATCH_MP X64_MAIN_MALLOC_RETURN
          (CONJ (ASSUME `2642696 + bias <= sp`)
            (CONJ (ASSUME `sp + 48 < WORD64_MOD`)
              (CONJ (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (REWRITE_RULE[x64_read_all_loaded] (ASSUME `x64_read_all_loaded (x64_dmem (x64_machine u2)) bias`)))))
                (CONJ (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (REWRITE_RULE[x64_read_all_loaded] (ASSUME `x64_read_all_loaded (x64_dmem (x64_machine u2)) bias`))))))
                  (CONJ (ASSUME `x64_malloc_request bias sp jobs path desc (x64_wanted (x64_low_reg reply RAX) size) (x64_machine u2)`)
                    (ASSUME `x64_malloc_frame bias sp (x64_machine u2) stop q`))))))) THEN
        DISCH_THEN (fun h -> MATCH_MP_TAC (CONJUNCT2 h)) THEN
        FIRST_ASSUM ACCEPT_TAC];
      MATCH_MP_TAC X64_MAIN_SECOND_RETURN THEN EXISTS_TAC `x64_machine u1` THEN
      REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
      MP_TAC (REWRITE_RULE[x64_read_all_loaded] (ASSUME `x64_read_all_loaded (x64_dmem (x64_machine u1)) bias`)) THEN
      DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    MATCH_MP_TAC X64_MAIN_FALLBACK_REQUEST THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    MP_TAC (REWRITE_RULE[x64_read_all_loaded] (ASSUME `x64_read_all_loaded m bias`)) THEN
    DISCH_THEN (ACCEPT_TAC o CONJUNCT1)]);;

(* ========================================================================= *)
(* Summary banner                                                            *)
(* ========================================================================= *)
let x64_numeric_main_read_loop_theorems = [
  "X64_READ_STEP_MONO", X64_READ_STEP_MONO;
  "X64_READ_STEP_LIFT_CALLER", X64_READ_STEP_LIFT_CALLER;
  "X64_READ_TERMINATES_LIFT_CALLER", X64_READ_TERMINATES_LIFT_CALLER;
  "X64_READ_TERMINATES_LIFT_CLOSE", X64_READ_TERMINATES_LIFT_CLOSE;
  "X64_READ_TERMINATES_LIFT_MAP", X64_READ_TERMINATES_LIFT_MAP;
  "X64_READ_TERMINATES_LIFT_TEST", X64_READ_TERMINATES_LIFT_TEST;
  "X64_READ_TERMINATES_LIFT_OUTPUT", X64_READ_TERMINATES_LIFT_OUTPUT;
  "X64_READ_FRESH_PADDING", X64_READ_FRESH_PADDING;
  "X64_PADDING14_MATCH", X64_PADDING14_MATCH;
  "X64_READ_NOP_STEP", X64_READ_NOP_STEP;
  "X64_LEN_FALLBACK_TEXT", X64_LEN_FALLBACK_TEXT;
  "X64_ELF_EMBEDDED_FALLBACK_TEXT", X64_ELF_EMBEDDED_FALLBACK_TEXT;
  "X64_FALLBACK_SLICES", X64_FALLBACK_SLICES;
  "X64_MAIN_FALLBACK_RUN", X64_MAIN_FALLBACK_RUN;
  "X64_MAIN_FALLBACK_REQUEST", X64_MAIN_FALLBACK_REQUEST;
  "X64_LEN_SIZE_TEXT", X64_LEN_SIZE_TEXT;
  "X64_ELF_EMBEDDED_SIZE_TEXT", X64_ELF_EMBEDDED_SIZE_TEXT;
  "X64_SIZE_SLICES", X64_SIZE_SLICES;
  "X64_CAPACITY_RANGE", X64_CAPACITY_RANGE;
  "X64_CHOSEN_CAPACITY", X64_CHOSEN_CAPACITY;
  "X64_CHOSEN_KEPT", X64_CHOSEN_KEPT;
  "X64_MAIN_CHOOSE_CAPACITY", X64_MAIN_CHOOSE_CAPACITY;
  "X64_MAIN_MALLOC_RUN", X64_MAIN_MALLOC_RUN;
  "X64_MAIN_SECOND_RETURN", X64_MAIN_SECOND_RETURN;
  "X64_LEN_START_TEXT", X64_LEN_START_TEXT;
  "X64_ELF_EMBEDDED_START_TEXT", X64_ELF_EMBEDDED_START_TEXT;
  "X64_START_SLICES", X64_START_SLICES;
  "X64_MAIN_MALLOC_RETURN", X64_MAIN_MALLOC_RETURN;
  "X64_LEN_READ_TEXT", X64_LEN_READ_TEXT;
  "X64_ELF_EMBEDDED_READ_TEXT", X64_ELF_EMBEDDED_READ_TEXT;
  "X64_READ_SLICES", X64_READ_SLICES;
  "X64_READ_REQUEST_BOUNDS", X64_READ_REQUEST_BOUNDS;
  "X64_PREFIX_FRAME_BYTES", X64_PREFIX_FRAME_BYTES;
  "X64_LEN_END_TEXTS", X64_LEN_END_TEXTS;
  "X64_ELF_EMBEDDED_END_FILE", X64_ELF_EMBEDDED_END_FILE;
  "X64_MAIN_READ_RESULT", X64_MAIN_READ_RESULT;
  "X64_MAIN_END_CALL", X64_MAIN_END_CALL;
  "X64_MAIN_READ_RETURN", X64_MAIN_READ_RETURN;
  "X64_LEN_BACK_TEXT", X64_LEN_BACK_TEXT;
  "X64_ELF_EMBEDDED_BACK_TEXT", X64_ELF_EMBEDDED_BACK_TEXT;
  "X64_MAIN_READ_BACK_RUN", X64_MAIN_READ_BACK_RUN;
  "X64_MAIN_READ_ADVANCE", X64_MAIN_READ_ADVANCE;
  "X64_MAIN_READ_SHORT", X64_MAIN_READ_SHORT;
  "X64_MAIN_READ_EXACTLY_FULL", X64_MAIN_READ_EXACTLY_FULL;
  "X64_MAIN_READ_END_REQUEST", X64_MAIN_READ_END_REQUEST;
  "X64_LEN_GROW_TEXT", X64_LEN_GROW_TEXT;
  "X64_ELF_EMBEDDED_GROW_TEXT", X64_ELF_EMBEDDED_GROW_TEXT;
  "X64_DOUBLED_EXACT", X64_DOUBLED_EXACT;
  "X64_MAIN_GROW_CHECK_RUN", X64_MAIN_GROW_CHECK_RUN;
  "X64_MAIN_GROW_SEND_RUN", X64_MAIN_GROW_SEND_RUN;
  "X64_MAIN_GROW_FULL_RETURN", X64_MAIN_GROW_FULL_RETURN;
  "X64_MAIN_GROW_RESULT_RUN", X64_MAIN_GROW_RESULT_RUN;
  "X64_MOVED_BYTES", X64_MOVED_BYTES;
  "X64_MAIN_REALLOC_RETURN", X64_MAIN_REALLOC_RETURN;
  "X64_GROW_LOADED_FRAME", X64_GROW_LOADED_FRAME;
  "X64_GROW_LOADED_RET_FRAME", X64_GROW_LOADED_RET_FRAME;
  "X64_READ_ALL_LOADED_FRAME", X64_READ_ALL_LOADED_FRAME;
  "X64_READ_ALL_LOADED_RET_FRAME", X64_READ_ALL_LOADED_RET_FRAME;
  "X64_MAIN_CONSUME_ALL", X64_MAIN_CONSUME_ALL;
  "X64_MAIN_FALLBACK_TO_CLOSE", X64_MAIN_FALLBACK_TO_CLOSE;
];;

let () =
  List.iter (fun (name, th) ->
    if hyp th <> [] then failwith ("non-empty hyp in " ^ name);
    Printf.printf "[X64 NUMERIC MAIN READ LOOP VERIFIED] %s\n%!" name)
    x64_numeric_main_read_loop_theorems;
  Printf.printf "[X64 NUMERIC MAIN READ LOOP AUDIT PASS] count=%d axioms=%d\n%!"
    (List.length x64_numeric_main_read_loop_theorems)
    (List.length (axioms ()));;


