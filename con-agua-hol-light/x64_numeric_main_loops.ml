(* ========================================================================= *)
(* x64_numeric_main_loops.ml: Faithful HOL Light port of `X64MainAdvance.v`, *)
(* `X64MainTest32.v`, `X64MainDec32.v`, and `X64MainCompareBytes.v` over     *)
(* genuine fixed-width `word64`/`byte8` and the concrete label-free x86-64   *)
(* byte machine.                                                             *)
(*                                                                           *)
(* Proves:                                                                   *)
(*   - Part 1 (`X64MainAdvance.v`): 64-bit `DEC r64` (`x64_decode_dec64`,    *)
(*     `x64_decremented`, `X64_DEC64_KEEPS_CARRY`), `x64_loop_step`          *)
(*     preserving every `x64_plt_step` / `x64_output_step` derivation        *)
(*     (`X64_LOOP_STEP_MONO`, `X64_LOOP_STEP_LIFT_PLT`,                      *)
(*     `X64_LOOP_TERMINATES_LIFT_PLT`), concrete 11-byte `advise_huge`       *)
(*     update (`ADD R13,R12`; `ADD RBX,R12`; `DEC RBP`; `JE +44` at          *)
(*     `1498816 + bias`), ELF relocation preservation                        *)
(*     (`X64_ELF_EMBEDDED_UPDATE_TEXT`), and 4-step `X64_MAIN_ADVANCE_UPDATE`*)
(*     branching to `1498871 + bias` iff `U64 (x64_regs d RBP) = 1`.         *)
(*   - Part 2 (`X64MainTest32.v` & `X64MainDec32.v`): narrow 32-bit          *)
(*     `TEST r32,r32` (`x64_decode_test32`, `x64_tested32`, `x64_test_step`) *)
(*     and narrow 32-bit `DEC r32` (`x64_decode_dec32`, `x64_dec32`,         *)
(*     `x64_argv_step`) with full lifting lemmas (`X64_TEST_STEP_MONO`,      *)
(*     `X64_TEST_TERMINATES_LIFT_LOOP`, `X64_ARGV_STEP_MONO`,                *)
(*     `X64_ARGV_TERMINATES_LIFT_TEST`), `X64_TEST32_STEP`,                  *)
(*     `X64_TESTED32_NE`, `X64_DEC32_KEEPS_CARRY`, `X64_DEC_EBP_STEP`.       *)
(*   - Part 3 (`X64MainCompareBytes.v`): bounded C string comparison         *)
(*     `x64_compare_n` with exact NUL rule (`X64_COMPARE_N_EQUAL_NONZERO`),  *)
(*     7-byte `"--jobs="` prefix (`X64_JOBS_BYTES_COMPARE`), and exact       *)
(*     `strncmp` result bridge (`X64_COMPARISON_RESULT_IFF`) directly        *)
(*     connecting Module 47's `X64_MAIN_ENTRY_TO_STRNCMP` to `"--jobs="`!    *)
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
open X64_memory_frames;;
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
open X64_numeric_main_tail_elf;;
open X64_numeric_output_return;;
open X64_numeric_output_plt;;
open X64_numeric_output_tagged;;
open X64_numeric_main_prologue;;

let step_eval_l = X64_numeric_output_tagged.step_eval_t;;
let tail_decode_eval_l = X64_numeric_output_tagged.tail_decode_eval_t;;
let extra_eval_l = X64_numeric_output_tagged.extra_eval_t;;
let unsigned_le_conv_l = X64_numeric_output_tagged.unsigned_le_conv_t;;

(* ------------------------------------------------------------------------- *)
(* Part 1: `X64MainAdvance.v` — 64-bit `DEC r64` & `advise_huge` Loop Update *)
(* ------------------------------------------------------------------------- *)
let x64_high_next = new_definition `x64_high_next : byte8 list = MAP B8 [77; 1; 229]`;;
let x64_low_next  = new_definition `x64_low_next  : byte8 list = MAP B8 [76; 1; 227]`;;
let x64_dec_count = new_definition `x64_dec_count : byte8 list = MAP B8 [72; 255; 205]`;;
let x64_jump_done = new_definition `x64_jump_done : byte8 list = MAP B8 [116; 44]`;;

let x64_update_text = new_definition
 `x64_update_text : byte8 list =
    APPEND x64_high_next (APPEND x64_low_next (APPEND x64_dec_count x64_jump_done))`;;

let x64_advance_at = new_definition
 `x64_advance_at (m:word64->byte8 option) (bias:num) <=>
    x64_bytes_at m (W64 (1498816 + bias)) x64_update_text`;;

let x64_decode_dec64 = new_definition
 `x64_decode_dec64 (xs:byte8 list) : reg16 option =
    match xs with
    | CONS prefix (CONS op args) ->
        if U8 prefix = 72 /\ U8 op = 255 then
          match x64_decode_rm 72 args with
          | SOME (RCX, XReg r, 1) -> SOME r
          | _ -> NONE
        else NONE
    | _ -> NONE`;;

let x64_decremented = new_definition
 `x64_decremented (d:x64_data) (r:reg16) : x64_data =
    let old = x64_regs d r in
    let v = w64_sub old (W64 1) in
    let f = x64_sub_flags old (W64 1) v in
    let flags' = MK_flags (fl_cf (x64_stat d)) (fl_pf f) (fl_af f) (fl_zf f) (fl_sf f) (fl_ofl f) in
    x64_set_reg (x64_set_flags d flags') r v`;;

let x64_loop_step = new_definition
 `x64_loop_step (P:x64_state->bool) (s:x64_state) <=>
    x64_plt_step P s \/
    (let p = x64_pc s in
     let d = x64_machine s in
     let xs = x64_current_bytes (x64_dmem d) p 15 in
     match x64_decode_dec64 xs with
     | SOME r -> P (MK_x64_state (x64_decremented d r) (w64_offset p 3))
     | NONE -> F)`;;

let x64_advance_reg = new_definition
 `x64_advance_reg (d:x64_data) (r:reg16) : x64_data =
    let a = x64_regs d R12 in
    let b = x64_regs d r in
    let v = w64_add b a in
    x64_set_reg (x64_set_flags d (x64_add_flags a b v)) r v`;;

let x64_loop_pointers = new_definition
 `x64_loop_pointers (d:x64_data) = x64_advance_reg (x64_advance_reg d R13) RBX`;;

let x64_loop_advanced = new_definition
 `x64_loop_advanced (d:x64_data) = x64_decremented (x64_loop_pointers d) RBP`;;

let X64_DEC64_KEEPS_CARRY = prove
 (`!d r. fl_cf (x64_stat (x64_decremented d r)) = fl_cf (x64_stat d)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_decremented; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[x64_set_reg; x64_set_flags; x64_stat; fl_cf]);;

let X64_LOOP_STEP_MONO = prove
 (`!P Q. (!t. P t ==> Q t) ==> (!s. x64_loop_step P s ==> x64_loop_step Q s)`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun hpq ->
    X_GEN_TAC `s:x64_state` THEN
    REWRITE_TAC[x64_loop_step; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    DISCH_THEN (DISJ_CASES_THEN2
      (fun h ->
        DISJ1_TAC THEN
        MP_TAC (MATCH_MP (SPECL [`P:x64_state->bool`; `Q:x64_state->bool`] X64_PLT_STEP_MONO) hpq) THEN
        DISCH_THEN (fun hm -> MATCH_MP_TAC hm THEN ACCEPT_TAC h))
      (fun h ->
        DISJ2_TAC THEN
        DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `r:reg16` ASSUME_TAC)
          (ISPEC `x64_decode_dec64 (x64_current_bytes (x64_dmem (x64_machine s)) (x64_pc s) 15)`
             X64_OPTION_CASES) THENL
         [MP_TAC h THEN ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[] THEN MATCH_MP_TAC hpq THEN
          MP_TAC h THEN ASM_REWRITE_TAC[]]))));;

let X64_LOOP_STEP_LIFT_PLT = prove
 (`!P s. x64_plt_step P s ==> x64_loop_step P s`,
  REWRITE_TAC[x64_loop_step] THEN REPEAT STRIP_TAC THEN DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_LOOP_TERMINATES_LIFT_PLT = prove
 (`!P s. x64_terminates x64_plt_step P s ==> x64_terminates x64_loop_step P s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_terminates] THEN DISCH_THEN (fun hterm ->
    X_GEN_TAC `R:x64_state->bool` THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    MATCH_MP_TAC (SPEC `R:x64_state->bool` hterm) THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `u:x64_state` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC X64_LOOP_STEP_LIFT_PLT THEN FIRST_ASSUM ACCEPT_TAC]));;

let X64_LEN_UPDATE_TEXT = prove
 (`LENGTH x64_update_text = 11`,
  REWRITE_TAC[x64_update_text; x64_high_next; x64_low_next; x64_dec_count; x64_jump_done;
              LENGTH_APPEND; LENGTH_MAP; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X64_ELF_EMBEDDED_UPDATE_TEXT = prove
 (`!f bias value old.
     elf_file_at f 1494720 x64_update_text /\
     2642696 + bias < WORD64_MOD ==>
     x64_advance_at (elf_install_image f bias elf_checker_relocations value old) bias`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[x64_advance_at] THEN
  SUBGOAL_THEN `W64 (1498816 + bias) = W64 ((1494720 + 4096) + bias)` SUBST1_TAC THENL
   [AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC X64_ELF_EMBEDDED_EXEC_SLICE THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[X64_LEN_UPDATE_TEXT] THEN CONV_TAC NUM_REDUCE_CONV]);;

let X64_UPDATE_SLICES = prove
 (`!m bias.
     x64_advance_at m bias ==>
     x64_bytes_at m (W64 (1498816 + bias)) x64_high_next /\
     x64_bytes_at m (W64 (1498819 + bias)) x64_low_next /\
     x64_bytes_at m (W64 (1498822 + bias)) x64_dec_count /\
     x64_bytes_at m (W64 (1498825 + bias)) x64_jump_done`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_advance_at; x64_update_text; X64_BYTES_AT_APPEND; X64_W64_SITE_OFFSET] THEN
  REWRITE_TAC[x64_high_next; x64_low_next; x64_dec_count; LENGTH_MAP; LENGTH] THEN
  CONV_TAC (LAND_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM x64_high_next; GSYM x64_low_next; GSYM x64_dec_count] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_DECODE_HIGH_NEXT = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_high_next tail) =
     SOME (XBin XAdd (XReg R13) (XRM (XReg R12)), 3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_high_next] THEN tail_decode_eval_l);;

let X64_DECODE_LOW_NEXT = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_low_next tail) =
     SOME (XBin XAdd (XReg RBX) (XRM (XReg R12)), 3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_low_next] THEN tail_decode_eval_l);;

let X64_DECODE_DEC_COUNT = prove
 (`!tail. x64_decode_dec64 (APPEND x64_dec_count tail) = SOME RBP`,
  GEN_TAC THEN REWRITE_TAC[x64_dec_count; MAP; APPEND; x64_decode_dec64] THEN
  step_eval_l [x64_decode_rm; x64_rex_field; x64_middle_field; x64_reg_of] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv) THEN REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let X64_JUMP_DONE_TARGET = prove
 (`!p tail.
     x64_numeric_target p (APPEND x64_jump_done tail) =
     w64_add (w64_offset p 2) (W64 44)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_jump_done; MAP; APPEND; x64_numeric_target;
              U8_B8; BYTE8_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[x64_displacement_target; x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_l) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let X64_DECODE_JUMP_DONE = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_jump_done tail) = SOME (XJumpIf CE [], 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_jump_done; MAP; APPEND] THEN
  step_eval_l [x64_decode_at] THEN
  step_eval_l [x64_relative_cond; x64_decode_cond; x64_relative] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv) THEN REWRITE_TAC[] THEN
  REWRITE_TAC[x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_l) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 116) (CONS (B8 44) tail)) =
     w64_add (w64_offset p 2) (W64 44)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_jump_done; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_JUMP_DONE_TARGET));
    REWRITE_TAC[]]);;

(* 4-step concrete `advise_huge` loop update: `1498816 + bias` -> `1498871` or `1498827` *)
let X64_MAIN_ADVANCE_UPDATE = prove
 (`!bias d Q.
     x64_advance_at (x64_dmem d) bias /\
     Q (MK_x64_state (x64_loop_advanced d)
          (W64 ((if U64 (x64_regs d RBP) = 1 then 1498871 else 1498827) + bias))) ==>
     x64_terminates x64_loop_step Q (MK_x64_state d (W64 (1498816 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC (MATCH_MP X64_UPDATE_SLICES (ASSUME `x64_advance_at (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* Step 1: ADD R13, R12 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_LOOP_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_LOOP_STEP_LIFT_PLT THEN MATCH_MP_TAC X64_PLT_STEP_LIFT_OUTPUT THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r1. x64_current_bytes (x64_dmem d) (W64 (1498816 + bias)) 15 = APPEND x64_high_next r1`
    (X_CHOOSE_THEN `r1:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_high_next; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_HIGH_NEXT; x64_interp_all; x64_read_op_all;
                  X64_READ_REG64; X64_WRITE_REG64; X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN
    `x64_set_reg (x64_set_flags d (x64_add_flags (x64_regs d R12) (x64_regs d R13) (w64_add (x64_regs d R13) (x64_regs d R12))))
       R13 (w64_add (x64_regs d R13) (x64_regs d R12)) = x64_advance_reg d R13` SUBST1_TAC THENL
   [REWRITE_TAC[x64_advance_reg; LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN REFL_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `d1 = x64_advance_reg d R13` THEN
  (* Step 2: ADD RBX, R12 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_LOOP_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_LOOP_STEP_LIFT_PLT THEN MATCH_MP_TAC X64_PLT_STEP_LIFT_OUTPUT THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r2. x64_current_bytes (x64_dmem d1) (W64 (1498819 + bias)) 15 = APPEND x64_low_next r2`
    (X_CHOOSE_THEN `r2:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "d1" THEN REWRITE_TAC[x64_advance_reg; LET_DEF; LET_END_DEF] THEN
      CONV_TAC (REDEPTH_CONV BETA_CONV) THEN REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_low_next; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_LOW_NEXT; x64_interp_all; x64_read_op_all;
                  X64_READ_REG64; X64_WRITE_REG64; X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN
    `x64_set_reg (x64_set_flags d1 (x64_add_flags (x64_regs d1 R12) (x64_regs d1 RBX) (w64_add (x64_regs d1 RBX) (x64_regs d1 R12))))
       RBX (w64_add (x64_regs d1 RBX) (x64_regs d1 R12)) = x64_loop_pointers d` SUBST1_TAC THENL
   [EXPAND_TAC "d1" THEN REWRITE_TAC[x64_loop_pointers; x64_advance_reg; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN REFL_TAC;
    ALL_TAC] THEN
  (* Step 3: DEC RBP *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_LOOP_STEP_MONO; ALL_TAC] THEN
  REWRITE_TAC[x64_loop_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN DISJ2_TAC THEN
  SUBGOAL_THEN `?r3. x64_current_bytes (x64_dmem (x64_loop_pointers d)) (W64 (1498822 + bias)) 15 = APPEND x64_dec_count r3`
    (X_CHOOSE_THEN `r3:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [REWRITE_TAC[x64_loop_pointers; x64_advance_reg; LET_DEF; LET_END_DEF] THEN
      CONV_TAC (REDEPTH_CONV BETA_CONV) THEN REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_dec_count; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[X64_DECODE_DEC_COUNT; X64_W64_SITE_OFFSET; GSYM x64_loop_advanced] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  (* Step 4: JE +44 -> 1498871 or 1498827 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_LOOP_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_LOOP_STEP_LIFT_PLT THEN MATCH_MP_TAC X64_PLT_STEP_LIFT_OUTPUT THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r4. x64_current_bytes (x64_dmem (x64_loop_advanced d)) (W64 (1498825 + bias)) 15 = APPEND x64_jump_done r4`
    (X_CHOOSE_THEN `r4:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [REWRITE_TAC[x64_loop_advanced; x64_decremented; x64_loop_pointers; x64_advance_reg;
                  LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
      REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_jump_done; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_JUMP_DONE; X64_JUMP_DONE_TARGET; x64_interp_all;
                  X64_W64_SITE_OFFSET; W64_ADD_W64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  SUBGOAL_THEN `1498825 + 2 = 1498827` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `(1498827 + bias) + 44 = 1498871 + bias` SUBST1_TAC THENL
   [SUBGOAL_THEN `(1498827 + bias) + 44 = (1498827 + 44) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_test_cond CE (x64_stat (x64_loop_advanced d)) <=> U64 (x64_regs d RBP) = 1`
    SUBST1_TAC THENL
   [REWRITE_TAC[x64_loop_advanced; x64_decremented; x64_loop_pointers; x64_advance_reg;
                LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[X64_REGS_SET_REG; X64_REGS_SET_FLAGS; distinctness "reg16"] THEN
    REWRITE_TAC[x64_test_cond; x64_set_reg; x64_set_flags; x64_stat; fl_zf;
                x64_sub_flags; x64_flags_from_result;
                W64_SUB_ZERO_IFF; W64_EQ_IFF; U64_W64; WORD64_MOD] THEN
    CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN REFL_TAC;
    ALL_TAC] THEN
  COND_CASES_TAC THEN MATCH_MP_TAC X64_TERMINATES_BASE THEN
  UNDISCH_TAC `(Q:x64_state->bool) (MK_x64_state (x64_loop_advanced d) (W64 ((if U64 (x64_regs d RBP) = 1 then 1498871 else 1498827) + bias)))` THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Part 2: `X64MainTest32.v` & `X64MainDec32.v` — Narrow 32-bit TEST & DEC   *)
(* ------------------------------------------------------------------------- *)
let x64_decode_test32 = new_definition
 `x64_decode_test32 (xs:byte8 list) : reg16 option =
    match xs with
    | [] -> NONE
    | CONS op args ->
        if U8 op = 133 then
          match x64_decode_rm 0 args with
          | SOME (r, XReg q, 1) -> if r = q then SOME r else NONE
          | _ -> NONE
        else NONE`;;

let x64_low_reg = new_definition
 `x64_low_reg (d:x64_data) (r:reg16) : num = x64_lo32 (U64 (x64_regs d r))`;;

let x64_tested32 = new_definition
 `x64_tested32 (d:x64_data) (r:reg16) (af:bool) : x64_data =
    x64_set_flags d (x64_flags32 (x64_low_reg d r) F af F)`;;

let x64_test_step = new_definition
 `x64_test_step (P:x64_state->bool) (s:x64_state) <=>
    x64_loop_step P s \/
    (let p = x64_pc s in
     let d = x64_machine s in
     let xs = x64_current_bytes (x64_dmem d) p 15 in
     match x64_decode_test32 xs with
     | SOME r -> !af. P (MK_x64_state (x64_tested32 d r af) (w64_offset p 2))
     | NONE -> F)`;;

let x64_decode_dec32 = new_definition
 `x64_decode_dec32 (xs:byte8 list) : reg16 option =
    match xs with
    | [] -> NONE
    | CONS op args ->
        if U8 op = 255 then
          match x64_decode_rm 0 args with
          | SOME (RCX, XReg r, 1) -> SOME r
          | _ -> NONE
        else NONE`;;

let x64_dec32 = new_definition
 `x64_dec32 (d:x64_data) (r:reg16) : x64_data =
    let x = x64_low_reg d r in
    let f = x64_cmp_flags32 x 1 in
    let flags' = MK_flags (fl_cf (x64_stat d)) (fl_pf f) (fl_af f) (fl_zf f) (fl_sf f) (fl_ofl f) in
    x64_set_reg (x64_set_flags d flags') r (W64 (x64_lo32 (x + 4294967295)))`;;

let x64_argv_step = new_definition
 `x64_argv_step (P:x64_state->bool) (s:x64_state) <=>
    x64_test_step P s \/
    (let p = x64_pc s in
     let d = x64_machine s in
     let xs = x64_current_bytes (x64_dmem d) p 15 in
     match x64_decode_dec32 xs with
     | SOME r -> P (MK_x64_state (x64_dec32 d r) (w64_offset p 2))
     | NONE -> F)`;;

let X64_TEST_STEP_MONO = prove
 (`!P Q. (!t. P t ==> Q t) ==> (!s. x64_test_step P s ==> x64_test_step Q s)`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun hpq ->
    X_GEN_TAC `s:x64_state` THEN
    REWRITE_TAC[x64_test_step; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    DISCH_THEN (DISJ_CASES_THEN2
      (fun h ->
        DISJ1_TAC THEN
        MP_TAC (MATCH_MP (SPECL [`P:x64_state->bool`; `Q:x64_state->bool`] X64_LOOP_STEP_MONO) hpq) THEN
        DISCH_THEN (fun hm -> MATCH_MP_TAC hm THEN ACCEPT_TAC h))
      (fun h ->
        DISJ2_TAC THEN
        DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `r:reg16` ASSUME_TAC)
          (ISPEC `x64_decode_test32 (x64_current_bytes (x64_dmem (x64_machine s)) (x64_pc s) 15)`
             X64_OPTION_CASES) THENL
         [MP_TAC h THEN ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[] THEN X_GEN_TAC `af:bool` THEN MATCH_MP_TAC hpq THEN
          MP_TAC h THEN ASM_REWRITE_TAC[] THEN DISCH_THEN (fun h1 -> ACCEPT_TAC (SPEC `af:bool` h1))]))));;

let X64_TEST_STEP_LIFT_LOOP = prove
 (`!P s. x64_loop_step P s ==> x64_test_step P s`,
  REWRITE_TAC[x64_test_step] THEN REPEAT STRIP_TAC THEN DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_TEST_TERMINATES_LIFT_LOOP = prove
 (`!P s. x64_terminates x64_loop_step P s ==> x64_terminates x64_test_step P s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_terminates] THEN DISCH_THEN (fun hterm ->
    X_GEN_TAC `R:x64_state->bool` THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    MATCH_MP_TAC (SPEC `R:x64_state->bool` hterm) THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `u:x64_state` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC X64_TEST_STEP_LIFT_LOOP THEN FIRST_ASSUM ACCEPT_TAC]));;

let X64_ARGV_STEP_MONO = prove
 (`!P Q. (!t. P t ==> Q t) ==> (!s. x64_argv_step P s ==> x64_argv_step Q s)`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun hpq ->
    X_GEN_TAC `s:x64_state` THEN
    REWRITE_TAC[x64_argv_step; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    DISCH_THEN (DISJ_CASES_THEN2
      (fun h ->
        DISJ1_TAC THEN
        MP_TAC (MATCH_MP (SPECL [`P:x64_state->bool`; `Q:x64_state->bool`] X64_TEST_STEP_MONO) hpq) THEN
        DISCH_THEN (fun hm -> MATCH_MP_TAC hm THEN ACCEPT_TAC h))
      (fun h ->
        DISJ2_TAC THEN
        DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `r:reg16` ASSUME_TAC)
          (ISPEC `x64_decode_dec32 (x64_current_bytes (x64_dmem (x64_machine s)) (x64_pc s) 15)`
             X64_OPTION_CASES) THENL
         [MP_TAC h THEN ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[] THEN MATCH_MP_TAC hpq THEN
          MP_TAC h THEN ASM_REWRITE_TAC[]]))));;

let X64_ARGV_STEP_LIFT_TEST = prove
 (`!P s. x64_test_step P s ==> x64_argv_step P s`,
  REWRITE_TAC[x64_argv_step] THEN REPEAT STRIP_TAC THEN DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_ARGV_TERMINATES_LIFT_TEST = prove
 (`!P s. x64_terminates x64_test_step P s ==> x64_terminates x64_argv_step P s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_terminates] THEN DISCH_THEN (fun hterm ->
    X_GEN_TAC `R:x64_state->bool` THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    MATCH_MP_TAC (SPEC `R:x64_state->bool` hterm) THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `u:x64_state` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC X64_ARGV_STEP_LIFT_TEST THEN FIRST_ASSUM ACCEPT_TAC]));;

let X64_TESTED32_NE = prove
 (`!d r af. x64_test_cond CNE (x64_stat (x64_tested32 d r af)) <=> ~(x64_low_reg d r = 0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_tested32; x64_set_flags; x64_stat; x64_test_cond; x64_flags32; fl_zf]);;

let X64_DEC32_KEEPS_CARRY = prove
 (`!d r. fl_cf (x64_stat (x64_dec32 d r)) = fl_cf (x64_stat d)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_dec32; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[x64_set_reg; x64_set_flags; x64_stat; fl_cf]);;

let X64_DECODE_TEST_EAX = prove
 (`!tail. x64_decode_test32 (APPEND [B8 133; B8 192] tail) = SOME RAX`,
  GEN_TAC THEN REWRITE_TAC[APPEND; x64_decode_test32] THEN
  step_eval_l [x64_decode_rm; x64_rex_field; x64_middle_field; x64_reg_of] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv) THEN REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let X64_DECODE_DEC_EBP = prove
 (`!tail. x64_decode_dec32 (APPEND [B8 255; B8 205] tail) = SOME RBP`,
  GEN_TAC THEN REWRITE_TAC[APPEND; x64_decode_dec32] THEN
  step_eval_l [x64_decode_rm; x64_rex_field; x64_middle_field; x64_reg_of] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv) THEN REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let X64_TEST32_STEP = prove
 (`!bias a d modrm r Q.
     (!tail. x64_decode_test32 (APPEND [B8 133; modrm] tail) = SOME r) /\
     x64_bytes_at (x64_dmem d) (W64 (a + bias)) [B8 133; modrm] /\
     (!af. x64_terminates x64_test_step Q
             (MK_x64_state (x64_tested32 d r af) (W64 ((a + 2) + bias)))) ==>
     x64_terminates x64_test_step Q (MK_x64_state d (W64 (a + bias)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (fun hq ->
    MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_TEST_STEP_MONO; ALL_TAC] THEN
    REWRITE_TAC[x64_test_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN DISJ2_TAC THEN
    SUBGOAL_THEN `?rest. x64_current_bytes (x64_dmem d) (W64 (a + bias)) 15 = APPEND [B8 133; modrm] rest`
      (X_CHOOSE_THEN `rest:byte8 list` ASSUME_TAC) THENL
     [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[X64_W64_SITE_OFFSET] THEN
    X_GEN_TAC `af:bool` THEN
    ACCEPT_TAC (SPEC `af:bool` hq)))));;

let X64_DEC_EBP_STEP = prove
 (`!bias a d Q.
     x64_bytes_at (x64_dmem d) (W64 (a + bias)) [B8 255; B8 205] /\
     Q (MK_x64_state (x64_dec32 d RBP) (W64 ((a + 2) + bias))) ==>
     x64_terminates x64_argv_step Q (MK_x64_state d (W64 (a + bias)))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_ARGV_STEP_MONO; ALL_TAC] THEN
  REWRITE_TAC[x64_argv_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN DISJ2_TAC THEN
  SUBGOAL_THEN `?rest. x64_current_bytes (x64_dmem d) (W64 (a + bias)) 15 = APPEND [B8 255; B8 205] rest`
    (X_CHOOSE_THEN `rest:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[X64_DECODE_DEC_EBP; X64_W64_SITE_OFFSET] THEN
  MATCH_MP_TAC X64_TERMINATES_BASE THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Part 3: `X64MainCompareBytes.v` — Exact Bounded `strncmp` & `"--jobs="`   *)
(* ------------------------------------------------------------------------- *)
let x64_cmp_INDUCT, x64_cmp_RECURSION = define_type
  "x64_cmp = XCmpLt | XCmpEq | XCmpGt";;

let x64_compare_n = new_recursive_definition num_RECURSION
 `(!m p q. x64_compare_n 0 m p q = SOME XCmpEq) /\
  (!k m p q.
     x64_compare_n (SUC k) m p q =
       match m p, m q with
       | SOME x, SOME y ->
           if U8 x = U8 y then
             if U8 y = 0 then SOME XCmpEq
             else x64_compare_n k m (w64_add p (W64 1)) (w64_add q (W64 1))
           else SOME (if U8 x < U8 y then XCmpLt else XCmpGt)
       | _ -> NONE)`;;

let x64_jobs_prefix = new_definition
 `x64_jobs_prefix : byte8 list = MAP B8 [45; 45; 106; 111; 98; 115; 61]`;;

let x64_comparison_result = new_definition
 `x64_comparison_result (sent:x64_data) (stop:x64_data) <=>
    ?cmp.
      x64_compare_n 7 (x64_dmem sent) (x64_regs sent RDI) (x64_regs sent RSI) = SOME cmp /\
      (x64_low_reg stop RAX = 0 <=> cmp = XCmpEq)`;;

let X64_U8_INJ = prove
 (`!x y. U8 x = U8 y ==> x = y`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun h ->
    GEN_REWRITE_TAC LAND_CONV [GSYM B8_U8] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM B8_U8] THEN
    AP_TERM_TAC THEN ACCEPT_TAC h));;

let X64_COMPARE_N_EQUAL_NONZERO = prove
 (`!xs m p q.
     ALL (\b. ~(U8 b = 0)) xs /\ x64_bytes_at m q xs ==>
     (x64_compare_n (LENGTH xs) m p q = SOME XCmpEq <=> x64_bytes_at m p xs)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[LENGTH; x64_compare_n; x64_bytes_at];
    REWRITE_TAC[ALL; x64_bytes_at; LENGTH; x64_compare_n; W64_OFFSET_0] THEN
    DISCH_THEN (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)
                  (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `x:byte8` ASSUME_TAC)
      (ISPEC `(m:word64->byte8 option) p` X64_OPTION_CASES) THENL
     [ASM_REWRITE_TAC[distinctness "option"]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `U8 x = U8 h` THENL
     [SUBGOAL_THEN `x:byte8 = h` SUBST_ALL_TAC THENL
       [MATCH_MP_TAC X64_U8_INJ THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[injectivity "option"] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[injectivity "option"] THEN
      EQ_TAC THENL
       [COND_CASES_TAC THEN REWRITE_TAC[distinctness "x64_cmp"];
        DISCH_THEN (CONJUNCTS_THEN2 (fun heq ->
          MP_TAC (ASSUME `~(U8 x = U8 h)`) THEN REWRITE_TAC[heq]) (K ALL_TAC))]]]);;

let X64_JOBS_PREFIX_NONZERO = prove
 (`ALL (\b. ~(U8 b = 0)) x64_jobs_prefix`,
  REWRITE_TAC[x64_jobs_prefix; MAP; ALL; U8_B8; BYTE8_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X64_JOBS_BYTES_COMPARE = prove
 (`!m bias arg.
     x64_jobs_at m bias ==>
     (x64_compare_n 7 m arg (W64 (3764 + bias)) = SOME XCmpEq <=>
      x64_bytes_at m arg x64_jobs_prefix)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `x64_bytes_at m (W64 (3764 + bias)) x64_jobs_prefix` ASSUME_TAC THENL
   [UNDISCH_TAC `x64_jobs_at m bias` THEN
    REWRITE_TAC[x64_jobs_at; x64_jobs_text; x64_jobs_prefix; MAP; x64_bytes_at] THEN
    DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `7 = LENGTH x64_jobs_prefix` SUBST1_TAC THENL
   [REWRITE_TAC[x64_jobs_prefix; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  MATCH_MP_TAC X64_COMPARE_N_EQUAL_NONZERO THEN
  CONJ_TAC THENL [REWRITE_TAC[X64_JOBS_PREFIX_NONZERO]; FIRST_ASSUM ACCEPT_TAC]);;

let X64_COMPARISON_RESULT_IFF = prove
 (`!sent stop arg bias.
     x64_regs sent RDI = arg /\
     x64_regs sent RSI = W64 (3764 + bias) /\
     x64_jobs_at (x64_dmem sent) bias /\
     x64_comparison_result sent stop ==>
     (x64_low_reg stop RAX = 0 <=> x64_bytes_at (x64_dmem sent) arg x64_jobs_prefix)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_comparison_result] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `cmp:x64_cmp` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))) THEN
  MP_TAC (MATCH_MP X64_JOBS_BYTES_COMPARE (ASSUME `x64_jobs_at (x64_dmem sent) bias`)) THEN
  DISCH_THEN (fun h -> REWRITE_TAC[GSYM (SPEC `arg:word64` h)]) THEN
  UNDISCH_TAC `x64_compare_n 7 (x64_dmem sent) (x64_regs sent RDI) (x64_regs sent RSI) = SOME cmp` THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[injectivity "option"]);;

(* ------------------------------------------------------------------------- *)
(* Closedness and axiom self-audit                                           *)
(* ------------------------------------------------------------------------- *)
let x64_numeric_main_loops_theorems =
 [ "X64_DEC64_KEEPS_CARRY", X64_DEC64_KEEPS_CARRY;
   "X64_LOOP_STEP_MONO", X64_LOOP_STEP_MONO;
   "X64_LOOP_STEP_LIFT_PLT", X64_LOOP_STEP_LIFT_PLT;
   "X64_LOOP_TERMINATES_LIFT_PLT", X64_LOOP_TERMINATES_LIFT_PLT;
   "X64_LEN_UPDATE_TEXT", X64_LEN_UPDATE_TEXT;
   "X64_ELF_EMBEDDED_UPDATE_TEXT", X64_ELF_EMBEDDED_UPDATE_TEXT;
   "X64_UPDATE_SLICES", X64_UPDATE_SLICES;
   "X64_DECODE_HIGH_NEXT", X64_DECODE_HIGH_NEXT;
   "X64_DECODE_LOW_NEXT", X64_DECODE_LOW_NEXT;
   "X64_DECODE_DEC_COUNT", X64_DECODE_DEC_COUNT;
   "X64_JUMP_DONE_TARGET", X64_JUMP_DONE_TARGET;
   "X64_DECODE_JUMP_DONE", X64_DECODE_JUMP_DONE;
   "X64_MAIN_ADVANCE_UPDATE", X64_MAIN_ADVANCE_UPDATE;
   "X64_TEST_STEP_MONO", X64_TEST_STEP_MONO;
   "X64_TEST_STEP_LIFT_LOOP", X64_TEST_STEP_LIFT_LOOP;
   "X64_TEST_TERMINATES_LIFT_LOOP", X64_TEST_TERMINATES_LIFT_LOOP;
   "X64_ARGV_STEP_MONO", X64_ARGV_STEP_MONO;
   "X64_ARGV_STEP_LIFT_TEST", X64_ARGV_STEP_LIFT_TEST;
   "X64_ARGV_TERMINATES_LIFT_TEST", X64_ARGV_TERMINATES_LIFT_TEST;
   "X64_TESTED32_NE", X64_TESTED32_NE;
   "X64_DEC32_KEEPS_CARRY", X64_DEC32_KEEPS_CARRY;
   "X64_DECODE_TEST_EAX", X64_DECODE_TEST_EAX;
   "X64_DECODE_DEC_EBP", X64_DECODE_DEC_EBP;
   "X64_TEST32_STEP", X64_TEST32_STEP;
   "X64_DEC_EBP_STEP", X64_DEC_EBP_STEP;
   "X64_U8_INJ", X64_U8_INJ;
   "X64_COMPARE_N_EQUAL_NONZERO", X64_COMPARE_N_EQUAL_NONZERO;
   "X64_JOBS_PREFIX_NONZERO", X64_JOBS_PREFIX_NONZERO;
   "X64_JOBS_BYTES_COMPARE", X64_JOBS_BYTES_COMPARE;
   "X64_COMPARISON_RESULT_IFF", X64_COMPARISON_RESULT_IFF ];;

let () =
  List.iter
    (fun (name, th) ->
      if hyp th <> [] || frees (concl th) <> [] then
        failwith ("Non-closed X64 numeric main loops theorem: " ^ name);
      Printf.printf "[X64 NUMERIC MAIN LOOPS VERIFIED] %s\n%!" name)
    x64_numeric_main_loops_theorems;
  if List.length (axioms ()) <> 3 then
    failwith "Unexpected HOL Light axiom count in x64_numeric_main_loops";;
