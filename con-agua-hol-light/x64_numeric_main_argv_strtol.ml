(* ========================================================================= *)
(* x64_numeric_main_argv_strtol.ml: Faithful HOL Light port of               *)
(* `X64MainArgvBranch.v`, `X64MainArgvReturn.v`, `X64MainStrtol.v`,          *)
(* `X64MainOpen.v`, and `X64MainStrtolReturn.v` over genuine fixed-width     *)
(* `word64`/`byte8` and the concrete label-free x86-64 byte machine.         *)
(*                                                                           *)
(* Proves the complete concrete CLI argument parsing and `open@PLT` dispatch *)
(* in `main` from `strncmp` return through both the 2-arg path and the       *)
(* 3-arg `--jobs=N` + `strtol` path:                                         *)
(*   - Part 1 (`X64MainArgvBranch.v`): 25-byte `optionText` at               *)
(*     `1498311 + bias` (ELF file offset `1494215`), `X64_MAIN_ARGV_BRANCH`  *)
(*     (3 steps -> `1498353` when `strncmp != 0`, `1498317` when `= 0`),     *)
(*     and `X64_MAIN_PARSE_REQUEST` (5 steps -> `strtol@PLT` at `2633296`    *)
(*     with `RDI = arg + 7`, `RSI = 0`, `RDX = 10`, ret `1498336 + bias`).   *)
(*   - Part 2 (`X64MainArgvReturn.v`): generic callee-return frame           *)
(*     `x64_ret_frame` / `x64_compare_frame`, `X64_POPPED_RET`, and          *)
(*     `X64_MAIN_ARGV_SUCCESSORS` linking `strncmp` pre-`RET` to both        *)
(*     the 2-arg continuation and the `strtol@PLT` request.                  *)
(*   - Part 3 (`X64MainStrtol.v` & `X64MainOpen.v`): 42-byte `pathText` at   *)
(*     `1498336 + bias` (ELF file offset `1494240`), `X64_MAIN_JOB_BRANCH`   *)
(*     (signed 32-bit `<= 0` check -> `1499596` vs `1498347`),               *)
(*     `X64_MAIN_SHIFT_ARGS` (`R14 += 8`, `DEC EBP`), `X64_MAIN_COUNT_BRANCH`*)
(*     (`CMP EBP, 2` -> `1499077` vs `1498362`), and `X64_MAIN_OPEN_CALL`    *)
(*     (5 steps -> `open@PLT` at `2633312` with `RDI = path`, `RSI = 0`,     *)
(*     `RAX = 0`, `R12 = path`, `RBX = jobs`, ret `1498378 + bias`).         *)
(*   - Part 4 (`X64MainStrtolReturn.v`): full CLI routing capstones          *)
(*     `X64_MAIN_ROUTE_WITHOUT_OPTION` (2-arg path: `argc <> 2 -> usage`,    *)
(*     `argc = 2 -> open(argv[1], 0)`) and `X64_MAIN_ROUTE_WITH_OPTION`      *)
(*     (3-arg `--jobs=N` path: `strtol <= 0 -> bad jobs`, `argc <> 3 ->      *)
(*     usage`, `argc = 3 -> open(argv[2], 0)` with `RBX = jobs`).            *)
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
open X64_numeric_main_loops;;

let step_eval_s = X64_numeric_output_tagged.step_eval_t;;
let tail_decode_eval_s = X64_numeric_output_tagged.tail_decode_eval_t;;
let extra_eval_s = X64_numeric_output_tagged.extra_eval_t;;
let unsigned_le_conv_s = X64_numeric_output_tagged.unsigned_le_conv_t;;

(* ------------------------------------------------------------------------- *)
(* Helper: arithmetic & lifting lemmas for `x64_test_step` / `x64_argv_step` *)
(* ------------------------------------------------------------------------- *)
let X64_TEST_STEP_LIFT_OUTPUT = prove
 (`!P s. x64_output_step P s ==> x64_test_step P s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC X64_TEST_STEP_LIFT_LOOP THEN
  MATCH_MP_TAC X64_LOOP_STEP_LIFT_PLT THEN MATCH_MP_TAC X64_PLT_STEP_LIFT_OUTPUT THEN
  FIRST_ASSUM ACCEPT_TAC);;

let X64_ARGV_STEP_LIFT_OUTPUT = prove
 (`!P s. x64_output_step P s ==> x64_argv_step P s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC X64_ARGV_STEP_LIFT_TEST THEN
  MATCH_MP_TAC X64_TEST_STEP_LIFT_OUTPUT THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_W64_ADD_SUB_8 = prove
 (`!w. w64_sub (w64_add w (W64 8)) (W64 8) = w`,
  GEN_TAC THEN REWRITE_TAC[w64_add; w64_sub; W64_EQ_IFF; U64_W64] THEN
  SUBGOAL_THEN `8 MOD WORD64_MOD = 8` SUBST1_TAC THENL
   [REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `U64 w < WORD64_MOD` ASSUME_TAC THENL [REWRITE_TAC[U64_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `8 < WORD64_MOD` ASSUME_TAC THENL
   [REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[MOD_ADD_MOD_L] THEN
  SUBGOAL_THEN `(U64 w + 8) + (WORD64_MOD - 8) = U64 w + WORD64_MOD` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM ADD_ASSOC] THEN AP_TERM_TAC THEN
    ONCE_REWRITE_TAC[ADD_SYM] THEN MATCH_MP_TAC SUB_ADD THEN
    MATCH_MP_TAC LT_IMP_LE THEN FIRST_ASSUM ACCEPT_TAC;
    ONCE_REWRITE_TAC[ADD_SYM] THEN REWRITE_TAC[MOD_ADD_SELF_L] THEN
    ASM_SIMP_TAC[MOD_LT]]);;

let X64_W64_SUB_ADD_8 = prove
 (`!w. w64_add (w64_sub w (W64 8)) (W64 8) = w`,
  GEN_TAC THEN REWRITE_TAC[w64_add; w64_sub; W64_EQ_IFF; U64_W64] THEN
  SUBGOAL_THEN `8 MOD WORD64_MOD = 8` SUBST1_TAC THENL
   [REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `U64 w < WORD64_MOD` ASSUME_TAC THENL [REWRITE_TAC[U64_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `8 < WORD64_MOD` ASSUME_TAC THENL
   [REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[MOD_ADD_MOD_L] THEN
  SUBGOAL_THEN `(U64 w + (WORD64_MOD - 8)) + 8 = U64 w + WORD64_MOD` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM ADD_ASSOC] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC SUB_ADD THEN MATCH_MP_TAC LT_IMP_LE THEN FIRST_ASSUM ACCEPT_TAC;
    ONCE_REWRITE_TAC[ADD_SYM] THEN REWRITE_TAC[MOD_ADD_SELF_L] THEN
    ASM_SIMP_TAC[MOD_LT]]);;

let X64_W64_ADD_OFFSET_L = prove
 (`!w k. k < WORD64_MOD ==> w64_add (W64 k) w = w64_offset w k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[w64_add; w64_offset; W64_EQ_IFF; U64_W64] THEN
  ASM_SIMP_TAC[MOD_LT] THEN AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_ACCEPT_TAC ADD_SYM);;

let X64_W64_ADD_OFFSET_R = prove
 (`!w k. k < WORD64_MOD ==> w64_add w (W64 k) = w64_offset w k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[w64_add; w64_offset; W64_EQ_IFF; U64_W64] THEN
  ASM_SIMP_TAC[MOD_LT]);;

let X64_LOAD8_EXT = prove
 (`!m1 m2 p.
     (!i. i < 8 ==> m1 (w64_offset p i) = m2 (w64_offset p i)) ==>
     x64_load 8 m1 p = x64_load 8 m2 p`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC X64_LOAD_EXT THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Part 1: `X64MainArgvBranch.v` — 25-byte `optionText` & `strtol` Request   *)
(* ------------------------------------------------------------------------- *)
let x64_reset_jobs     = new_definition `x64_reset_jobs     : byte8 list = MAP B8 [49; 219]`;;
let x64_test_result    = new_definition `x64_test_result    : byte8 list = MAP B8 [133; 192]`;;
let x64_jump_different = new_definition `x64_jump_different : byte8 list = MAP B8 [117; 36]`;;
let x64_skip_prefix    = new_definition `x64_skip_prefix    : byte8 list = MAP B8 [73; 131; 199; 7]`;;
let x64_pass_digits    = new_definition `x64_pass_digits    : byte8 list = MAP B8 [76; 137; 255]`;;
let x64_null_end       = new_definition `x64_null_end       : byte8 list = MAP B8 [49; 246]`;;
let x64_decimal_base   = new_definition `x64_decimal_base   : byte8 list = MAP B8 [186; 10; 0; 0; 0]`;;
let x64_parse_call     = new_definition `x64_parse_call     : byte8 list = MAP B8 [232; 112; 81; 17; 0]`;;

let x64_option_text = new_definition
 `x64_option_text : byte8 list =
    APPEND x64_reset_jobs
      (APPEND x64_test_result
        (APPEND x64_jump_different
          (APPEND x64_skip_prefix
            (APPEND x64_pass_digits
              (APPEND x64_null_end
                (APPEND x64_decimal_base x64_parse_call))))))`;;

let x64_option_at = new_definition
 `x64_option_at (m:word64->byte8 option) (bias:num) <=>
    x64_bytes_at m (W64 (1498311 + bias)) x64_option_text`;;

let x64_cleared_jobs = new_definition
 `x64_cleared_jobs (d:x64_data) (af:bool) : x64_data = x64_narrow_result d RBX 0 af`;;

let x64_decided_argv = new_definition
 `x64_decided_argv (d:x64_data) (af1:bool) (af2:bool) : x64_data =
    x64_tested32 (x64_cleared_jobs d af1) RAX af2`;;

let x64_digits_data = new_definition
 `x64_digits_data (d:x64_data) : x64_data =
    let x = W64 7 in
    let y = x64_regs d R15 in
    let v = w64_add y x in
    x64_set_reg (x64_set_flags d (x64_add_flags x y v)) R15 v`;;

let x64_parse_args = new_definition
 `x64_parse_args (d:x64_data) (af:bool) : x64_data =
    let p = x64_digits_data d in
    let q = x64_set_reg p RDI (x64_regs p R15) in
    x64_set_reg (x64_narrow_result q RSI 0 af) RDX (W64 10)`;;

let x64_parse_call_state = new_definition
 `x64_parse_call_state (bias:num) (d:x64_data) (af:bool) : x64_data =
    x64_call_state (x64_parse_args d af) (W64 (1498336 + bias))`;;

let X64_LEN_OPTION_TEXT = prove
 (`LENGTH x64_option_text = 25`,
  REWRITE_TAC[x64_option_text; x64_reset_jobs; x64_test_result; x64_jump_different;
              x64_skip_prefix; x64_pass_digits; x64_null_end; x64_decimal_base;
              x64_parse_call; LENGTH_APPEND; LENGTH_MAP; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X64_ELF_EMBEDDED_OPTION_TEXT = prove
 (`!f bias value old.
     elf_file_at f 1494215 x64_option_text /\
     2642696 + bias < WORD64_MOD ==>
     x64_option_at (elf_install_image f bias elf_checker_relocations value old) bias`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x64_option_at] THEN
  SUBGOAL_THEN `W64 (1498311 + bias) = W64 ((1494215 + 4096) + bias)` SUBST1_TAC THENL
   [AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC X64_ELF_EMBEDDED_EXEC_SLICE THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[X64_LEN_OPTION_TEXT] THEN CONV_TAC NUM_REDUCE_CONV]);;

let X64_OPTION_SLICES = prove
 (`!m bias.
     x64_option_at m bias ==>
     x64_bytes_at m (W64 (1498311 + bias)) x64_reset_jobs /\
     x64_bytes_at m (W64 (1498313 + bias)) x64_test_result /\
     x64_bytes_at m (W64 (1498315 + bias)) x64_jump_different /\
     x64_bytes_at m (W64 (1498317 + bias)) x64_skip_prefix /\
     x64_bytes_at m (W64 (1498321 + bias)) x64_pass_digits /\
     x64_bytes_at m (W64 (1498324 + bias)) x64_null_end /\
     x64_bytes_at m (W64 (1498326 + bias)) x64_decimal_base /\
     x64_bytes_at m (W64 (1498331 + bias)) x64_parse_call`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_option_at; x64_option_text; X64_BYTES_AT_APPEND; X64_W64_SITE_OFFSET] THEN
  REWRITE_TAC[x64_reset_jobs; x64_test_result; x64_jump_different; x64_skip_prefix;
              x64_pass_digits; x64_null_end; x64_decimal_base; LENGTH_MAP; LENGTH] THEN
  CONV_TAC (LAND_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM x64_reset_jobs; GSYM x64_test_result; GSYM x64_jump_different;
              GSYM x64_skip_prefix; GSYM x64_pass_digits; GSYM x64_null_end;
              GSYM x64_decimal_base] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* Concrete decoders for `optionText` *)
let X64_DECODE_NUM_RESET_JOBS_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_reset_jobs tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_reset_jobs] THEN tail_decode_eval_s);;

let X64_DECODE_EXTRA_RESET_JOBS = prove
 (`!tail. x64_decode_extra (APPEND x64_reset_jobs tail) = SOME (XZero32 RBX, 2)`,
  GEN_TAC THEN REWRITE_TAC[x64_reset_jobs] THEN extra_eval_s);;

let X64_JUMP_DIFFERENT_TARGET = prove
 (`!p tail.
     x64_numeric_target p (APPEND x64_jump_different tail) =
     w64_add (w64_offset p 2) (W64 36)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_jump_different; MAP; APPEND; x64_numeric_target;
              U8_B8; BYTE8_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[x64_displacement_target; x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_s) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let X64_DECODE_JUMP_DIFFERENT = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_jump_different tail) = SOME (XJumpIf CNE [], 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_jump_different; MAP; APPEND] THEN
  step_eval_s [x64_decode_at] THEN
  step_eval_s [x64_relative_cond; x64_decode_cond; x64_relative] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv) THEN REWRITE_TAC[] THEN
  REWRITE_TAC[x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_s) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 117) (CONS (B8 36) tail)) =
     w64_add (w64_offset p 2) (W64 36)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_jump_different; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_JUMP_DIFFERENT_TARGET));
    REWRITE_TAC[]]);;

let X64_DECODE_SKIP_PREFIX = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_skip_prefix tail) =
     SOME (XBin XAdd (XReg R15) (XImm (W64 7)), 4)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_skip_prefix] THEN tail_decode_eval_s);;

let X64_DECODE_PASS_DIGITS = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_pass_digits tail) =
     SOME (XMov64 (XReg RDI) (XRM (XReg R15)), 3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_pass_digits] THEN tail_decode_eval_s);;

let X64_DECODE_NUM_NULL_END_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_null_end tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_null_end] THEN tail_decode_eval_s);;

let X64_DECODE_EXTRA_NULL_END = prove
 (`!tail. x64_decode_extra (APPEND x64_null_end tail) = SOME (XZero32 RSI, 2)`,
  GEN_TAC THEN REWRITE_TAC[x64_null_end] THEN extra_eval_s);;

let X64_DECODE_NUM_DECIMAL_BASE_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_decimal_base tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_decimal_base] THEN tail_decode_eval_s);;

let X64_DECODE_EXTRA_DECIMAL_BASE = prove
 (`!tail. x64_decode_extra (APPEND x64_decimal_base tail) = SOME (XImm32 RDX 10, 5)`,
  GEN_TAC THEN REWRITE_TAC[x64_decimal_base] THEN extra_eval_s);;

let X64_PARSE_CALL_TARGET = prove
 (`!p tail.
     x64_numeric_target p (APPEND x64_parse_call tail) =
     w64_add (w64_offset p 5) (W64 1134960)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_parse_call; MAP; APPEND; x64_numeric_target;
              U8_B8; BYTE8_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[x64_displacement_target; x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_s) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let X64_DECODE_PARSE_CALL = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_parse_call tail) = SOME (XCall [], 5)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_parse_call; MAP; APPEND] THEN
  step_eval_s [x64_decode_at] THEN
  step_eval_s [x64_relative] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv) THEN REWRITE_TAC[] THEN
  REWRITE_TAC[x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_s) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 232) (CONS (B8 112) (CONS (B8 81) (CONS (B8 17) (CONS (B8 0) tail))))) =
     w64_add (w64_offset p 5) (W64 1134960)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_parse_call; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_PARSE_CALL_TARGET));
    REWRITE_TAC[]]);;

(* 3-step post-`strncmp` branch: `1498311 + bias` -> `1498353` (if EAX<>0) or `1498317` (if EAX=0) *)
let X64_MAIN_ARGV_RESULT_BRANCH = prove
 (`!bias d Q.
     x64_option_at (x64_dmem d) bias /\
     (!af1 af2.
        Q (MK_x64_state (x64_decided_argv d af1 af2)
             (W64 ((if ~(x64_low_reg d RAX = 0) then 1498353 else 1498317) + bias)))) ==>
     x64_terminates x64_test_step Q (MK_x64_state d (W64 (1498311 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC (MATCH_MP X64_OPTION_SLICES (ASSUME `x64_option_at (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* Step 1: XOR EBX, EBX *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_TEST_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_TEST_STEP_LIFT_OUTPUT THEN
  SUBGOAL_THEN `?r1. x64_current_bytes (x64_dmem d) (W64 (1498311 + bias)) 15 = APPEND x64_reset_jobs r1`
    (X_CHOOSE_THEN `r1:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[x64_reset_jobs; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_RESET_JOBS_NONE; X64_DECODE_EXTRA_RESET_JOBS;
                  x64_run_extra_all; X64_W64_SITE_OFFSET; GSYM x64_cleared_jobs] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  X_GEN_TAC `af1:bool` THEN
  (* Step 2: TEST EAX, EAX *)
  MATCH_MP_TAC X64_TEST32_STEP THEN
  MAP_EVERY EXISTS_TAC [`B8 192`; `RAX`] THEN
  REPEAT CONJ_TAC THENL
   [ACCEPT_TAC X64_DECODE_TEST_EAX;
    REWRITE_TAC[x64_cleared_jobs; x64_narrow_result; X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN
    MP_TAC (ASSUME `x64_bytes_at (x64_dmem d) (W64 (1498313 + bias)) x64_test_result`) THEN
    REWRITE_TAC[x64_test_result; MAP];
    ALL_TAC] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  X_GEN_TAC `af2:bool` THEN
  REWRITE_TAC[GSYM x64_decided_argv] THEN
  (* Step 3: JNE +36 -> 1498353 or 1498317 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_TEST_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_TEST_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r3. x64_current_bytes (x64_dmem (x64_decided_argv d af1 af2)) (W64 (1498315 + bias)) 15 =
                     APPEND x64_jump_different r3`
    (X_CHOOSE_THEN `r3:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [REWRITE_TAC[x64_decided_argv; x64_tested32; x64_cleared_jobs; x64_narrow_result;
                  X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_jump_different; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_JUMP_DIFFERENT; X64_JUMP_DIFFERENT_TARGET; x64_interp_all;
                  X64_W64_SITE_OFFSET; W64_ADD_W64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  SUBGOAL_THEN `1498315 + 2 = 1498317` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `(1498317 + bias) + 36 = 1498353 + bias` SUBST1_TAC THENL
   [SUBGOAL_THEN `(1498317 + bias) + 36 = (1498317 + 36) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_test_cond CNE (x64_stat (x64_decided_argv d af1 af2)) <=> ~(x64_low_reg d RAX = 0)`
    SUBST1_TAC THENL
   [REWRITE_TAC[x64_decided_argv; X64_TESTED32_NE; x64_low_reg; x64_cleared_jobs; x64_narrow_result;
                X64_REGS_SET_REG; X64_REGS_SET_FLAGS; distinctness "reg16"];
    ALL_TAC] THEN
  COND_CASES_TAC THEN MATCH_MP_TAC X64_TERMINATES_BASE THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`af1:bool`; `af2:bool`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC);;

(* 5-step `--jobs=` parse request: `1498317 + bias` -> `2633296 + bias` (`strtol@PLT`) *)
let X64_MAIN_PARSE_REQUEST = prove
 (`!bias d slotOld Q.
     x64_option_at (x64_dmem d) bias /\
     x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME slotOld /\
     (!af. Q (MK_x64_state (x64_parse_call_state bias d af) (W64 (2633296 + bias)))) ==>
     x64_terminates x64_test_step Q (MK_x64_state d (W64 (1498317 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (MATCH_MP X64_OPTION_SLICES (ASSUME `x64_option_at (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* Step 1: ADD R15, 7 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_TEST_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_TEST_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r1. x64_current_bytes (x64_dmem d) (W64 (1498317 + bias)) 15 = APPEND x64_skip_prefix r1`
    (X_CHOOSE_THEN `r1:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[x64_skip_prefix; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_SKIP_PREFIX; x64_interp_all; x64_read_op_all;
                  X64_READ_REG64; X64_WRITE_REG64; X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN
    `x64_set_reg (x64_set_flags d (x64_add_flags (W64 7) (x64_regs d R15) (w64_add (x64_regs d R15) (W64 7))))
       R15 (w64_add (x64_regs d R15) (W64 7)) = x64_digits_data d` SUBST1_TAC THENL
   [REWRITE_TAC[x64_digits_data; LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN REFL_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `dp = x64_digits_data d` THEN
  (* Step 2: MOV RDI, R15 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_TEST_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_TEST_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  MATCH_MP_TAC X64_NUMERIC_MOVE_STEP THEN
  MAP_EVERY EXISTS_TAC [`x64_pass_digits`; `RDI`; `R15`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[X64_DECODE_PASS_DIGITS];
    EXPAND_TAC "dp" THEN REWRITE_TAC[x64_digits_data; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[x64_pass_digits; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[X64_W64_SITE_OFFSET] THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  ABBREV_TAC `dq = x64_set_reg dp RDI (x64_regs dp R15)` THEN
  (* Step 3: XOR ESI, ESI *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_TEST_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_TEST_STEP_LIFT_OUTPUT THEN
  SUBGOAL_THEN `?r3. x64_current_bytes (x64_dmem dq) (W64 (1498324 + bias)) 15 = APPEND x64_null_end r3`
    (X_CHOOSE_THEN `r3:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "dq" THEN EXPAND_TAC "dp" THEN REWRITE_TAC[x64_digits_data; LET_DEF; LET_END_DEF] THEN
      CONV_TAC (REDEPTH_CONV BETA_CONV) THEN REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_null_end; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_NULL_END_NONE; X64_DECODE_EXTRA_NULL_END;
                  x64_run_extra_all; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  X_GEN_TAC `af:bool` THEN
  ABBREV_TAC `dz = x64_narrow_result dq RSI 0 af` THEN
  (* Step 4: MOV EDX, 10 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_TEST_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_TEST_STEP_LIFT_OUTPUT THEN
  SUBGOAL_THEN `?r4. x64_current_bytes (x64_dmem dz) (W64 (1498326 + bias)) 15 = APPEND x64_decimal_base r4`
    (X_CHOOSE_THEN `r4:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "dz" THEN EXPAND_TAC "dq" THEN EXPAND_TAC "dp" THEN
      REWRITE_TAC[x64_narrow_result; x64_digits_data; LET_DEF; LET_END_DEF] THEN
      CONV_TAC (REDEPTH_CONV BETA_CONV) THEN REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_decimal_base; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_DECIMAL_BASE_NONE; X64_DECODE_EXTRA_DECIMAL_BASE;
                  x64_run_extra_all; x64_lo32; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `x64_set_reg dz RDX (W64 10) = x64_parse_args d af` SUBST1_TAC THENL
   [EXPAND_TAC "dz" THEN EXPAND_TAC "dq" THEN EXPAND_TAC "dp" THEN
    REWRITE_TAC[x64_parse_args; LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN REFL_TAC;
    ALL_TAC] THEN
  (* Step 5: CALL strtol@PLT -> 2633296 + bias *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_TEST_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_TEST_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r5. x64_current_bytes (x64_dmem (x64_parse_args d af)) (W64 (1498331 + bias)) 15 =
                     APPEND x64_parse_call r5`
    (X_CHOOSE_THEN `r5:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [REWRITE_TAC[x64_parse_args; x64_narrow_result; x64_digits_data; LET_DEF; LET_END_DEF] THEN
      CONV_TAC (REDEPTH_CONV BETA_CONV) THEN REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_parse_call; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_PARSE_CALL; X64_PARSE_CALL_TARGET; x64_interp_all;
                  x64_write_mem_all; X64_W64_SITE_OFFSET; W64_ADD_W64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  SUBGOAL_THEN `1498331 + 5 = 1498336` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `(1498336 + bias) + 1134960 = 2633296 + bias` SUBST1_TAC THENL
   [SUBGOAL_THEN `(1498336 + bias) + 1134960 = (1498336 + 1134960) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[X64_DMEM_SET_REG] THEN
  SUBGOAL_THEN
    `x64_load 8 (x64_dmem (x64_parse_args d af)) (w64_sub (x64_regs (x64_parse_args d af) RSP) (W64 8)) =
     SOME slotOld` SUBST1_TAC THENL
   [REWRITE_TAC[x64_parse_args; x64_narrow_result; x64_digits_data; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS; X64_REGS_SET_REG; X64_REGS_SET_FLAGS;
                distinctness "reg16"] THEN
    REWRITE_TAC[GSYM x64_call_sp] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[GSYM x64_call_sp] THEN REWRITE_TAC[GSYM x64_call_state] THEN
  REWRITE_TAC[GSYM x64_parse_call_state] THEN
  MATCH_MP_TAC X64_TERMINATES_BASE THEN
  FIRST_X_ASSUM (fun h -> ACCEPT_TAC (SPEC `af:bool` h)));;

(* ------------------------------------------------------------------------- *)
(* Part 2: `X64MainArgvReturn.v` — Generic Callee Return Frame & Successors  *)
(* ------------------------------------------------------------------------- *)
let x64_ret_frame = new_definition
 `x64_ret_frame (bias:num) (sent:x64_data) (stop:x64_data) (p:word64) <=>
    x64_bytes_at (x64_dmem stop) p x64_out_return_accept /\
    x64_regs stop RSP = x64_regs sent RSP /\
    (!i. i < 8 ==> x64_dmem stop (w64_offset (x64_regs sent RSP) i) =
                   x64_dmem sent (w64_offset (x64_regs sent RSP) i)) /\
    (!a pos. a < 2642696 /\ pos < 2642696 ==>
       x64_dmem stop (W64 (a + bias)) = x64_dmem sent (W64 (a + bias)))`;;

let x64_compare_frame = new_definition
 `x64_compare_frame (bias:num) (sent:x64_data) (stop:x64_data) (p:word64) <=>
    x64_ret_frame bias sent stop p /\
    x64_regs stop RBP = x64_regs sent RBP /\
    x64_regs stop R14 = x64_regs sent R14 /\
    x64_regs stop R15 = x64_regs sent R15`;;

let X64_POPPED_RET = prove
 (`!bias sent stop p target Q.
     x64_load 8 (x64_dmem sent) (x64_regs sent RSP) = SOME (U64 target) /\
     x64_ret_frame bias sent stop p /\
     (x64_call_sp (x64_ret_data stop) = x64_regs sent RSP /\
      x64_load 8 (x64_dmem stop) (x64_regs sent RSP) = SOME (U64 target) ==>
      Q (MK_x64_state (x64_ret_data stop) target)) ==>
     x64_terminates x64_test_step Q (MK_x64_state stop p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_ret_frame] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) (fun hq ->
      SUBGOAL_THEN `x64_load 8 (x64_dmem stop) (x64_regs sent RSP) = SOME (U64 target)` ASSUME_TAC THENL
       [TRANS_TAC EQ_TRANS `x64_load 8 (x64_dmem sent) (x64_regs sent RSP)` THEN CONJ_TAC THENL
         [MATCH_MP_TAC X64_LOAD8_EXT THEN FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
       [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_TEST_STEP_MONO; ALL_TAC] THEN
      MATCH_MP_TAC X64_TEST_STEP_LIFT_OUTPUT THEN
      MATCH_MP_TAC (SPECL [`p:word64`; `stop:x64_data`; `target:word64`;
                           `x64_terminates x64_test_step Q`] X64_OUTPUT_RET_STEP) THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC X64_TERMINATES_BASE THEN MATCH_MP_TAC hq THEN CONJ_TAC THENL
         [REWRITE_TAC[x64_call_sp; x64_ret_data; X64_REGS_SET_REG; X64_W64_ADD_SUB_8] THEN
          FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC]])))) ;;

let X64_RET_FRAME_PRESERVES_BELOW = prove
 (`!bias sent stop p a xs.
     x64_ret_frame bias sent stop p /\
     x64_bytes_at (x64_dmem sent) (W64 (a + bias)) xs /\
     a + LENGTH xs <= 2642696 ==>
     x64_bytes_at (x64_dmem stop) (W64 (a + bias)) xs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_ret_frame] THEN
  DISCH_THEN (CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC)))
    MP_TAC) THEN
  POP_ASSUM (fun himg ->
    SPEC_TAC (`a:num`, `a:num`) THEN SPEC_TAC (`xs:byte8 list`, `xs:byte8 list`) THEN
    LIST_INDUCT_TAC THEN X_GEN_TAC `a:num` THEN REWRITE_TAC[x64_bytes_at; LENGTH] THEN
    DISCH_THEN (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) ASSUME_TAC) THEN
    SUBGOAL_THEN `a < 2642696` ASSUME_TAC THENL
     [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `a + LENGTH (t:byte8 list)` THEN CONJ_TAC THENL
       [REWRITE_TAC[LE_ADD];
        MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `a + SUC (LENGTH (t:byte8 list))` THEN CONJ_TAC THENL
         [REWRITE_TAC[ADD_CLAUSES; LT_SUC_LE; LE_REFL]; FIRST_ASSUM ACCEPT_TAC]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `x64_dmem stop (W64 (a + bias)) = x64_dmem sent (W64 (a + bias))` SUBST1_TAC THENL
       [MATCH_MP_TAC (SPECL [`a:num`; `0`] himg) THEN
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];
        FIRST_ASSUM ACCEPT_TAC];
      SUBGOAL_THEN `w64_add (W64 (a + bias)) (W64 1) = W64 ((a + 1) + bias)` SUBST1_TAC THENL
       [REWRITE_TAC[W64_ADD_W64] THEN AP_TERM_TAC THEN W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
        FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
         [UNDISCH_TAC `x64_bytes_at (x64_dmem sent) (w64_add (W64 (a + bias)) (W64 1)) t` THEN
          SUBGOAL_THEN `w64_add (W64 (a + bias)) (W64 1) = W64 ((a + 1) + bias)` SUBST1_TAC THENL
           [REWRITE_TAC[W64_ADD_W64] THEN AP_TERM_TAC THEN W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
            DISCH_THEN ACCEPT_TAC];
          SUBGOAL_THEN `(a + 1) + LENGTH (t:byte8 list) = a + SUC (LENGTH t)` SUBST1_TAC THENL
           [REWRITE_TAC[ADD1; GSYM ADD_ASSOC] THEN AP_TERM_TAC THEN MATCH_ACCEPT_TAC ADD_SYM;
            FIRST_ASSUM ACCEPT_TAC]]]]));;

(* ------------------------------------------------------------------------- *)
(* Part 3: `X64MainStrtol.v` & `X64MainOpen.v` — 42-byte `pathText`          *)
(* ------------------------------------------------------------------------- *)
let x64_save_jobs   = new_definition `x64_save_jobs   : byte8 list = MAP B8 [72; 137; 195]`;;
let x64_test_jobs   = new_definition `x64_test_jobs   : byte8 list = MAP B8 [133; 219]`;;
let x64_bad_jobs    = new_definition `x64_bad_jobs    : byte8 list = MAP B8 [15; 142; 225; 4; 0; 0]`;;
let x64_advance_arg = new_definition `x64_advance_arg : byte8 list = MAP B8 [73; 131; 198; 8]`;;
let x64_dec_argc    = new_definition `x64_dec_argc    : byte8 list = MAP B8 [255; 205]`;;
let x64_final_count = new_definition `x64_final_count : byte8 list = MAP B8 [131; 253; 2]`;;
let x64_wrong_count = new_definition `x64_wrong_count : byte8 list = MAP B8 [15; 133; 203; 2; 0; 0]`;;
let x64_load_path   = new_definition `x64_load_path   : byte8 list = MAP B8 [77; 139; 102; 8]`;;
let x64_pass_path   = new_definition `x64_pass_path   : byte8 list = MAP B8 [76; 137; 231]`;;
let x64_read_only   = new_definition `x64_read_only   : byte8 list = MAP B8 [49; 246]`;;
let x64_no_vector   = new_definition `x64_no_vector   : byte8 list = MAP B8 [49; 192]`;;
let x64_open_call   = new_definition `x64_open_call   : byte8 list = MAP B8 [232; 86; 81; 17; 0]`;;

let x64_path_text = new_definition
 `x64_path_text : byte8 list =
    APPEND x64_save_jobs
      (APPEND x64_test_jobs
        (APPEND x64_bad_jobs
          (APPEND x64_advance_arg
            (APPEND x64_dec_argc
              (APPEND x64_final_count
                (APPEND x64_wrong_count
                  (APPEND x64_load_path
                    (APPEND x64_pass_path
                      (APPEND x64_read_only
                        (APPEND x64_no_vector x64_open_call))))))))))`;;

let x64_path_at = new_definition
 `x64_path_at (m:word64->byte8 option) (bias:num) <=>
    x64_bytes_at m (W64 (1498336 + bias)) x64_path_text`;;

let x64_job_nonpos = new_definition
 `x64_job_nonpos (w:word64) <=> x64_lo32 (U64 w) = 0 \/ 2147483648 <= x64_lo32 (U64 w)`;;

let x64_job_test = new_definition
 `x64_job_test (d:x64_data) (af:bool) : x64_data =
    x64_tested32 (x64_set_reg d RBX (x64_regs d RAX)) RBX af`;;

let x64_next_arg = new_definition
 `x64_next_arg (d:x64_data) : x64_data =
    let x = W64 8 in
    let y = x64_regs d R14 in
    let v = w64_add y x in
    x64_set_reg (x64_set_flags d (x64_add_flags x y v)) R14 v`;;

let x64_shifted_args = new_definition
 `x64_shifted_args (d:x64_data) (af:bool) : x64_data =
    x64_dec32 (x64_next_arg (x64_job_test d af)) RBP`;;

let x64_counted_args = new_definition
 `x64_counted_args (d:x64_data) : x64_data =
    x64_set_flags d (x64_cmp_flags32 (x64_low_reg d RBP) (x64_lo32 2))`;;

let x64_open_args = new_definition
 `x64_open_args (d:x64_data) (path:word64) (af1:bool) (af2:bool) : x64_data =
    let v = x64_set_reg d R12 path in
    let p = x64_set_reg v RDI (x64_regs v R12) in
    x64_narrow_result (x64_narrow_result p RSI 0 af1) RAX 0 af2`;;

let x64_open_call_state = new_definition
 `x64_open_call_state (bias:num) (d:x64_data) (path:word64) (af1:bool) (af2:bool) : x64_data =
    x64_call_state (x64_open_args d path af1 af2) (W64 (1498378 + bias))`;;

let x64_open_request = new_definition
 `x64_open_request (bias:num) (sp:num) (jobs:word64) (path:word64) (out:x64_data) <=>
    x64_regs out RDI = path /\
    x64_regs out RSI = W64 0 /\
    x64_regs out RAX = W64 0 /\
    x64_regs out R12 = path /\
    x64_regs out RBX = jobs /\
    x64_regs out RSP = W64 sp /\
    x64_load 8 (x64_dmem out) (x64_regs out RSP) = SOME (U64 (W64 (1498378 + bias)))`;;

let X64_LEN_PATH_TEXT = prove
 (`LENGTH x64_path_text = 42`,
  REWRITE_TAC[x64_path_text; x64_save_jobs; x64_test_jobs; x64_bad_jobs; x64_advance_arg;
              x64_dec_argc; x64_final_count; x64_wrong_count; x64_load_path; x64_pass_path;
              x64_read_only; x64_no_vector; x64_open_call; LENGTH_APPEND; LENGTH_MAP; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X64_ELF_EMBEDDED_PATH_TEXT = prove
 (`!f bias value old.
     elf_file_at f 1494240 x64_path_text /\
     2642696 + bias < WORD64_MOD ==>
     x64_path_at (elf_install_image f bias elf_checker_relocations value old) bias`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x64_path_at] THEN
  SUBGOAL_THEN `W64 (1498336 + bias) = W64 ((1494240 + 4096) + bias)` SUBST1_TAC THENL
   [AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC X64_ELF_EMBEDDED_EXEC_SLICE THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[X64_LEN_PATH_TEXT] THEN CONV_TAC NUM_REDUCE_CONV]);;

let X64_PATH_SLICES = prove
 (`!m bias.
     x64_path_at m bias ==>
     x64_bytes_at m (W64 (1498336 + bias)) x64_save_jobs /\
     x64_bytes_at m (W64 (1498339 + bias)) x64_test_jobs /\
     x64_bytes_at m (W64 (1498341 + bias)) x64_bad_jobs /\
     x64_bytes_at m (W64 (1498347 + bias)) x64_advance_arg /\
     x64_bytes_at m (W64 (1498351 + bias)) x64_dec_argc /\
     x64_bytes_at m (W64 (1498353 + bias)) x64_final_count /\
     x64_bytes_at m (W64 (1498356 + bias)) x64_wrong_count /\
     x64_bytes_at m (W64 (1498362 + bias)) x64_load_path /\
     x64_bytes_at m (W64 (1498366 + bias)) x64_pass_path /\
     x64_bytes_at m (W64 (1498369 + bias)) x64_read_only /\
     x64_bytes_at m (W64 (1498371 + bias)) x64_no_vector /\
     x64_bytes_at m (W64 (1498373 + bias)) x64_open_call`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_path_at; x64_path_text; X64_BYTES_AT_APPEND; X64_W64_SITE_OFFSET] THEN
  REWRITE_TAC[x64_save_jobs; x64_test_jobs; x64_bad_jobs; x64_advance_arg;
              x64_dec_argc; x64_final_count; x64_wrong_count; x64_load_path;
              x64_pass_path; x64_read_only; x64_no_vector; LENGTH_MAP; LENGTH] THEN
  CONV_TAC (LAND_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM x64_save_jobs; GSYM x64_test_jobs; GSYM x64_bad_jobs; GSYM x64_advance_arg;
              GSYM x64_dec_argc; GSYM x64_final_count; GSYM x64_wrong_count; GSYM x64_load_path;
              GSYM x64_pass_path; GSYM x64_read_only; GSYM x64_no_vector] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* Concrete decoders for `pathText` *)
let X64_DECODE_SAVE_JOBS = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_save_jobs tail) =
     SOME (XMov64 (XReg RBX) (XRM (XReg RAX)), 3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_save_jobs] THEN tail_decode_eval_s);;

let X64_DECODE_TEST_EBX = prove
 (`!tail. x64_decode_test32 (APPEND [B8 133; B8 219] tail) = SOME RBX`,
  GEN_TAC THEN REWRITE_TAC[APPEND; x64_decode_test32] THEN
  step_eval_s [x64_decode_rm; x64_rex_field; x64_middle_field; x64_reg_of] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv) THEN REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let X64_BAD_JOBS_TARGET = prove
 (`!p tail.
     x64_numeric_target p (APPEND x64_bad_jobs tail) =
     w64_add (w64_offset p 6) (W64 1249)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_bad_jobs; MAP; APPEND; x64_numeric_target;
              U8_B8; BYTE8_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[x64_displacement_target; x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_s) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let X64_DECODE_BAD_JOBS = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_bad_jobs tail) = SOME (XJumpIf CLE [], 6)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_bad_jobs; MAP; APPEND] THEN
  step_eval_s [x64_decode_at] THEN
  step_eval_s [x64_relative_cond; x64_decode_cond; x64_relative] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv) THEN REWRITE_TAC[] THEN
  REWRITE_TAC[x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_s) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 15) (CONS (B8 142) (CONS (B8 225) (CONS (B8 4) (CONS (B8 0) (CONS (B8 0) tail)))))) =
     w64_add (w64_offset p 6) (W64 1249)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_bad_jobs; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_BAD_JOBS_TARGET));
    REWRITE_TAC[]]);;

let X64_DECODE_ADVANCE_ARG = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_advance_arg tail) =
     SOME (XBin XAdd (XReg R14) (XImm (W64 8)), 4)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_advance_arg] THEN tail_decode_eval_s);;

let X64_DECODE_NUM_FINAL_COUNT_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_final_count tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_final_count] THEN tail_decode_eval_s);;

let X64_DECODE_EXTRA_FINAL_COUNT = prove
 (`!tail. x64_decode_extra (APPEND x64_final_count tail) = SOME (XCmp32 RBP (W64 2), 3)`,
  GEN_TAC THEN REWRITE_TAC[x64_final_count] THEN extra_eval_s);;

let X64_WRONG_COUNT_TARGET = prove
 (`!p tail.
     x64_numeric_target p (APPEND x64_wrong_count tail) =
     w64_add (w64_offset p 6) (W64 715)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_wrong_count; MAP; APPEND; x64_numeric_target;
              U8_B8; BYTE8_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[x64_displacement_target; x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_s) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let X64_DECODE_WRONG_COUNT = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_wrong_count tail) = SOME (XJumpIf CNE [], 6)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_wrong_count; MAP; APPEND] THEN
  step_eval_s [x64_decode_at] THEN
  step_eval_s [x64_relative_cond; x64_decode_cond; x64_relative] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv) THEN REWRITE_TAC[] THEN
  REWRITE_TAC[x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_s) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 15) (CONS (B8 133) (CONS (B8 203) (CONS (B8 2) (CONS (B8 0) (CONS (B8 0) tail)))))) =
     w64_add (w64_offset p 6) (W64 715)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_wrong_count; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_WRONG_COUNT_TARGET));
    REWRITE_TAC[]]);;

let X64_DECODE_LOAD_PATH = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_load_path tail) =
     SOME (XMov64 (XReg R12) (XRM (XMem (MK_addr R14 NONE (W64 8)))), 4)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_load_path] THEN tail_decode_eval_s);;

let X64_DECODE_PASS_PATH = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_pass_path tail) =
     SOME (XMov64 (XReg RDI) (XRM (XReg R12)), 3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_pass_path] THEN tail_decode_eval_s);;

let X64_DECODE_NUM_READ_ONLY_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_read_only tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_read_only] THEN tail_decode_eval_s);;

let X64_DECODE_EXTRA_READ_ONLY = prove
 (`!tail. x64_decode_extra (APPEND x64_read_only tail) = SOME (XZero32 RSI, 2)`,
  GEN_TAC THEN REWRITE_TAC[x64_read_only] THEN extra_eval_s);;

let X64_DECODE_NUM_NO_VECTOR_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_no_vector tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_no_vector] THEN tail_decode_eval_s);;

let X64_DECODE_EXTRA_NO_VECTOR = prove
 (`!tail. x64_decode_extra (APPEND x64_no_vector tail) = SOME (XZero32 RAX, 2)`,
  GEN_TAC THEN REWRITE_TAC[x64_no_vector] THEN extra_eval_s);;

let X64_OPEN_CALL_TARGET = prove
 (`!p tail.
     x64_numeric_target p (APPEND x64_open_call tail) =
     w64_add (w64_offset p 5) (W64 1134934)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_open_call; MAP; APPEND; x64_numeric_target;
              U8_B8; BYTE8_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[x64_displacement_target; x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_s) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let X64_DECODE_OPEN_CALL = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_open_call tail) = SOME (XCall [], 5)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_open_call; MAP; APPEND] THEN
  step_eval_s [x64_decode_at] THEN
  step_eval_s [x64_relative] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv) THEN REWRITE_TAC[] THEN
  REWRITE_TAC[x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_s) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 232) (CONS (B8 86) (CONS (B8 81) (CONS (B8 17) (CONS (B8 0) tail))))) =
     w64_add (w64_offset p 5) (W64 1134934)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_open_call; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_OPEN_CALL_TARGET));
    REWRITE_TAC[]]);;

(* Exact flag equivalences for `TEST EBX, EBX` (`JLE`) and `CMP EBP, 2` (`JNE`) and `DEC EBP` *)
let X64_TEST_NONPOSITIVE_CLE = prove
 (`!d r af. x64_test_cond CLE (x64_stat (x64_tested32 d r af)) <=> x64_job_nonpos (x64_regs d r)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_tested32; x64_set_flags; x64_stat; x64_test_cond; x64_flags32;
              fl_zf; fl_sf; fl_ofl; x64_low_reg; x64_job_nonpos; x64_lo32; MOD_MOD_REFL] THEN
  MATCH_ACCEPT_TAC DISJ_SYM);;

let X64_CMP32_NE_2 = prove
 (`!d. x64_test_cond CNE (x64_stat (x64_counted_args d)) <=> ~(x64_low_reg d RBP = 2)`,
  GEN_TAC THEN
  REWRITE_TAC[x64_counted_args; x64_set_flags; x64_stat; x64_test_cond; x64_cmp_flags32;
              x64_flags32; fl_zf; x64_low_reg; x64_lo32; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN REWRITE_TAC[MOD_MOD_REFL] THEN
  SUBGOAL_THEN `2 MOD 4294967296 = 2` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `4294967296 - 2 = 4294967294` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `U64 (x64_regs d RBP) MOD 4294967296 < 4294967296` MP_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SPEC_TAC (`U64 (x64_regs d RBP) MOD 4294967296`, `x:num`) THEN
  X_GEN_TAC `x:num` THEN DISCH_TAC THEN
  DISJ_CASES_TAC (SPECL [`x:num`; `2`] LTE_CASES) THENL
   [SUBGOAL_THEN `x + 4294967294 < 4294967296` ASSUME_TAC THENL
     [SUBGOAL_THEN `4294967296 = 2 + 4294967294` SUBST1_TAC THENL
       [CONV_TAC NUM_REDUCE_CONV; ASM_REWRITE_TAC[LT_ADD_RCANCEL]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MOD_LT] THEN
    SUBGOAL_THEN `(x + 4294967294 = 0) <=> F` SUBST1_TAC THENL
     [REWRITE_TAC[ADD_EQ_0] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    SUBGOAL_THEN `(x = 2) <=> F` SUBST1_TAC THENL
     [REWRITE_TAC[] THEN DISCH_THEN (fun eq ->
        MP_TAC (ASSUME `x < 2`) THEN REWRITE_TAC[eq] THEN CONV_TAC NUM_REDUCE_CONV);
      REWRITE_TAC[]];
    SUBGOAL_THEN `x + 4294967294 = 4294967296 + (x - 2)` SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [GSYM (SPECL [`x + 4294967294`; `4294967296 + (x - 2)`; `2`] EQ_ADD_RCANCEL)] THEN
      REWRITE_TAC[GSYM ADD_ASSOC] THEN
      SUBGOAL_THEN `(x - 2) + 2 = x` SUBST1_TAC THENL
       [MATCH_MP_TAC SUB_ADD THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `4294967294 + 2 = 4294967296` SUBST1_TAC THENL
       [CONV_TAC NUM_REDUCE_CONV; MATCH_ACCEPT_TAC ADD_SYM];
      ALL_TAC] THEN
    REWRITE_TAC[MOD_ADD_SELF_L] THEN
    SUBGOAL_THEN `x - 2 < 4294967296` ASSUME_TAC THENL
     [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `x:num` THEN ASM_REWRITE_TAC[] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM (MATCH_MP SUB_ADD (ASSUME `2 <= x`))] THEN
      REWRITE_TAC[LE_ADD];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MOD_LT] THEN AP_TERM_TAC THEN
    EQ_TAC THEN DISCH_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM (MATCH_MP SUB_ADD (ASSUME `2 <= x`))] THEN
      ASM_REWRITE_TAC[ADD_CLAUSES];
      ASM_REWRITE_TAC[SUB_REFL]]]);;

let X64_DEC32_LOW_SUB_1 = prove
 (`!d r. 1 <= x64_low_reg d r ==> x64_low_reg (x64_dec32 d r) r = x64_low_reg d r - 1`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_low_reg; x64_dec32; x64_lo32; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[X64_REGS_SET_REG; U64_W64] THEN
  SUBGOAL_THEN `U64 (x64_regs d r) MOD 4294967296 < 4294967296` MP_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SPEC_TAC (`U64 (x64_regs d r) MOD 4294967296`, `x:num`) THEN
  X_GEN_TAC `x:num` THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `x + 4294967295 = 4294967296 + (x - 1)` SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [GSYM (SPECL [`x + 4294967295`; `4294967296 + (x - 1)`; `1`] EQ_ADD_RCANCEL)] THEN
    REWRITE_TAC[GSYM ADD_ASSOC] THEN
    SUBGOAL_THEN `(x - 1) + 1 = x` SUBST1_TAC THENL
     [MATCH_MP_TAC SUB_ADD THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `4294967295 + 1 = 4294967296` SUBST1_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; MATCH_ACCEPT_TAC ADD_SYM];
    ALL_TAC] THEN
  REWRITE_TAC[MOD_ADD_SELF_L] THEN
  SUBGOAL_THEN `x - 1 < 4294967296` ASSUME_TAC THENL
   [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `x:num` THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM (MATCH_MP SUB_ADD (ASSUME `1 <= x`))] THEN
    REWRITE_TAC[LE_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN `x - 1 < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `4294967296` THEN
    ASM_REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT]);;

(* 3-step `strtol` return validation: `1498336 + bias` -> `1499596` (if <= 0) or `1498347` (> 0) *)
let X64_MAIN_JOB_BRANCH = prove
 (`!bias d Q.
     x64_path_at (x64_dmem d) bias /\
     (!af. Q (MK_x64_state (x64_job_test d af)
                (W64 ((if x64_job_nonpos (x64_regs d RAX) then 1499596 else 1498347) + bias)))) ==>
     x64_terminates x64_argv_step Q (MK_x64_state d (W64 (1498336 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC (MATCH_MP X64_PATH_SLICES (ASSUME `x64_path_at (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC X64_ARGV_TERMINATES_LIFT_TEST THEN
  (* Step 1: MOV RBX, RAX *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_TEST_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_TEST_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  MATCH_MP_TAC X64_NUMERIC_MOVE_STEP THEN
  MAP_EVERY EXISTS_TAC [`x64_save_jobs`; `RBX`; `RAX`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[X64_DECODE_SAVE_JOBS];
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[x64_save_jobs; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[X64_W64_SITE_OFFSET] THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  (* Step 2: TEST EBX, EBX *)
  MATCH_MP_TAC X64_TEST32_STEP THEN
  MAP_EVERY EXISTS_TAC [`B8 219`; `RBX`] THEN
  REPEAT CONJ_TAC THENL
   [ACCEPT_TAC X64_DECODE_TEST_EBX;
    REWRITE_TAC[X64_DMEM_SET_REG] THEN
    MP_TAC (ASSUME `x64_bytes_at (x64_dmem d) (W64 (1498339 + bias)) x64_test_jobs`) THEN
    REWRITE_TAC[x64_test_jobs; MAP];
    ALL_TAC] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  X_GEN_TAC `af:bool` THEN REWRITE_TAC[GSYM x64_job_test] THEN
  (* Step 3: JLE +1249 -> 1499596 or 1498347 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_TEST_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_TEST_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r3. x64_current_bytes (x64_dmem (x64_job_test d af)) (W64 (1498341 + bias)) 15 =
                     APPEND x64_bad_jobs r3`
    (X_CHOOSE_THEN `r3:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [REWRITE_TAC[x64_job_test; x64_tested32; X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_bad_jobs; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_BAD_JOBS; X64_BAD_JOBS_TARGET; x64_interp_all;
                  X64_W64_SITE_OFFSET; W64_ADD_W64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  SUBGOAL_THEN `1498341 + 6 = 1498347` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `(1498347 + bias) + 1249 = 1499596 + bias` SUBST1_TAC THENL
   [SUBGOAL_THEN `(1498347 + bias) + 1249 = (1498347 + 1249) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_test_cond CLE (x64_stat (x64_job_test d af)) <=> x64_job_nonpos (x64_regs d RAX)`
    SUBST1_TAC THENL
   [REWRITE_TAC[x64_job_test; X64_TEST_NONPOSITIVE_CLE; X64_REGS_SET_REG]; ALL_TAC] THEN
  COND_CASES_TAC THEN MATCH_MP_TAC X64_TERMINATES_BASE THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `af:bool`) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC);;

(* 2-step `argv` shift & `DEC EBP`: `1498347 + bias` -> `1498353 + bias` *)
let X64_MAIN_SHIFT_ARGS = prove
 (`!bias d Q.
     x64_path_at (x64_dmem d) bias /\
     Q (MK_x64_state (x64_dec32 (x64_next_arg d) RBP) (W64 (1498353 + bias))) ==>
     x64_terminates x64_argv_step Q (MK_x64_state d (W64 (1498347 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC (MATCH_MP X64_PATH_SLICES (ASSUME `x64_path_at (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* Step 1: ADD R14, 8 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_ARGV_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_ARGV_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r1. x64_current_bytes (x64_dmem d) (W64 (1498347 + bias)) 15 = APPEND x64_advance_arg r1`
    (X_CHOOSE_THEN `r1:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[x64_advance_arg; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_ADVANCE_ARG; x64_interp_all; x64_read_op_all;
                  X64_READ_REG64; X64_WRITE_REG64; X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN
    `x64_set_reg (x64_set_flags d (x64_add_flags (W64 8) (x64_regs d R14) (w64_add (x64_regs d R14) (W64 8))))
       R14 (w64_add (x64_regs d R14) (W64 8)) = x64_next_arg d` SUBST1_TAC THENL
   [REWRITE_TAC[x64_next_arg; LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN REFL_TAC;
    ALL_TAC] THEN
  (* Step 2: DEC EBP *)
  MATCH_MP_TAC X64_DEC_EBP_STEP THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN CONJ_TAC THENL
   [REWRITE_TAC[x64_next_arg; LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN
    MP_TAC (ASSUME `x64_bytes_at (x64_dmem d) (W64 (1498351 + bias)) x64_dec_argc`) THEN
    REWRITE_TAC[x64_dec_argc; MAP];
    FIRST_ASSUM ACCEPT_TAC]);;

(* 2-step final `argc` compare: `1498353 + bias` -> `1499077` (usage) or `1498362` (open) *)
let X64_MAIN_COUNT_BRANCH = prove
 (`!bias d Q.
     x64_path_at (x64_dmem d) bias /\
     Q (MK_x64_state (x64_counted_args d)
          (W64 ((if ~(x64_low_reg d RBP = 2) then 1499077 else 1498362) + bias))) ==>
     x64_terminates x64_argv_step Q (MK_x64_state d (W64 (1498353 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC (MATCH_MP X64_PATH_SLICES (ASSUME `x64_path_at (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* Step 1: CMP EBP, 2 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_ARGV_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_ARGV_STEP_LIFT_OUTPUT THEN
  SUBGOAL_THEN `?r1. x64_current_bytes (x64_dmem d) (W64 (1498353 + bias)) 15 = APPEND x64_final_count r1`
    (X_CHOOSE_THEN `r1:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[x64_final_count; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_FINAL_COUNT_NONE; X64_DECODE_EXTRA_FINAL_COUNT;
                  x64_run_extra_all; X64_W64_SITE_OFFSET; U64_W64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM x64_low_reg; GSYM x64_counted_args] THEN
  (* Step 2: JNE +715 -> 1499077 or 1498362 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_ARGV_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_ARGV_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r2. x64_current_bytes (x64_dmem (x64_counted_args d)) (W64 (1498356 + bias)) 15 =
                     APPEND x64_wrong_count r2`
    (X_CHOOSE_THEN `r2:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [REWRITE_TAC[x64_counted_args; X64_DMEM_SET_FLAGS] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_wrong_count; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_WRONG_COUNT; X64_WRONG_COUNT_TARGET; x64_interp_all;
                  X64_W64_SITE_OFFSET; W64_ADD_W64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  SUBGOAL_THEN `1498356 + 6 = 1498362` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `(1498362 + bias) + 715 = 1499077 + bias` SUBST1_TAC THENL
   [SUBGOAL_THEN `(1498362 + bias) + 715 = (1498362 + 715) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[X64_CMP32_NE_2] THEN
  COND_CASES_TAC THEN MATCH_MP_TAC X64_TERMINATES_BASE THEN
  UNDISCH_TAC `(Q:x64_state->bool) (MK_x64_state (x64_counted_args d) (W64 ((if ~(x64_low_reg d RBP = 2) then 1499077 else 1498362) + bias)))` THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC);;

(* 5-step common filename `open@PLT` dispatch: `1498362 + bias` -> `2633312 + bias` *)
let X64_MAIN_OPEN_CALL = prove
 (`!bias d path slotOld Q.
     x64_path_at (x64_dmem d) bias /\
     x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME slotOld /\
     x64_load 8 (x64_dmem d) (w64_offset (x64_regs d R14) 8) = SOME (U64 path) /\
     (!af1 af2. Q (MK_x64_state (x64_open_call_state bias d path af1 af2) (W64 (2633312 + bias)))) ==>
     x64_terminates x64_argv_step Q (MK_x64_state d (W64 (1498362 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (MATCH_MP X64_PATH_SLICES (ASSUME `x64_path_at (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* Step 1: MOV R12, [R14+8] *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_ARGV_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_ARGV_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r1. x64_current_bytes (x64_dmem d) (W64 (1498362 + bias)) 15 = APPEND x64_load_path r1`
    (X_CHOOSE_THEN `r1:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[x64_load_path; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_LOAD_PATH; x64_interp_all; x64_read_op_all; x64_read_rm_all;
                  x64_read_mem_all; x64_eval_addr;
                  U64_W64; WORD64_MOD; ADD_CLAUSES; X64_WRITE_REG64; X64_W64_SITE_OFFSET;
                  LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM w64_offset] THEN ASM_REWRITE_TAC[W64_U64] THEN
  ABBREV_TAC `dv = x64_set_reg d R12 path` THEN
  (* Step 2: MOV RDI, R12 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_ARGV_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_ARGV_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  MATCH_MP_TAC X64_NUMERIC_MOVE_STEP THEN
  MAP_EVERY EXISTS_TAC [`x64_pass_path`; `RDI`; `R12`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[X64_DECODE_PASS_PATH];
    EXPAND_TAC "dv" THEN REWRITE_TAC[X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[x64_pass_path; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[X64_W64_SITE_OFFSET] THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  ABBREV_TAC `dp = x64_set_reg dv RDI (x64_regs dv R12)` THEN
  (* Step 3: XOR ESI, ESI *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_ARGV_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_ARGV_STEP_LIFT_OUTPUT THEN
  SUBGOAL_THEN `?r3. x64_current_bytes (x64_dmem dp) (W64 (1498369 + bias)) 15 = APPEND x64_read_only r3`
    (X_CHOOSE_THEN `r3:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "dp" THEN EXPAND_TAC "dv" THEN REWRITE_TAC[X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_read_only; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_READ_ONLY_NONE; X64_DECODE_EXTRA_READ_ONLY;
                  x64_run_extra_all; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  X_GEN_TAC `af1:bool` THEN
  ABBREV_TAC `dz = x64_narrow_result dp RSI 0 af1` THEN
  (* Step 4: XOR EAX, EAX *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_ARGV_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_ARGV_STEP_LIFT_OUTPUT THEN
  SUBGOAL_THEN `?r4. x64_current_bytes (x64_dmem dz) (W64 (1498371 + bias)) 15 = APPEND x64_no_vector r4`
    (X_CHOOSE_THEN `r4:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "dz" THEN EXPAND_TAC "dp" THEN EXPAND_TAC "dv" THEN
      REWRITE_TAC[x64_narrow_result; X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_no_vector; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_NO_VECTOR_NONE; X64_DECODE_EXTRA_NO_VECTOR;
                  x64_run_extra_all; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  X_GEN_TAC `af2:bool` THEN
  SUBGOAL_THEN `x64_narrow_result dz RAX 0 af2 = x64_open_args d path af1 af2` SUBST1_TAC THENL
   [EXPAND_TAC "dz" THEN EXPAND_TAC "dp" THEN EXPAND_TAC "dv" THEN
    REWRITE_TAC[x64_open_args; LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN REFL_TAC;
    ALL_TAC] THEN
  (* Step 5: CALL open@PLT -> 2633312 + bias *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_ARGV_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_ARGV_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r5. x64_current_bytes (x64_dmem (x64_open_args d path af1 af2)) (W64 (1498373 + bias)) 15 =
                     APPEND x64_open_call r5`
    (X_CHOOSE_THEN `r5:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [REWRITE_TAC[x64_open_args; x64_narrow_result; LET_DEF; LET_END_DEF] THEN
      CONV_TAC (REDEPTH_CONV BETA_CONV) THEN REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_open_call; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_OPEN_CALL; X64_OPEN_CALL_TARGET; x64_interp_all;
                  x64_write_mem_all; X64_W64_SITE_OFFSET; W64_ADD_W64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  SUBGOAL_THEN `1498373 + 5 = 1498378` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `(1498378 + bias) + 1134934 = 2633312 + bias` SUBST1_TAC THENL
   [SUBGOAL_THEN `(1498378 + bias) + 1134934 = (1498378 + 1134934) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[X64_DMEM_SET_REG] THEN
  SUBGOAL_THEN
    `x64_load 8 (x64_dmem (x64_open_args d path af1 af2))
       (w64_sub (x64_regs (x64_open_args d path af1 af2) RSP) (W64 8)) = SOME slotOld` SUBST1_TAC THENL
   [REWRITE_TAC[x64_open_args; x64_narrow_result; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS; X64_REGS_SET_REG; X64_REGS_SET_FLAGS;
                distinctness "reg16"] THEN
    REWRITE_TAC[GSYM x64_call_sp] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[GSYM x64_call_sp] THEN REWRITE_TAC[GSYM x64_call_state] THEN
  REWRITE_TAC[GSYM x64_open_call_state] THEN
  MATCH_MP_TAC X64_TERMINATES_BASE THEN
  FIRST_X_ASSUM (fun h -> ACCEPT_TAC (SPECL [`af1:bool`; `af2:bool`] h)));;

(* `x64_open_call_state` satisfies full `x64_open_request` ABI contract *)
let X64_OPEN_CALL_REQUEST = prove
 (`!bias sp d jobs path af1 af2.
     x64_call_sp d = W64 sp /\
     x64_regs d RBX = jobs ==>
     x64_open_request bias sp jobs path (x64_open_call_state bias d path af1 af2)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[x64_open_request; x64_open_call_state; x64_call_state; x64_open_args;
              x64_narrow_result; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[X64_REGS_SET_REG; X64_REGS_SET_MEM; X64_REGS_SET_FLAGS;
              X64_DMEM_SET_REG; X64_DMEM_SET_MEM; X64_DMEM_SET_FLAGS;
              distinctness "reg16"] THEN
  REWRITE_TAC[x64_call_sp; X64_REGS_SET_REG; X64_REGS_SET_FLAGS; distinctness "reg16"] THEN
  REWRITE_TAC[GSYM x64_call_sp] THEN ASM_REWRITE_TAC[X64_LOAD_STORE_WORD]);;

(* ------------------------------------------------------------------------- *)
(* Part 4: `X64MainStrtolReturn.v` — Complete 2-Arg & 3-Arg CLI Routing      *)
(* ------------------------------------------------------------------------- *)
let x64_parse_frame = new_definition
 `x64_parse_frame (bias:num) (sent:x64_data) (stop:x64_data) (p:word64) <=>
    x64_ret_frame bias sent stop p /\
    x64_regs stop RBP = x64_regs sent RBP /\
    x64_regs stop R14 = x64_regs sent R14`;;

let X64_MAIN_ROUTE_FROM_COUNT = prove
 (`!bias sp jobs d ptr.
     x64_path_at (x64_dmem d) bias /\
     (?v. x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME v) /\
     x64_call_sp d = W64 sp /\
     x64_regs d RBX = jobs /\
     w64_offset (x64_regs d R14) 8 = ptr ==>
     (~(x64_low_reg d RBP = 2) ==>
      x64_terminates x64_argv_step (\s. x64_pc s = W64 (1499077 + bias))
        (MK_x64_state d (W64 (1498353 + bias)))) /\
     (x64_low_reg d RBP = 2 ==>
      !path.
        x64_load 8 (x64_dmem d) ptr = SOME (U64 path) ==>
        x64_terminates x64_argv_step
          (\s. x64_pc s = W64 (2633312 + bias) /\
               x64_open_request bias sp jobs path (x64_machine s) /\
               x64_dmem (x64_machine s) =
                 x64_store 8 (x64_dmem d) (W64 sp) (U64 (W64 (1498378 + bias))))
          (MK_x64_state d (W64 (1498353 + bias))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `slotOld:num` ASSUME_TAC)
      (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
  CONJ_TAC THENL
   [(* argc != 2 -> usage (1499077 + bias) *)
    DISCH_TAC THEN
    MATCH_MP_TAC X64_MAIN_COUNT_BRANCH THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      BETA_TAC THEN ASM_REWRITE_TAC[x64_pc]];
    (* argc = 2 -> open@PLT (2633312 + bias) *)
    DISCH_TAC THEN X_GEN_TAC `path:word64` THEN DISCH_TAC THEN
    MATCH_MP_TAC X64_TERMINATES_BIND THEN
    EXISTS_TAC `\s. s = MK_x64_state (x64_counted_args d) (W64 (1498362 + bias))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC X64_MAIN_COUNT_BRANCH THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; BETA_TAC THEN ASM_REWRITE_TAC[]];
      X_GEN_TAC `s1:x64_state` THEN BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC X64_MAIN_OPEN_CALL THEN
      MAP_EVERY EXISTS_TAC [`path:word64`; `slotOld:num`] THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[x64_counted_args; X64_DMEM_SET_FLAGS] THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[x64_counted_args; x64_call_sp; X64_DMEM_SET_FLAGS; X64_REGS_SET_FLAGS] THEN
        REWRITE_TAC[GSYM x64_call_sp] THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[x64_counted_args; X64_DMEM_SET_FLAGS; X64_REGS_SET_FLAGS] THEN
        ASM_REWRITE_TAC[];
        REPEAT GEN_TAC THEN BETA_TAC THEN REWRITE_TAC[x64_pc; x64_machine] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC X64_OPEN_CALL_REQUEST THEN
          REWRITE_TAC[x64_counted_args; x64_call_sp; X64_REGS_SET_FLAGS] THEN
          REWRITE_TAC[GSYM x64_call_sp] THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          REWRITE_TAC[x64_open_call_state; x64_call_state; x64_open_args; x64_narrow_result;
                      x64_counted_args; LET_DEF; LET_END_DEF] THEN
          CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
          REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_MEM; X64_DMEM_SET_FLAGS;
                      x64_call_sp; X64_REGS_SET_REG; X64_REGS_SET_FLAGS; distinctness "reg16"] THEN
          REWRITE_TAC[GSYM x64_call_sp] THEN ASM_REWRITE_TAC[]]]]]);;

(* Full 2-arg CLI routing from `strncmp` pre-`RET` (`low stop RAX <> 0`):
   `argc <> 2 -> usage (1499077 + bias)`, `argc = 2 -> open@PLT (2633312 + bias)` with `jobs = 0`! *)
let X64_MAIN_ROUTE_WITHOUT_OPTION = prove
 (`!bias sp d arg stop p.
     x64_call_sp d = W64 sp /\
     x64_option_at (x64_dmem (x64_call_state (x64_compare_args bias (x64_argv_checked d) arg) (W64 (1498311 + bias)))) bias /\
     x64_path_at (x64_dmem (x64_call_state (x64_compare_args bias (x64_argv_checked d) arg) (W64 (1498311 + bias)))) bias /\
     x64_compare_frame bias (x64_call_state (x64_compare_args bias (x64_argv_checked d) arg) (W64 (1498311 + bias))) stop p /\
     ~(x64_low_reg stop RAX = 0) ==>
     (~(x64_low_reg d RDI = 2) ==>
      x64_terminates x64_argv_step (\s. x64_pc s = W64 (1499077 + bias))
        (MK_x64_state stop p)) /\
     (x64_low_reg d RDI = 2 ==>
      !path.
        x64_load 8 (x64_dmem stop) (w64_offset (x64_regs d RSI) 8) = SOME (U64 path) ==>
        x64_terminates x64_argv_step
          (\s. x64_pc s = W64 (2633312 + bias) /\
               x64_open_request bias sp (W64 0) path (x64_machine s) /\
               x64_dmem (x64_machine s) =
                 x64_store 8 (x64_dmem stop) (W64 sp) (U64 (W64 (1498378 + bias))))
          (MK_x64_state stop p))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `sent = x64_call_state (x64_compare_args bias (x64_argv_checked d) arg) (W64 (1498311 + bias))` THEN
  REWRITE_TAC[x64_compare_frame] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) ASSUME_TAC)))) THEN
  SUBGOAL_THEN `x64_regs sent RSP = x64_call_sp d /\
                x64_regs sent RBP = W64 (x64_lo32 (U64 (x64_regs d RDI))) /\
                x64_regs sent R14 = x64_regs d RSI /\
                x64_load 8 (x64_dmem sent) (x64_regs sent RSP) = SOME (U64 (W64 (1498311 + bias)))`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
    [EXPAND_TAC "sent" THEN
    REWRITE_TAC[x64_call_state; x64_compare_args; x64_saved_count; x64_argv_checked; x64_call_sp;
                LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[X64_REGS_SET_REG; X64_REGS_SET_MEM; X64_REGS_SET_FLAGS;
                X64_DMEM_SET_REG; X64_DMEM_SET_MEM; X64_DMEM_SET_FLAGS;
                distinctness "reg16"; X64_LOAD_STORE_WORD];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_option_at (x64_dmem stop) bias /\ x64_path_at (x64_dmem stop) bias`
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[x64_option_at] THEN MATCH_MP_TAC X64_RET_FRAME_PRESERVES_BELOW THEN
      EXISTS_TAC `sent:x64_data` THEN EXISTS_TAC `p:word64` THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MP_TAC (ASSUME `x64_option_at (x64_dmem sent) bias`) THEN REWRITE_TAC[x64_option_at];
        REWRITE_TAC[X64_LEN_OPTION_TEXT] THEN CONV_TAC NUM_REDUCE_CONV];
      REWRITE_TAC[x64_path_at] THEN MATCH_MP_TAC X64_RET_FRAME_PRESERVES_BELOW THEN
      EXISTS_TAC `sent:x64_data` THEN EXISTS_TAC `p:word64` THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MP_TAC (ASSUME `x64_path_at (x64_dmem sent) bias`) THEN REWRITE_TAC[x64_path_at];
        REWRITE_TAC[X64_LEN_PATH_TEXT] THEN CONV_TAC NUM_REDUCE_CONV]];
    ALL_TAC] THEN
  (* Shared 4-step prefix: RET -> XOR EBX,EBX -> TEST EAX,EAX -> JNE 1498353 *)
  SUBGOAL_THEN
    `x64_terminates x64_argv_step
       (\s. ?af1 af2. s = MK_x64_state (x64_decided_argv (x64_ret_data stop) af1 af2) (W64 (1498353 + bias)) /\
                      x64_call_sp (x64_ret_data stop) = W64 sp /\
                      x64_load 8 (x64_dmem stop) (W64 sp) = SOME (U64 (W64 (1498311 + bias))))
       (MK_x64_state stop p)` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_ARGV_TERMINATES_LIFT_TEST THEN
    MATCH_MP_TAC X64_TERMINATES_BIND THEN
    EXISTS_TAC `\s. s = MK_x64_state (x64_ret_data stop) (W64 (1498311 + bias)) /\
                    x64_call_sp (x64_ret_data stop) = W64 sp /\
                    x64_load 8 (x64_dmem stop) (W64 sp) = SOME (U64 (W64 (1498311 + bias)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC (SPECL [`bias:num`; `sent:x64_data`; `stop:x64_data`; `p:word64`;
                           `W64 (1498311 + bias)`] X64_POPPED_RET) THEN
      REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
      BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `s0:x64_state` THEN BETA_TAC THEN
      DISCH_THEN (CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
      MATCH_MP_TAC X64_MAIN_ARGV_RESULT_BRANCH THEN CONJ_TAC THENL
       [REWRITE_TAC[x64_ret_data; X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
        REPEAT GEN_TAC THEN BETA_TAC THEN
        SUBGOAL_THEN `x64_low_reg (x64_ret_data stop) RAX = x64_low_reg stop RAX` SUBST1_TAC THENL
         [REWRITE_TAC[x64_low_reg; x64_ret_data; X64_REGS_SET_REG; distinctness "reg16"]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC [`af1:bool`; `af2:bool`] THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  (* Route from 1498353 using `X64_MAIN_ROUTE_FROM_COUNT` *)
  CONJ_TAC THENL
   [DISCH_TAC THEN
    MATCH_MP_TAC X64_TERMINATES_BIND THEN
    EXISTS_TAC `\s. ?af1 af2. s = MK_x64_state (x64_decided_argv (x64_ret_data stop) af1 af2) (W64 (1498353 + bias)) /\
                              x64_call_sp (x64_ret_data stop) = W64 sp /\
                              x64_load 8 (x64_dmem stop) (W64 sp) = SOME (U64 (W64 (1498311 + bias)))` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `s1:x64_state` THEN BETA_TAC THEN
    DISCH_THEN (X_CHOOSE_THEN `af1:bool` (X_CHOOSE_THEN `af2:bool`
      (CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
    MP_TAC (SPECL [`bias:num`; `sp:num`; `W64 0`;
                   `x64_decided_argv (x64_ret_data stop) af1 af2`;
                   `w64_offset (x64_regs d RSI) 8`] X64_MAIN_ROUTE_FROM_COUNT) THEN
    SUBGOAL_THEN
      `x64_path_at (x64_dmem (x64_decided_argv (x64_ret_data stop) af1 af2)) bias /\
       (?v. x64_load 8 (x64_dmem (x64_decided_argv (x64_ret_data stop) af1 af2))
              (x64_call_sp (x64_decided_argv (x64_ret_data stop) af1 af2)) = SOME v) /\
       x64_call_sp (x64_decided_argv (x64_ret_data stop) af1 af2) = W64 sp /\
       x64_regs (x64_decided_argv (x64_ret_data stop) af1 af2) RBX = W64 0 /\
       w64_offset (x64_regs (x64_decided_argv (x64_ret_data stop) af1 af2) R14) 8 = w64_offset (x64_regs d RSI) 8`
      (fun h -> REWRITE_TAC[h]) THENL
     [REWRITE_TAC[x64_decided_argv; x64_tested32; x64_cleared_jobs; x64_narrow_result;
                  x64_call_sp; X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS;
                  X64_REGS_SET_REG; X64_REGS_SET_FLAGS; distinctness "reg16"] THEN
      REWRITE_TAC[GSYM x64_call_sp] THEN ASM_REWRITE_TAC[x64_ret_data; X64_DMEM_SET_REG; X64_REGS_SET_REG; distinctness "reg16"] THEN
      EXISTS_TAC `U64 (W64 (1498311 + bias))` THEN REFL_TAC;
      ALL_TAC] THEN
    DISCH_THEN (fun h -> MATCH_MP_TAC (CONJUNCT1 h)) THEN
    REWRITE_TAC[x64_low_reg; x64_decided_argv; x64_tested32; x64_cleared_jobs; x64_narrow_result;
                x64_ret_data; X64_REGS_SET_REG; X64_REGS_SET_FLAGS; distinctness "reg16"] THEN
    ASM_REWRITE_TAC[U64_W64; x64_lo32] THEN
    SUBGOAL_THEN `U64 (x64_regs d RDI) MOD 4294967296 < WORD64_MOD` ASSUME_TAC THENL
     [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `4294967296` THEN CONJ_TAC THENL
       [REWRITE_TAC[MOD_LT_EQ] THEN CONV_TAC NUM_REDUCE_CONV;
        REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MOD_LT] THEN REWRITE_TAC[MOD_MOD_REFL] THEN
    MP_TAC (ASSUME `~(x64_low_reg d RDI = 2)`) THEN REWRITE_TAC[x64_low_reg; x64_lo32];
    (* argc = 2 -> open@PLT *)
    DISCH_TAC THEN X_GEN_TAC `path:word64` THEN DISCH_TAC THEN
    MATCH_MP_TAC X64_TERMINATES_BIND THEN
    EXISTS_TAC `\s. ?af1 af2. s = MK_x64_state (x64_decided_argv (x64_ret_data stop) af1 af2) (W64 (1498353 + bias)) /\
                              x64_call_sp (x64_ret_data stop) = W64 sp /\
                              x64_load 8 (x64_dmem stop) (W64 sp) = SOME (U64 (W64 (1498311 + bias)))` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `s1:x64_state` THEN BETA_TAC THEN
    DISCH_THEN (X_CHOOSE_THEN `af1:bool` (X_CHOOSE_THEN `af2:bool`
      (CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
    MP_TAC (SPECL [`bias:num`; `sp:num`; `W64 0`;
                   `x64_decided_argv (x64_ret_data stop) af1 af2`;
                   `w64_offset (x64_regs d RSI) 8`] X64_MAIN_ROUTE_FROM_COUNT) THEN
    SUBGOAL_THEN
      `x64_path_at (x64_dmem (x64_decided_argv (x64_ret_data stop) af1 af2)) bias /\
       (?v. x64_load 8 (x64_dmem (x64_decided_argv (x64_ret_data stop) af1 af2))
              (x64_call_sp (x64_decided_argv (x64_ret_data stop) af1 af2)) = SOME v) /\
       x64_call_sp (x64_decided_argv (x64_ret_data stop) af1 af2) = W64 sp /\
       x64_regs (x64_decided_argv (x64_ret_data stop) af1 af2) RBX = W64 0 /\
       w64_offset (x64_regs (x64_decided_argv (x64_ret_data stop) af1 af2) R14) 8 = w64_offset (x64_regs d RSI) 8`
      (fun h -> REWRITE_TAC[h]) THENL
     [REWRITE_TAC[x64_decided_argv; x64_tested32; x64_cleared_jobs; x64_narrow_result;
                  x64_call_sp; X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS;
                  X64_REGS_SET_REG; X64_REGS_SET_FLAGS; distinctness "reg16"] THEN
      REWRITE_TAC[GSYM x64_call_sp] THEN ASM_REWRITE_TAC[x64_ret_data; X64_DMEM_SET_REG; X64_REGS_SET_REG; distinctness "reg16"] THEN
      EXISTS_TAC `U64 (W64 (1498311 + bias))` THEN REFL_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `x64_dmem (x64_decided_argv (x64_ret_data stop) af1 af2) = x64_dmem stop`
      (fun h -> REWRITE_TAC[h]) THENL
     [REWRITE_TAC[x64_decided_argv; x64_tested32; x64_cleared_jobs; x64_narrow_result;
                  x64_ret_data; X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS];
      ALL_TAC] THEN
    SUBGOAL_THEN `x64_low_reg (x64_decided_argv (x64_ret_data stop) af1 af2) RBP = 2` ASSUME_TAC THENL
     [REWRITE_TAC[x64_low_reg; x64_decided_argv; x64_tested32; x64_cleared_jobs; x64_narrow_result;
                  x64_ret_data; X64_REGS_SET_REG; X64_REGS_SET_FLAGS; distinctness "reg16"] THEN
      ASM_REWRITE_TAC[U64_W64; x64_lo32] THEN
      SUBGOAL_THEN `U64 (x64_regs d RDI) MOD 4294967296 < WORD64_MOD` ASSUME_TAC THENL
       [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `4294967296` THEN CONJ_TAC THENL
         [REWRITE_TAC[MOD_LT_EQ] THEN CONV_TAC NUM_REDUCE_CONV;
          REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV];
        ALL_TAC] THEN
      ASM_SIMP_TAC[MOD_LT] THEN REWRITE_TAC[MOD_MOD_REFL] THEN
      MP_TAC (ASSUME `x64_low_reg d RDI = 2`) THEN REWRITE_TAC[x64_low_reg; x64_lo32];
      ALL_TAC] THEN
    DISCH_THEN (fun h -> MATCH_MP_TAC (SPEC `path:word64` (MP (CONJUNCT2 h)
      (ASSUME `x64_low_reg (x64_decided_argv (x64_ret_data stop) af1 af2) RBP = 2`)))) THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* Full 3-arg `--jobs=N` CLI routing:
   (1) From `strncmp` pre-`RET` (`low entry RAX = 0`) -> `strtol@PLT` (`2633296 + bias`) with
       `RDI = arg + 7`, `RSI = 0`, `RDX = 10`, return PC `1498336 + bias`;
   (2) From `strtol` pre-`RET` (`x64_parse_frame`):
       - `x64_job_nonpos (regs stop RAX)` -> bad jobs (`1499596 + bias`);
       - `~(x64_job_nonpos (regs stop RAX))` and `argc <> 3` -> usage (`1499077 + bias`);
       - `~(x64_job_nonpos (regs stop RAX))` and `argc = 3` -> `open@PLT` (`2633312 + bias`)
         with `RDI = path`, `RSI = 0`, `RAX = 0`, `R12 = path`, `RBX = regs stop RAX`! *)
let X64_MAIN_ROUTE_WITH_OPTION = prove
 (`!bias sp d arg entry ep stop p.
     x64_call_sp d = W64 sp /\
     1 <= x64_low_reg d RDI /\
     x64_option_at (x64_dmem (x64_call_state (x64_compare_args bias (x64_argv_checked d) arg) (W64 (1498311 + bias)))) bias /\
     x64_path_at (x64_dmem (x64_call_state (x64_compare_args bias (x64_argv_checked d) arg) (W64 (1498311 + bias)))) bias /\
     x64_compare_frame bias (x64_call_state (x64_compare_args bias (x64_argv_checked d) arg) (W64 (1498311 + bias))) entry ep /\
     x64_low_reg entry RAX = 0 ==>
     x64_terminates x64_argv_step
       (\s. ?af1 af2 af3.
              s = MK_x64_state
                    (x64_parse_call_state bias (x64_decided_argv (x64_ret_data entry) af1 af2) af3)
                    (W64 (2633296 + bias)) /\
              x64_regs (x64_machine s) RDI = w64_offset arg 7 /\
              x64_regs (x64_machine s) RSI = W64 0 /\
              x64_regs (x64_machine s) RDX = W64 10 /\
              x64_regs (x64_machine s) RSP = W64 sp /\
              x64_regs (x64_machine s) RBP = W64 (x64_lo32 (U64 (x64_regs d RDI))) /\
              x64_regs (x64_machine s) R14 = x64_regs d RSI /\
              x64_load 8 (x64_dmem (x64_machine s)) (W64 sp) = SOME (U64 (W64 (1498336 + bias))) /\
              (x64_path_at (x64_dmem (x64_machine s)) bias /\
               x64_parse_frame bias (x64_machine s) stop p ==>
               (x64_job_nonpos (x64_regs stop RAX) ==>
                x64_terminates x64_argv_step (\u. x64_pc u = W64 (1499596 + bias))
                  (MK_x64_state stop p)) /\
               (~(x64_job_nonpos (x64_regs stop RAX)) ==>
                (~(x64_low_reg d RDI = 3) ==>
                 x64_terminates x64_argv_step (\u. x64_pc u = W64 (1499077 + bias))
                   (MK_x64_state stop p)) /\
                (x64_low_reg d RDI = 3 ==>
                 !path.
                   x64_load 8 (x64_dmem stop) (w64_offset (x64_regs d RSI) 16) = SOME (U64 path) ==>
                   x64_terminates x64_argv_step
                     (\u. x64_pc u = W64 (2633312 + bias) /\
                          x64_open_request bias sp (x64_regs stop RAX) path (x64_machine u) /\
                          x64_dmem (x64_machine u) =
                            x64_store 8 (x64_dmem stop) (W64 sp) (U64 (W64 (1498378 + bias))))
                     (MK_x64_state stop p)))))
       (MK_x64_state entry ep)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `sent = x64_call_state (x64_compare_args bias (x64_argv_checked d) arg) (W64 (1498311 + bias))` THEN
  REWRITE_TAC[x64_compare_frame] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) ASSUME_TAC))))) THEN
  SUBGOAL_THEN `x64_regs sent RSP = x64_call_sp d /\
                x64_regs sent RBP = W64 (x64_lo32 (U64 (x64_regs d RDI))) /\
                x64_regs sent R14 = x64_regs d RSI /\
                x64_regs sent R15 = arg /\
                x64_load 8 (x64_dmem sent) (x64_regs sent RSP) = SOME (U64 (W64 (1498311 + bias)))`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
   [EXPAND_TAC "sent" THEN
    REWRITE_TAC[x64_call_state; x64_compare_args; x64_saved_count; x64_argv_checked; x64_call_sp;
                LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[X64_REGS_SET_REG; X64_REGS_SET_MEM; X64_REGS_SET_FLAGS;
                X64_DMEM_SET_REG; X64_DMEM_SET_MEM; X64_DMEM_SET_FLAGS;
                distinctness "reg16"; X64_LOAD_STORE_WORD];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_option_at (x64_dmem entry) bias` ASSUME_TAC THENL
   [REWRITE_TAC[x64_option_at] THEN MATCH_MP_TAC X64_RET_FRAME_PRESERVES_BELOW THEN
    EXISTS_TAC `sent:x64_data` THEN EXISTS_TAC `ep:word64` THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MP_TAC (ASSUME `x64_option_at (x64_dmem sent) bias`) THEN REWRITE_TAC[x64_option_at];
      REWRITE_TAC[X64_LEN_OPTION_TEXT] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  (* Phase 1: RET -> XOR EBX,EBX -> TEST EAX,EAX -> JNE (not taken) -> parse_request -> strtol@PLT *)
  MATCH_MP_TAC X64_ARGV_TERMINATES_LIFT_TEST THEN
  MATCH_MP_TAC X64_TERMINATES_BIND THEN
  EXISTS_TAC `\s. s = MK_x64_state (x64_ret_data entry) (W64 (1498311 + bias)) /\
                  x64_call_sp (x64_ret_data entry) = W64 sp /\
                  x64_load 8 (x64_dmem entry) (W64 sp) = SOME (U64 (W64 (1498311 + bias)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC (SPECL [`bias:num`; `sent:x64_data`; `entry:x64_data`; `ep:word64`;
                         `W64 (1498311 + bias)`] X64_POPPED_RET) THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `s0:x64_state` THEN BETA_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MATCH_MP_TAC X64_TERMINATES_BIND THEN
  EXISTS_TAC `\s. ?af1 af2. s = MK_x64_state (x64_decided_argv (x64_ret_data entry) af1 af2) (W64 (1498317 + bias))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_MAIN_ARGV_RESULT_BRANCH THEN CONJ_TAC THENL
     [REWRITE_TAC[x64_ret_data; X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
      REPEAT GEN_TAC THEN BETA_TAC THEN
      SUBGOAL_THEN `x64_low_reg (x64_ret_data entry) RAX = 0` SUBST1_TAC THENL
       [REWRITE_TAC[x64_low_reg; x64_ret_data; X64_REGS_SET_REG; distinctness "reg16"] THEN
        MP_TAC (ASSUME `x64_low_reg entry RAX = 0`) THEN REWRITE_TAC[x64_low_reg];
        ALL_TAC] THEN
      REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC [`af1:bool`; `af2:bool`] THEN REFL_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `s1:x64_state` THEN BETA_TAC THEN
  DISCH_THEN (X_CHOOSE_THEN `af1:bool` (X_CHOOSE_THEN `af2:bool` SUBST1_TAC)) THEN
  MATCH_MP_TAC X64_MAIN_PARSE_REQUEST THEN
  EXISTS_TAC `U64 (W64 (1498311 + bias))` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[x64_decided_argv; x64_tested32; x64_cleared_jobs; x64_narrow_result;
                x64_ret_data; X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[x64_decided_argv; x64_tested32; x64_cleared_jobs; x64_narrow_result;
                x64_call_sp; X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS;
                X64_REGS_SET_REG; X64_REGS_SET_FLAGS; distinctness "reg16"] THEN
    REWRITE_TAC[GSYM x64_call_sp] THEN ASM_REWRITE_TAC[x64_ret_data; X64_DMEM_SET_REG];
    ALL_TAC] THEN
  X_GEN_TAC `af3:bool` THEN BETA_TAC THEN
  MAP_EVERY EXISTS_TAC [`af1:bool`; `af2:bool`; `af3:bool`] THEN
  REWRITE_TAC[x64_machine] THEN
  ABBREV_TAC `psent = x64_parse_call_state bias (x64_decided_argv (x64_ret_data entry) af1 af2) af3` THEN
  SUBGOAL_THEN
    `x64_regs psent RDI = w64_offset arg 7 /\
     x64_regs psent RSI = W64 0 /\
     x64_regs psent RDX = W64 10 /\
     x64_regs psent RSP = W64 sp /\
     x64_regs psent RBP = W64 (x64_lo32 (U64 (x64_regs d RDI))) /\
     x64_regs psent R14 = x64_regs d RSI /\
     x64_load 8 (x64_dmem psent) (W64 sp) = SOME (U64 (W64 (1498336 + bias)))`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
   [EXPAND_TAC "psent" THEN
    REWRITE_TAC[x64_parse_call_state; x64_call_state; x64_parse_args; x64_digits_data;
                x64_decided_argv; x64_tested32; x64_cleared_jobs; x64_narrow_result;
                LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[X64_REGS_SET_REG; X64_REGS_SET_MEM; X64_REGS_SET_FLAGS;
                X64_DMEM_SET_REG; X64_DMEM_SET_MEM; X64_DMEM_SET_FLAGS;
                x64_call_sp; distinctness "reg16"] THEN
    REWRITE_TAC[GSYM x64_call_sp] THEN
    ASM_REWRITE_TAC[x64_ret_data; X64_REGS_SET_REG; distinctness "reg16"; X64_LOAD_STORE_WORD] THEN
    MATCH_MP_TAC X64_W64_ADD_OFFSET_R THEN REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN TRY REFL_TAC THEN
  (* Phase 2: From `strtol` pre-`RET` state `stop` under `x64_parse_frame` *)
  REWRITE_TAC[x64_parse_frame] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  SUBGOAL_THEN `x64_path_at (x64_dmem stop) bias` ASSUME_TAC THENL
   [REWRITE_TAC[x64_path_at] THEN MATCH_MP_TAC X64_RET_FRAME_PRESERVES_BELOW THEN
    EXISTS_TAC `psent:x64_data` THEN EXISTS_TAC `p:word64` THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MP_TAC (ASSUME `x64_path_at (x64_dmem psent) bias`) THEN REWRITE_TAC[x64_path_at];
      REWRITE_TAC[X64_LEN_PATH_TEXT] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  (* Shared 4-step post-`strtol` prefix: RET -> MOV RBX,RAX -> TEST EBX,EBX -> JLE *)
  SUBGOAL_THEN
    `x64_terminates x64_argv_step
       (\u. ?af4. u = MK_x64_state (x64_job_test (x64_ret_data stop) af4)
                        (W64 ((if x64_job_nonpos (x64_regs stop RAX) then 1499596 else 1498347) + bias)) /\
                  x64_call_sp (x64_ret_data stop) = W64 sp /\
                  x64_load 8 (x64_dmem stop) (W64 sp) = SOME (U64 (W64 (1498336 + bias))))
       (MK_x64_state stop p)` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_TERMINATES_BIND THEN
    EXISTS_TAC `\u. u = MK_x64_state (x64_ret_data stop) (W64 (1498336 + bias)) /\
                    x64_call_sp (x64_ret_data stop) = W64 sp /\
                    x64_load 8 (x64_dmem stop) (W64 sp) = SOME (U64 (W64 (1498336 + bias)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC X64_ARGV_TERMINATES_LIFT_TEST THEN
      MATCH_MP_TAC (SPECL [`bias:num`; `psent:x64_data`; `stop:x64_data`; `p:word64`;
                           `W64 (1498336 + bias)`] X64_POPPED_RET) THEN
      REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
       [ASM_REWRITE_TAC[];
        BETA_TAC THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN ASM_REWRITE_TAC[]];
      X_GEN_TAC `u0:x64_state` THEN BETA_TAC THEN
      DISCH_THEN (CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
      MATCH_MP_TAC X64_MAIN_JOB_BRANCH THEN CONJ_TAC THENL
       [REWRITE_TAC[x64_ret_data; X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `af4:bool` THEN BETA_TAC THEN
        SUBGOAL_THEN `x64_regs (x64_ret_data stop) RAX = x64_regs stop RAX` SUBST1_TAC THENL
         [REWRITE_TAC[x64_ret_data; X64_REGS_SET_REG; distinctness "reg16"]; ALL_TAC] THEN
        EXISTS_TAC `af4:bool` THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [(* Bad jobs: signed 32-bit `strtol` result <= 0 -> 1499596 + bias *)
    DISCH_TAC THEN
    MATCH_MP_TAC X64_TERMINATES_BIND THEN
    EXISTS_TAC
      `\u. ?af4. u = MK_x64_state (x64_job_test (x64_ret_data stop) af4)
                       (W64 ((if x64_job_nonpos (x64_regs stop RAX) then 1499596 else 1498347) + bias)) /\
                 x64_call_sp (x64_ret_data stop) = W64 sp /\
                 x64_load 8 (x64_dmem stop) (W64 sp) = SOME (U64 (W64 (1498336 + bias)))` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `u1:x64_state` THEN BETA_TAC THEN
    DISCH_THEN (X_CHOOSE_THEN `af4:bool` (CONJUNCTS_THEN2 SUBST1_TAC (K ALL_TAC))) THEN
    MATCH_MP_TAC X64_TERMINATES_BASE THEN BETA_TAC THEN ASM_REWRITE_TAC[x64_pc];
    (* Good jobs > 0 -> shift args (ADD R14,8; DEC EBP) -> route from 1498353 *)
    DISCH_TAC THEN
    SUBGOAL_THEN
      `x64_terminates x64_argv_step
         (\u. ?af4. u = MK_x64_state (x64_shifted_args (x64_ret_data stop) af4) (W64 (1498353 + bias)) /\
                    x64_call_sp (x64_ret_data stop) = W64 sp /\
                    x64_load 8 (x64_dmem stop) (W64 sp) = SOME (U64 (W64 (1498336 + bias))))
         (MK_x64_state stop p)` ASSUME_TAC THENL
     [MATCH_MP_TAC X64_TERMINATES_BIND THEN
      EXISTS_TAC
        `\u. ?af4. u = MK_x64_state (x64_job_test (x64_ret_data stop) af4)
                         (W64 ((if x64_job_nonpos (x64_regs stop RAX) then 1499596 else 1498347) + bias)) /\
                   x64_call_sp (x64_ret_data stop) = W64 sp /\
                   x64_load 8 (x64_dmem stop) (W64 sp) = SOME (U64 (W64 (1498336 + bias)))` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `u1:x64_state` THEN BETA_TAC THEN
      DISCH_THEN (X_CHOOSE_THEN `af4:bool`
        (CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC X64_MAIN_SHIFT_ARGS THEN CONJ_TAC THENL
       [REWRITE_TAC[x64_job_test; x64_tested32; x64_ret_data; X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN
        FIRST_ASSUM ACCEPT_TAC;
        BETA_TAC THEN EXISTS_TAC `af4:bool` THEN
        REWRITE_TAC[GSYM x64_shifted_args] THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    (* Common helper: `x64_low_reg (x64_shifted_args (x64_ret_data stop) af4) RBP = x64_low_reg d RDI - 1` *)
    SUBGOAL_THEN `!af4. x64_low_reg (x64_shifted_args (x64_ret_data stop) af4) RBP = x64_low_reg d RDI - 1`
      ASSUME_TAC THENL
     [X_GEN_TAC `af4:bool` THEN REWRITE_TAC[x64_shifted_args] THEN
      SUBGOAL_THEN `x64_low_reg (x64_next_arg (x64_job_test (x64_ret_data stop) af4)) RBP = x64_low_reg d RDI`
        ASSUME_TAC THENL
       [REWRITE_TAC[x64_low_reg; x64_next_arg; x64_job_test; x64_tested32; x64_ret_data;
                    LET_DEF; LET_END_DEF] THEN
        CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
        REWRITE_TAC[X64_REGS_SET_REG; X64_REGS_SET_FLAGS; distinctness "reg16"] THEN
        ASM_REWRITE_TAC[U64_W64; x64_lo32] THEN
        SUBGOAL_THEN `U64 (x64_regs d RDI) MOD 4294967296 < WORD64_MOD` ASSUME_TAC THENL
         [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `4294967296` THEN CONJ_TAC THENL
           [REWRITE_TAC[MOD_LT_EQ] THEN CONV_TAC NUM_REDUCE_CONV;
            REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV];
          ALL_TAC] THEN
        ASM_SIMP_TAC[MOD_LT] THEN REWRITE_TAC[MOD_MOD_REFL];
        ALL_TAC] THEN
      SUBGOAL_THEN `1 <= x64_low_reg (x64_next_arg (x64_job_test (x64_ret_data stop) af4)) RBP`
        (fun h -> REWRITE_TAC[MATCH_MP X64_DEC32_LOW_SUB_1 h]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [(* argc <> 3 -> usage (1499077 + bias) *)
      DISCH_TAC THEN
      MATCH_MP_TAC X64_TERMINATES_BIND THEN
      EXISTS_TAC
        `\u. ?af4. u = MK_x64_state (x64_shifted_args (x64_ret_data stop) af4) (W64 (1498353 + bias)) /\
                   x64_call_sp (x64_ret_data stop) = W64 sp /\
                   x64_load 8 (x64_dmem stop) (W64 sp) = SOME (U64 (W64 (1498336 + bias)))` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `u2:x64_state` THEN BETA_TAC THEN
      DISCH_THEN (X_CHOOSE_THEN `af4:bool`
        (CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
      MP_TAC (SPECL [`bias:num`; `sp:num`; `x64_regs stop RAX`;
                     `x64_shifted_args (x64_ret_data stop) af4`;
                     `w64_offset (x64_regs d RSI) 16`] X64_MAIN_ROUTE_FROM_COUNT) THEN
      SUBGOAL_THEN
        `x64_path_at (x64_dmem (x64_shifted_args (x64_ret_data stop) af4)) bias /\
         (?v. x64_load 8 (x64_dmem (x64_shifted_args (x64_ret_data stop) af4))
                (x64_call_sp (x64_shifted_args (x64_ret_data stop) af4)) = SOME v) /\
         x64_call_sp (x64_shifted_args (x64_ret_data stop) af4) = W64 sp /\
         x64_regs (x64_shifted_args (x64_ret_data stop) af4) RBX = x64_regs stop RAX /\
         w64_offset (x64_regs (x64_shifted_args (x64_ret_data stop) af4) R14) 8 = w64_offset (x64_regs d RSI) 16`
        (fun h -> REWRITE_TAC[h]) THENL
       [REWRITE_TAC[x64_shifted_args; x64_dec32; x64_next_arg; x64_job_test; x64_tested32;
                    x64_call_sp; LET_DEF; LET_END_DEF] THEN
        CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
        REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS; X64_REGS_SET_REG; X64_REGS_SET_FLAGS;
                    distinctness "reg16"] THEN
        REWRITE_TAC[GSYM x64_call_sp] THEN
        ASM_REWRITE_TAC[x64_ret_data; X64_DMEM_SET_REG; X64_REGS_SET_REG; distinctness "reg16"] THEN
        CONJ_TAC THENL
         [EXISTS_TAC `U64 (W64 (1498336 + bias))` THEN REFL_TAC;
          SUBGOAL_THEN `w64_add (x64_regs d RSI) (W64 8) = w64_offset (x64_regs d RSI) 8` SUBST1_TAC THENL
           [MATCH_MP_TAC X64_W64_ADD_OFFSET_R THEN REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
            REWRITE_TAC[X64_W64_OFFSET_ADD] THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV]];
        ALL_TAC] THEN
      DISCH_THEN (fun h -> MATCH_MP_TAC (CONJUNCT1 h)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC (ASSUME `~(x64_low_reg d RDI = 3)`) THEN REWRITE_TAC[] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM (MATCH_MP SUB_ADD (ASSUME `1 <= x64_low_reg d RDI`))] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      (* argc = 3 -> open@PLT (2633312 + bias) with argv[2] and RBX = jobs *)
      DISCH_TAC THEN X_GEN_TAC `path:word64` THEN DISCH_TAC THEN
      MATCH_MP_TAC X64_TERMINATES_BIND THEN
      EXISTS_TAC
        `\u. ?af4. u = MK_x64_state (x64_shifted_args (x64_ret_data stop) af4) (W64 (1498353 + bias)) /\
                   x64_call_sp (x64_ret_data stop) = W64 sp /\
                   x64_load 8 (x64_dmem stop) (W64 sp) = SOME (U64 (W64 (1498336 + bias)))` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `u2:x64_state` THEN BETA_TAC THEN
      DISCH_THEN (X_CHOOSE_THEN `af4:bool`
        (CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
      MP_TAC (SPECL [`bias:num`; `sp:num`; `x64_regs stop RAX`;
                     `x64_shifted_args (x64_ret_data stop) af4`;
                     `w64_offset (x64_regs d RSI) 16`] X64_MAIN_ROUTE_FROM_COUNT) THEN
      SUBGOAL_THEN
        `x64_path_at (x64_dmem (x64_shifted_args (x64_ret_data stop) af4)) bias /\
         (?v. x64_load 8 (x64_dmem (x64_shifted_args (x64_ret_data stop) af4))
                (x64_call_sp (x64_shifted_args (x64_ret_data stop) af4)) = SOME v) /\
         x64_call_sp (x64_shifted_args (x64_ret_data stop) af4) = W64 sp /\
         x64_regs (x64_shifted_args (x64_ret_data stop) af4) RBX = x64_regs stop RAX /\
         w64_offset (x64_regs (x64_shifted_args (x64_ret_data stop) af4) R14) 8 = w64_offset (x64_regs d RSI) 16`
        (fun h -> REWRITE_TAC[h]) THENL
       [REWRITE_TAC[x64_shifted_args; x64_dec32; x64_next_arg; x64_job_test; x64_tested32;
                    x64_call_sp; LET_DEF; LET_END_DEF] THEN
        CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
        REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS; X64_REGS_SET_REG; X64_REGS_SET_FLAGS;
                    distinctness "reg16"] THEN
        REWRITE_TAC[GSYM x64_call_sp] THEN
        ASM_REWRITE_TAC[x64_ret_data; X64_DMEM_SET_REG; X64_REGS_SET_REG; distinctness "reg16"] THEN
        CONJ_TAC THENL
         [EXISTS_TAC `U64 (W64 (1498336 + bias))` THEN REFL_TAC;
          SUBGOAL_THEN `w64_add (x64_regs d RSI) (W64 8) = w64_offset (x64_regs d RSI) 8` SUBST1_TAC THENL
           [MATCH_MP_TAC X64_W64_ADD_OFFSET_R THEN REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
            REWRITE_TAC[X64_W64_OFFSET_ADD] THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV]];
        ALL_TAC] THEN
      SUBGOAL_THEN `x64_dmem (x64_shifted_args (x64_ret_data stop) af4) = x64_dmem stop`
        (fun h -> REWRITE_TAC[h]) THENL
       [REWRITE_TAC[x64_shifted_args; x64_dec32; x64_next_arg; x64_job_test; x64_tested32;
                    x64_ret_data; LET_DEF; LET_END_DEF] THEN
        CONV_TAC (REDEPTH_CONV BETA_CONV) THEN REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS];
        ALL_TAC] THEN
      SUBGOAL_THEN `x64_low_reg (x64_shifted_args (x64_ret_data stop) af4) RBP = 2` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
      DISCH_THEN (fun h -> MATCH_MP_TAC (SPEC `path:word64` (MP (CONJUNCT2 h)
        (ASSUME `x64_low_reg (x64_shifted_args (x64_ret_data stop) af4) RBP = 2`)))) THEN
      FIRST_ASSUM ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Closedness and axiom self-audit                                           *)
(* ------------------------------------------------------------------------- *)
let x64_numeric_main_argv_strtol_theorems =
 [ "X64_TEST_STEP_LIFT_OUTPUT", X64_TEST_STEP_LIFT_OUTPUT;
   "X64_ARGV_STEP_LIFT_OUTPUT", X64_ARGV_STEP_LIFT_OUTPUT;
   "X64_W64_ADD_SUB_8", X64_W64_ADD_SUB_8;
   "X64_W64_SUB_ADD_8", X64_W64_SUB_ADD_8;
   "X64_W64_ADD_OFFSET_L", X64_W64_ADD_OFFSET_L;
   "X64_W64_ADD_OFFSET_R", X64_W64_ADD_OFFSET_R;
   "X64_LOAD8_EXT", X64_LOAD8_EXT;
   "X64_LEN_OPTION_TEXT", X64_LEN_OPTION_TEXT;
   "X64_ELF_EMBEDDED_OPTION_TEXT", X64_ELF_EMBEDDED_OPTION_TEXT;
   "X64_OPTION_SLICES", X64_OPTION_SLICES;
   "X64_DECODE_NUM_RESET_JOBS_NONE", X64_DECODE_NUM_RESET_JOBS_NONE;
   "X64_DECODE_EXTRA_RESET_JOBS", X64_DECODE_EXTRA_RESET_JOBS;
   "X64_JUMP_DIFFERENT_TARGET", X64_JUMP_DIFFERENT_TARGET;
   "X64_DECODE_JUMP_DIFFERENT", X64_DECODE_JUMP_DIFFERENT;
   "X64_DECODE_SKIP_PREFIX", X64_DECODE_SKIP_PREFIX;
   "X64_DECODE_PASS_DIGITS", X64_DECODE_PASS_DIGITS;
   "X64_DECODE_NUM_NULL_END_NONE", X64_DECODE_NUM_NULL_END_NONE;
   "X64_DECODE_EXTRA_NULL_END", X64_DECODE_EXTRA_NULL_END;
   "X64_DECODE_NUM_DECIMAL_BASE_NONE", X64_DECODE_NUM_DECIMAL_BASE_NONE;
   "X64_DECODE_EXTRA_DECIMAL_BASE", X64_DECODE_EXTRA_DECIMAL_BASE;
   "X64_PARSE_CALL_TARGET", X64_PARSE_CALL_TARGET;
   "X64_DECODE_PARSE_CALL", X64_DECODE_PARSE_CALL;
   "X64_MAIN_ARGV_RESULT_BRANCH", X64_MAIN_ARGV_RESULT_BRANCH;
   "X64_MAIN_PARSE_REQUEST", X64_MAIN_PARSE_REQUEST;
   "X64_POPPED_RET", X64_POPPED_RET;
   "X64_RET_FRAME_PRESERVES_BELOW", X64_RET_FRAME_PRESERVES_BELOW;
   "X64_LEN_PATH_TEXT", X64_LEN_PATH_TEXT;
   "X64_ELF_EMBEDDED_PATH_TEXT", X64_ELF_EMBEDDED_PATH_TEXT;
   "X64_PATH_SLICES", X64_PATH_SLICES;
   "X64_DECODE_SAVE_JOBS", X64_DECODE_SAVE_JOBS;
   "X64_DECODE_TEST_EBX", X64_DECODE_TEST_EBX;
   "X64_BAD_JOBS_TARGET", X64_BAD_JOBS_TARGET;
   "X64_DECODE_BAD_JOBS", X64_DECODE_BAD_JOBS;
   "X64_DECODE_ADVANCE_ARG", X64_DECODE_ADVANCE_ARG;
   "X64_DECODE_NUM_FINAL_COUNT_NONE", X64_DECODE_NUM_FINAL_COUNT_NONE;
   "X64_DECODE_EXTRA_FINAL_COUNT", X64_DECODE_EXTRA_FINAL_COUNT;
   "X64_WRONG_COUNT_TARGET", X64_WRONG_COUNT_TARGET;
   "X64_DECODE_WRONG_COUNT", X64_DECODE_WRONG_COUNT;
   "X64_DECODE_LOAD_PATH", X64_DECODE_LOAD_PATH;
   "X64_DECODE_PASS_PATH", X64_DECODE_PASS_PATH;
   "X64_DECODE_NUM_READ_ONLY_NONE", X64_DECODE_NUM_READ_ONLY_NONE;
   "X64_DECODE_EXTRA_READ_ONLY", X64_DECODE_EXTRA_READ_ONLY;
   "X64_DECODE_NUM_NO_VECTOR_NONE", X64_DECODE_NUM_NO_VECTOR_NONE;
   "X64_DECODE_EXTRA_NO_VECTOR", X64_DECODE_EXTRA_NO_VECTOR;
   "X64_OPEN_CALL_TARGET", X64_OPEN_CALL_TARGET;
   "X64_DECODE_OPEN_CALL", X64_DECODE_OPEN_CALL;
   "X64_TEST_NONPOSITIVE_CLE", X64_TEST_NONPOSITIVE_CLE;
   "X64_CMP32_NE_2", X64_CMP32_NE_2;
   "X64_DEC32_LOW_SUB_1", X64_DEC32_LOW_SUB_1;
   "X64_MAIN_JOB_BRANCH", X64_MAIN_JOB_BRANCH;
   "X64_MAIN_SHIFT_ARGS", X64_MAIN_SHIFT_ARGS;
   "X64_MAIN_COUNT_BRANCH", X64_MAIN_COUNT_BRANCH;
   "X64_MAIN_OPEN_CALL", X64_MAIN_OPEN_CALL;
   "X64_OPEN_CALL_REQUEST", X64_OPEN_CALL_REQUEST;
   "X64_MAIN_ROUTE_FROM_COUNT", X64_MAIN_ROUTE_FROM_COUNT;
   "X64_MAIN_ROUTE_WITHOUT_OPTION", X64_MAIN_ROUTE_WITHOUT_OPTION;
   "X64_MAIN_ROUTE_WITH_OPTION", X64_MAIN_ROUTE_WITH_OPTION ];;

let () =
  List.iter
    (fun (name, th) ->
      if hyp th <> [] || frees (concl th) <> [] then
        failwith ("Non-closed X64 numeric main argv/strtol theorem: " ^ name);
      Printf.printf "[X64 NUMERIC MAIN ARGV STRTOL VERIFIED] %s\n%!" name)
    x64_numeric_main_argv_strtol_theorems;
  if List.length (axioms ()) <> 3 then
    failwith "Unexpected HOL Light axiom count in x64_numeric_main_argv_strtol";;

