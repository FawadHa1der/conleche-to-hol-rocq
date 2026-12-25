(* ========================================================================= *)
(* x64_numeric_main_fstat.ml: Faithful HOL Light port of `X64MainFstat.v`    *)
(* and `X64MainOpenReturn.v` over genuine fixed-width `word64`/`byte8` and   *)
(* the concrete label-free x86-64 byte machine.                              *)
(*                                                                           *)
(* Proves the concrete `open` return -> `fstat@PLT` -> `fstat` return        *)
(* pipeline in `main` (31 concrete instruction bytes at `1498378 + bias`,    *)
(* ELF file offset `1494282`):                                               *)
(*   - `X64_MAIN_OPEN_BRANCH`: `TEST EAX,EAX`; `JS +1285` -> `1499671` on    *)
(*     negative 32-bit `fd`, or `1498386` on nonnegative `fd`.               *)
(*   - `X64_MAIN_SAVE_JOBS`: `MOV EBP,EAX` (zero-extending 32-bit `fd`);     *)
(*     `MOV [RSP+32],RBX` (spilling `jobs` to `sp + 40`).                    *)
(*   - `X64_MAIN_STAT_CALL`: `LEA RSI,[RSP+40]` (`sp + 48`); `MOV EDI,EAX`;  *)
(*     `CALL fstat@PLT` (`2633328 + bias`, return PC `1498405 + bias`).      *)
(*   - `X64_MAIN_STAT_BRANCH`: `TEST EAX,EAX`; `JNE +89` -> `1498498` on     *)
(*     `fstat` failure, or `1498409` on `fstat = 0`.                         *)
(*   - `X64_MAIN_OPEN_RETURN` & `X64_MAIN_STAT_RETURN`: full callee-return   *)
(*     compositions connecting Module 50's `x64_open_request` through        *)
(*     `fstat@PLT` into `main`'s file-size/mmap dispatcher at `1498409`.     *)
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
open X64_numeric_main_argv_strtol;;
open X64_numeric_main_boot;;

let step_eval_f = X64_numeric_output_tagged.step_eval_t;;
let tail_decode_eval_f = X64_numeric_output_tagged.tail_decode_eval_t;;
let unsigned_le_conv_f = X64_numeric_output_tagged.unsigned_le_conv_t;;

(* ------------------------------------------------------------------------- *)
(* Part 1: Concrete 31-byte `statText` & Decoders (`X64MainFstat.v`)         *)
(* ------------------------------------------------------------------------- *)
let x64_test_open  = new_definition `x64_test_open  : byte8 list = MAP B8 [133; 192]`;;
let x64_open_error = new_definition `x64_open_error : byte8 list = MAP B8 [15; 136; 5; 5; 0; 0]`;;
let x64_save_fd    = new_definition `x64_save_fd    : byte8 list = MAP B8 [137; 197]`;;
let x64_spill_jobs = new_definition `x64_spill_jobs : byte8 list = MAP B8 [72; 137; 92; 36; 32]`;;
let x64_buffer_ptr = new_definition `x64_buffer_ptr : byte8 list = MAP B8 [72; 141; 116; 36; 40]`;;
let x64_pass_fd    = new_definition `x64_pass_fd    : byte8 list = MAP B8 [137; 199]`;;
let x64_stat_call  = new_definition `x64_stat_call  : byte8 list = MAP B8 [232; 75; 81; 17; 0]`;;
let x64_test_stat  = new_definition `x64_test_stat  : byte8 list = MAP B8 [133; 192]`;;
let x64_stat_error = new_definition `x64_stat_error : byte8 list = MAP B8 [117; 89]`;;

let x64_stat_text = new_definition
 `x64_stat_text : byte8 list =
    APPEND x64_test_open
      (APPEND x64_open_error
        (APPEND x64_save_fd
          (APPEND x64_spill_jobs
            (APPEND x64_buffer_ptr
              (APPEND x64_pass_fd
                (APPEND x64_stat_call
                  (APPEND x64_test_stat x64_stat_error)))))))`;;

let x64_stat_at = new_definition
 `x64_stat_at (m:word64->byte8 option) (bias:num) <=>
    x64_bytes_at m (W64 (1498378 + bias)) x64_stat_text`;;

let x64_fd_word = new_definition
 `x64_fd_word (d:x64_data) : word64 = W64 (x64_low_reg d RAX)`;;

let x64_tested_rax = new_definition
 `x64_tested_rax (d:x64_data) (af:bool) : x64_data = x64_tested32 d RAX af`;;

let x64_jobs_slot = new_definition
 `x64_jobs_slot (d:x64_data) : word64 = w64_offset (x64_regs d RSP) 32`;;

let x64_stat_buffer = new_definition
 `x64_stat_buffer (d:x64_data) : word64 = w64_offset (x64_regs d RSP) 40`;;

let x64_spill_data = new_definition
 `x64_spill_data (d:x64_data) : x64_data =
    x64_set_mem d (x64_store 8 (x64_dmem d) (x64_jobs_slot d) (U64 (x64_regs d RBX)))`;;

let x64_stat_prepared = new_definition
 `x64_stat_prepared (d:x64_data) : x64_data =
    x64_spill_data (x64_set_reg d RBP (x64_fd_word d))`;;

let x64_stat_args = new_definition
 `x64_stat_args (d:x64_data) : x64_data =
    x64_set_reg (x64_set_reg d RSI (x64_stat_buffer d)) RDI (x64_fd_word d)`;;

let x64_stat_call_state = new_definition
 `x64_stat_call_state (bias:num) (d:x64_data) : x64_data =
    x64_call_state (x64_stat_args d) (W64 (1498405 + bias))`;;

let x64_fd_neg = new_definition
 `x64_fd_neg (d:x64_data) <=> 2147483648 <= x64_low_reg d RAX`;;

let X64_LEN_STAT_TEXT = prove
 (`LENGTH x64_stat_text = 31`,
  REWRITE_TAC[x64_stat_text; x64_test_open; x64_open_error; x64_save_fd; x64_spill_jobs;
              x64_buffer_ptr; x64_pass_fd; x64_stat_call; x64_test_stat; x64_stat_error;
              LENGTH_APPEND; LENGTH_MAP; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X64_ELF_EMBEDDED_STAT_TEXT = prove
 (`!f bias value old.
     elf_file_at f 1494282 x64_stat_text /\
     2642696 + bias < WORD64_MOD ==>
     x64_stat_at (elf_install_image f bias elf_checker_relocations value old) bias`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x64_stat_at] THEN
  SUBGOAL_THEN `W64 (1498378 + bias) = W64 ((1494282 + 4096) + bias)` SUBST1_TAC THENL
   [AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC X64_ELF_EMBEDDED_EXEC_SLICE THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[X64_LEN_STAT_TEXT] THEN CONV_TAC NUM_REDUCE_CONV]);;

let X64_STAT_SLICES = prove
 (`!m bias.
     x64_stat_at m bias ==>
     x64_bytes_at m (W64 (1498378 + bias)) x64_test_open /\
     x64_bytes_at m (W64 (1498380 + bias)) x64_open_error /\
     x64_bytes_at m (W64 (1498386 + bias)) x64_save_fd /\
     x64_bytes_at m (W64 (1498388 + bias)) x64_spill_jobs /\
     x64_bytes_at m (W64 (1498393 + bias)) x64_buffer_ptr /\
     x64_bytes_at m (W64 (1498398 + bias)) x64_pass_fd /\
     x64_bytes_at m (W64 (1498400 + bias)) x64_stat_call /\
     x64_bytes_at m (W64 (1498405 + bias)) x64_test_stat /\
     x64_bytes_at m (W64 (1498407 + bias)) x64_stat_error`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_stat_at; x64_stat_text; X64_BYTES_AT_APPEND; X64_W64_SITE_OFFSET] THEN
  REWRITE_TAC[x64_test_open; x64_open_error; x64_save_fd; x64_spill_jobs;
              x64_buffer_ptr; x64_pass_fd; x64_stat_call; x64_test_stat; LENGTH_MAP; LENGTH] THEN
  CONV_TAC (LAND_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM x64_test_open; GSYM x64_open_error; GSYM x64_save_fd; GSYM x64_spill_jobs;
              GSYM x64_buffer_ptr; GSYM x64_pass_fd; GSYM x64_stat_call; GSYM x64_test_stat] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_OPEN_ERROR_TARGET = prove
 (`!p tail.
     x64_numeric_target p (APPEND x64_open_error tail) =
     w64_add (w64_offset p 6) (W64 1285)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_open_error; MAP; APPEND; x64_numeric_target;
              U8_B8; BYTE8_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[x64_displacement_target; x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_f) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let X64_DECODE_OPEN_ERROR = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_open_error tail) = SOME (XJumpIf CS [], 6)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_open_error; MAP; APPEND] THEN
  step_eval_f [x64_decode_at] THEN
  step_eval_f [x64_relative_cond; x64_decode_cond; x64_relative] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv) THEN REWRITE_TAC[] THEN
  REWRITE_TAC[x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_f) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 15) (CONS (B8 136) (CONS (B8 5) (CONS (B8 5) (CONS (B8 0) (CONS (B8 0) tail)))))) =
     w64_add (w64_offset p 6) (W64 1285)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_open_error; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_OPEN_ERROR_TARGET));
    REWRITE_TAC[]]);;

let X64_DECODE_SAVE_FD = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_save_fd tail) =
     SOME (XMov32 (XReg RBP) (XReg RAX), 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_save_fd] THEN tail_decode_eval_f);;

let X64_DECODE_SPILL_JOBS = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_spill_jobs tail) =
     SOME (XMov64 (XMem (MK_addr RSP NONE (W64 32))) (XRM (XReg RBX)), 5)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_spill_jobs] THEN tail_decode_eval_f);;

let X64_DECODE_BUFFER_PTR = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_buffer_ptr tail) =
     SOME (XLea RSI (MK_addr RSP NONE (W64 40)), 5)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_buffer_ptr] THEN tail_decode_eval_f);;

let X64_DECODE_PASS_FD = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_pass_fd tail) =
     SOME (XMov32 (XReg RDI) (XReg RAX), 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_pass_fd] THEN tail_decode_eval_f);;

let X64_STAT_CALL_TARGET = prove
 (`!p tail.
     x64_numeric_target p (APPEND x64_stat_call tail) =
     w64_add (w64_offset p 5) (W64 1134923)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_stat_call; MAP; APPEND; x64_numeric_target;
              U8_B8; BYTE8_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[x64_displacement_target; x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_f) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let X64_DECODE_STAT_CALL = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_stat_call tail) = SOME (XCall [], 5)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_stat_call; MAP; APPEND] THEN
  step_eval_f [x64_decode_at] THEN
  step_eval_f [x64_relative] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv) THEN REWRITE_TAC[] THEN
  REWRITE_TAC[x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_f) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 232) (CONS (B8 75) (CONS (B8 81) (CONS (B8 17) (CONS (B8 0) tail))))) =
     w64_add (w64_offset p 5) (W64 1134923)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_stat_call; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_STAT_CALL_TARGET));
    REWRITE_TAC[]]);;

let X64_STAT_ERROR_TARGET = prove
 (`!p tail.
     x64_numeric_target p (APPEND x64_stat_error tail) =
     w64_add (w64_offset p 2) (W64 89)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_stat_error; MAP; APPEND; x64_numeric_target;
              U8_B8; BYTE8_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[x64_displacement_target; x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_f) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let X64_DECODE_STAT_ERROR = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_stat_error tail) = SOME (XJumpIf CNE [], 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_stat_error; MAP; APPEND] THEN
  step_eval_f [x64_decode_at] THEN
  step_eval_f [x64_relative_cond; x64_decode_cond; x64_relative] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv) THEN REWRITE_TAC[] THEN
  REWRITE_TAC[x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_f) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 117) (CONS (B8 89) tail)) =
     w64_add (w64_offset p 2) (W64 89)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_stat_error; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_STAT_ERROR_TARGET));
    REWRITE_TAC[]]);;

let X64_TEST_SIGN_CS = prove
 (`!d af. x64_test_cond CS (x64_stat (x64_tested_rax d af)) <=> x64_fd_neg d`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_tested_rax; x64_tested32; x64_set_flags; x64_stat; x64_test_cond;
              x64_flags32; fl_sf; x64_fd_neg; x64_low_reg; x64_lo32; MOD_MOD_REFL]);;

(* 32-bit `MOV r32, EAX` zero-extends low 32 bits to `x64_fd_word d` *)
let X64_MOV32_REG_EAX = prove
 (`!d r k.
     x64_read_rm_all 4 d (XReg RAX) (\v d'. x64_write_rm_all 4 d' (XReg r) v k) <=>
     k (x64_set_reg d r (x64_fd_word d))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_read_rm_all; x64_write_rm_all; x64_fd_word; x64_low_reg; x64_lo32] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  SUBGOAL_THEN `bytes_modulus 4 = 4294967296` SUBST1_TAC THENL
   [REWRITE_TAC[num_CONV `4`; num_CONV `3`; num_CONV `2`; ONE; bytes_modulus] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `U64 (x64_regs d RAX) MOD 4294967296 < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `4294967296` THEN CONJ_TAC THENL
     [REWRITE_TAC[MOD_LT_EQ] THEN CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[U64_W64] THEN ASM_SIMP_TAC[MOD_LT] THEN REWRITE_TAC[MOD_MOD_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Part 2: Concrete Step Lemmas (`X64MainFstat.v`)                           *)
(* ------------------------------------------------------------------------- *)
let X64_MAIN_OPEN_BRANCH = prove
 (`!bias d Q.
     x64_stat_at (x64_dmem d) bias /\
     (!af. Q (MK_x64_state (x64_tested_rax d af)
                (W64 ((if x64_fd_neg d then 1499671 else 1498386) + bias)))) ==>
     x64_terminates x64_argv_step Q (MK_x64_state d (W64 (1498378 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC (MATCH_MP X64_STAT_SLICES (ASSUME `x64_stat_at (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC X64_ARGV_TERMINATES_LIFT_TEST THEN
  (* Step 1: TEST EAX, EAX *)
  MATCH_MP_TAC X64_TEST32_STEP THEN
  MAP_EVERY EXISTS_TAC [`B8 192`; `RAX`] THEN
  REPEAT CONJ_TAC THENL
   [ACCEPT_TAC X64_DECODE_TEST_EAX;
    MP_TAC (ASSUME `x64_bytes_at (x64_dmem d) (W64 (1498378 + bias)) x64_test_open`) THEN
    REWRITE_TAC[x64_test_open; MAP];
    ALL_TAC] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  X_GEN_TAC `af:bool` THEN REWRITE_TAC[GSYM x64_tested_rax] THEN
  (* Step 2: JS +1285 -> 1499671 or 1498386 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_TEST_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_TEST_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r2. x64_current_bytes (x64_dmem (x64_tested_rax d af)) (W64 (1498380 + bias)) 15 =
                     APPEND x64_open_error r2`
    (X_CHOOSE_THEN `r2:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [REWRITE_TAC[x64_tested_rax; x64_tested32; X64_DMEM_SET_FLAGS] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_open_error; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_OPEN_ERROR; X64_OPEN_ERROR_TARGET; x64_interp_all;
                  X64_W64_SITE_OFFSET; W64_ADD_W64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  SUBGOAL_THEN `1498380 + 6 = 1498386` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `(1498386 + bias) + 1285 = 1499671 + bias` SUBST1_TAC THENL
   [SUBGOAL_THEN `(1498386 + bias) + 1285 = (1498386 + 1285) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[X64_TEST_SIGN_CS] THEN
  COND_CASES_TAC THEN MATCH_MP_TAC X64_TERMINATES_BASE THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `af:bool`) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC);;

let X64_MAIN_SAVE_JOBS = prove
 (`!bias d spillOld Q.
     x64_stat_at (x64_dmem d) bias /\
     x64_load 8 (x64_dmem d) (x64_jobs_slot d) = SOME spillOld /\
     Q (MK_x64_state (x64_stat_prepared d) (W64 (1498393 + bias))) ==>
     x64_terminates x64_argv_step Q (MK_x64_state d (W64 (1498386 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (MATCH_MP X64_STAT_SLICES (ASSUME `x64_stat_at (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* Step 1: MOV EBP, EAX *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_ARGV_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_ARGV_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r1. x64_current_bytes (x64_dmem d) (W64 (1498386 + bias)) 15 = APPEND x64_save_fd r1`
    (X_CHOOSE_THEN `r1:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[x64_save_fd; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_SAVE_FD; x64_interp_all; X64_MOV32_REG_EAX; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  ABBREV_TAC `d1 = x64_set_reg d RBP (x64_fd_word d)` THEN
  (* Step 2: MOV [RSP+32], RBX *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_ARGV_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_ARGV_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r2. x64_current_bytes (x64_dmem d1) (W64 (1498388 + bias)) 15 = APPEND x64_spill_jobs r2`
    (X_CHOOSE_THEN `r2:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "d1" THEN REWRITE_TAC[X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_spill_jobs; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_SPILL_JOBS; x64_interp_all; x64_read_op_all; X64_READ_REG64;
                  x64_write_rm_all; x64_write_mem_all; x64_eval_addr; U64_W64; WORD64_MOD;
                  ADD_CLAUSES; X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM w64_offset; GSYM x64_jobs_slot] THEN
  SUBGOAL_THEN `x64_load 8 (x64_dmem d1) (x64_jobs_slot d1) = SOME spillOld` SUBST1_TAC THENL
   [EXPAND_TAC "d1" THEN REWRITE_TAC[x64_jobs_slot; X64_DMEM_SET_REG; X64_REGS_SET_REG;
                                     distinctness "reg16"] THEN
    REWRITE_TAC[GSYM x64_jobs_slot] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[GSYM x64_spill_data] THEN
  EXPAND_TAC "d1" THEN REWRITE_TAC[GSYM x64_stat_prepared] THEN
  MATCH_MP_TAC X64_TERMINATES_BASE THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_MAIN_STAT_CALL = prove
 (`!bias d slotOld Q.
     x64_stat_at (x64_dmem d) bias /\
     x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME slotOld /\
     Q (MK_x64_state (x64_stat_call_state bias d) (W64 (2633328 + bias))) ==>
     x64_terminates x64_argv_step Q (MK_x64_state d (W64 (1498393 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (MATCH_MP X64_STAT_SLICES (ASSUME `x64_stat_at (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* Step 1: LEA RSI, [RSP+40] *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_ARGV_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_ARGV_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r1. x64_current_bytes (x64_dmem d) (W64 (1498393 + bias)) 15 = APPEND x64_buffer_ptr r1`
    (X_CHOOSE_THEN `r1:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[x64_buffer_ptr; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_BUFFER_PTR; x64_interp_all; x64_eval_addr; U64_W64; WORD64_MOD;
                  ADD_CLAUSES; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM w64_offset; GSYM x64_stat_buffer] THEN
  ABBREV_TAC `d1 = x64_set_reg d RSI (x64_stat_buffer d)` THEN
  (* Step 2: MOV EDI, EAX *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_ARGV_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_ARGV_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r2. x64_current_bytes (x64_dmem d1) (W64 (1498398 + bias)) 15 = APPEND x64_pass_fd r2`
    (X_CHOOSE_THEN `r2:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "d1" THEN REWRITE_TAC[X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_pass_fd; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_PASS_FD; x64_interp_all; X64_MOV32_REG_EAX; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `x64_set_reg d1 RDI (x64_fd_word d1) = x64_stat_args d` SUBST1_TAC THENL
   [EXPAND_TAC "d1" THEN REWRITE_TAC[x64_stat_args; x64_fd_word; x64_low_reg; X64_REGS_SET_REG;
                                     distinctness "reg16"];
    ALL_TAC] THEN
  (* Step 3: CALL fstat@PLT -> 2633328 + bias *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_ARGV_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_ARGV_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r3. x64_current_bytes (x64_dmem (x64_stat_args d)) (W64 (1498400 + bias)) 15 =
                     APPEND x64_stat_call r3`
    (X_CHOOSE_THEN `r3:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [REWRITE_TAC[x64_stat_args; X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_stat_call; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_STAT_CALL; X64_STAT_CALL_TARGET; x64_interp_all;
                  x64_write_mem_all; X64_W64_SITE_OFFSET; W64_ADD_W64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  SUBGOAL_THEN `1498400 + 5 = 1498405` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `(1498405 + bias) + 1134923 = 2633328 + bias` SUBST1_TAC THENL
   [SUBGOAL_THEN `(1498405 + bias) + 1134923 = (1498405 + 1134923) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[X64_DMEM_SET_REG] THEN
  SUBGOAL_THEN
    `x64_load 8 (x64_dmem (x64_stat_args d))
       (w64_sub (x64_regs (x64_stat_args d) RSP) (W64 8)) = SOME slotOld` SUBST1_TAC THENL
   [REWRITE_TAC[x64_stat_args; X64_DMEM_SET_REG; X64_REGS_SET_REG; distinctness "reg16"] THEN
    REWRITE_TAC[GSYM x64_call_sp] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[GSYM x64_call_sp] THEN REWRITE_TAC[GSYM x64_call_state] THEN
  REWRITE_TAC[GSYM x64_stat_call_state] THEN
  MATCH_MP_TAC X64_TERMINATES_BASE THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_MAIN_STAT_BRANCH = prove
 (`!bias d Q.
     x64_stat_at (x64_dmem d) bias /\
     (!af. Q (MK_x64_state (x64_tested_rax d af)
                (W64 ((if ~(x64_low_reg d RAX = 0) then 1498498 else 1498409) + bias)))) ==>
     x64_terminates x64_argv_step Q (MK_x64_state d (W64 (1498405 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC (MATCH_MP X64_STAT_SLICES (ASSUME `x64_stat_at (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC X64_ARGV_TERMINATES_LIFT_TEST THEN
  (* Step 1: TEST EAX, EAX *)
  MATCH_MP_TAC X64_TEST32_STEP THEN
  MAP_EVERY EXISTS_TAC [`B8 192`; `RAX`] THEN
  REPEAT CONJ_TAC THENL
   [ACCEPT_TAC X64_DECODE_TEST_EAX;
    MP_TAC (ASSUME `x64_bytes_at (x64_dmem d) (W64 (1498405 + bias)) x64_test_stat`) THEN
    REWRITE_TAC[x64_test_stat; MAP];
    ALL_TAC] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  X_GEN_TAC `af:bool` THEN REWRITE_TAC[GSYM x64_tested_rax] THEN
  (* Step 2: JNE +89 -> 1498498 or 1498409 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_TEST_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_TEST_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r2. x64_current_bytes (x64_dmem (x64_tested_rax d af)) (W64 (1498407 + bias)) 15 =
                     APPEND x64_stat_error r2`
    (X_CHOOSE_THEN `r2:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [REWRITE_TAC[x64_tested_rax; x64_tested32; X64_DMEM_SET_FLAGS] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_stat_error; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_STAT_ERROR; X64_STAT_ERROR_TARGET; x64_interp_all;
                  X64_W64_SITE_OFFSET; W64_ADD_W64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  SUBGOAL_THEN `1498407 + 2 = 1498409` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `(1498409 + bias) + 89 = 1498498 + bias` SUBST1_TAC THENL
   [SUBGOAL_THEN `(1498409 + bias) + 89 = (1498409 + 89) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_tested_rax; X64_TESTED32_NE] THEN REWRITE_TAC[GSYM x64_tested_rax] THEN
  COND_CASES_TAC THEN MATCH_MP_TAC X64_TERMINATES_BASE THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `af:bool`) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Part 3: `X64MainOpenReturn.v` — `open` Return -> `fstat@PLT` -> Return    *)
(* ------------------------------------------------------------------------- *)
let x64_open_frame = new_definition
 `x64_open_frame (bias:num) (sent:x64_data) (stop:x64_data) (p:word64) <=>
    x64_ret_frame bias sent stop p /\
    x64_regs stop RBX = x64_regs sent RBX /\
    x64_regs stop R12 = x64_regs sent R12`;;

let x64_fstat_request = new_definition
 `x64_fstat_request (bias:num) (sp:num) (jobs:word64) (path:word64) (desc:word64) (out:x64_data) <=>
    x64_regs out RDI = desc /\
    x64_regs out RBP = desc /\
    x64_regs out RSI = W64 (sp + 48) /\
    x64_regs out R12 = path /\
    x64_regs out RSP = W64 sp /\
    x64_load 8 (x64_dmem out) (x64_regs out RSP) = SOME (U64 (W64 (1498405 + bias))) /\
    x64_load 8 (x64_dmem out) (W64 (sp + 40)) = SOME (U64 jobs)`;;

let x64_fstat_frame = new_definition
 `x64_fstat_frame (bias:num) (sp:num) (sent:x64_data) (stop:x64_data) (p:word64) <=>
    x64_ret_frame bias sent stop p /\
    x64_regs stop RBP = x64_regs sent RBP /\
    x64_regs stop R12 = x64_regs sent R12 /\
    x64_load 8 (x64_dmem stop) (W64 (sp + 40)) = x64_load 8 (x64_dmem sent) (W64 (sp + 40))`;;

let X64_MAIN_OPEN_RETURN = prove
 (`!bias sp jobs path sent stop p.
     2642696 + bias <= sp /\
     sp + 48 < WORD64_MOD /\
     x64_stat_at (x64_dmem sent) bias /\
     x64_open_request bias sp jobs path sent /\
     x64_open_frame bias sent stop p ==>
     (x64_fd_neg stop ==>
      x64_terminates x64_argv_step (\u. x64_pc u = W64 (1499671 + bias))
        (MK_x64_state stop p)) /\
     (~(x64_fd_neg stop) ==>
      (?v. x64_load 8 (x64_dmem stop) (W64 (sp + 40)) = SOME v) ==>
      x64_terminates x64_argv_step
        (\u. x64_pc u = W64 (2633328 + bias) /\
             x64_fstat_request bias sp jobs path (x64_fd_word stop) (x64_machine u) /\
             x64_dmem (x64_machine u) =
               x64_store 8 (x64_store 8 (x64_dmem stop) (W64 (sp + 40)) (U64 jobs))
                 (W64 sp) (U64 (W64 (1498405 + bias))))
        (MK_x64_state stop p))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_open_request; x64_open_frame] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))))) THEN
  SUBGOAL_THEN `x64_stat_at (x64_dmem stop) bias` ASSUME_TAC THENL
   [REWRITE_TAC[x64_stat_at] THEN MATCH_MP_TAC X64_RET_FRAME_PRESERVES_BELOW THEN
    EXISTS_TAC `sent:x64_data` THEN EXISTS_TAC `p:word64` THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MP_TAC (ASSUME `x64_stat_at (x64_dmem sent) bias`) THEN REWRITE_TAC[x64_stat_at];
      REWRITE_TAC[X64_LEN_STAT_TEXT] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  (* Shared 3-step prefix: RET -> TEST EAX,EAX -> JS *)
  SUBGOAL_THEN
    `x64_terminates x64_argv_step
       (\u. ?af. u = MK_x64_state (x64_tested_rax (x64_ret_data stop) af)
                       (W64 ((if x64_fd_neg stop then 1499671 else 1498386) + bias)) /\
                 x64_call_sp (x64_ret_data stop) = W64 sp /\
                 x64_regs (x64_ret_data stop) RSP = W64 (sp + 8) /\
                 x64_load 8 (x64_dmem stop) (W64 sp) = SOME (U64 (W64 (1498378 + bias))))
       (MK_x64_state stop p)` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_TERMINATES_BIND THEN
    EXISTS_TAC `\u. u = MK_x64_state (x64_ret_data stop) (W64 (1498378 + bias)) /\
                    x64_call_sp (x64_ret_data stop) = W64 sp /\
                    x64_regs (x64_ret_data stop) RSP = W64 (sp + 8) /\
                    x64_load 8 (x64_dmem stop) (W64 sp) = SOME (U64 (W64 (1498378 + bias)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC X64_ARGV_TERMINATES_LIFT_TEST THEN
      MATCH_MP_TAC (SPECL [`bias:num`; `sent:x64_data`; `stop:x64_data`; `p:word64`;
                           `W64 (1498378 + bias)`] X64_POPPED_RET) THEN
      REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
      BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
      REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
      REWRITE_TAC[x64_ret_data; X64_REGS_SET_REG] THEN
      MP_TAC (REWRITE_RULE[x64_ret_frame] (ASSUME `x64_ret_frame bias sent stop p`)) THEN
      DISCH_THEN (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 SUBST1_TAC (K ALL_TAC))) THEN
      ASM_REWRITE_TAC[W64_ADD_W64];
      X_GEN_TAC `u0:x64_state` THEN BETA_TAC THEN
      DISCH_THEN (CONJUNCTS_THEN2 SUBST1_TAC (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
      MATCH_MP_TAC X64_MAIN_OPEN_BRANCH THEN CONJ_TAC THENL
       [REWRITE_TAC[x64_ret_data; X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `af:bool` THEN BETA_TAC THEN
        SUBGOAL_THEN `x64_fd_neg (x64_ret_data stop) <=> x64_fd_neg stop` SUBST1_TAC THENL
         [REWRITE_TAC[x64_fd_neg; x64_low_reg; x64_ret_data; X64_REGS_SET_REG; distinctness "reg16"];
          ALL_TAC] THEN
        EXISTS_TAC `af:bool` THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [(* Negative fd -> 1499671 + bias *)
    DISCH_TAC THEN
    MATCH_MP_TAC X64_TERMINATES_BIND THEN
    EXISTS_TAC
      `\u. ?af. u = MK_x64_state (x64_tested_rax (x64_ret_data stop) af)
                      (W64 ((if x64_fd_neg stop then 1499671 else 1498386) + bias)) /\
                x64_call_sp (x64_ret_data stop) = W64 sp /\
                x64_regs (x64_ret_data stop) RSP = W64 (sp + 8) /\
                x64_load 8 (x64_dmem stop) (W64 sp) = SOME (U64 (W64 (1498378 + bias)))` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `u1:x64_state` THEN BETA_TAC THEN
    DISCH_THEN (X_CHOOSE_THEN `af:bool` (CONJUNCTS_THEN2 SUBST1_TAC (K ALL_TAC))) THEN
    MATCH_MP_TAC X64_TERMINATES_BASE THEN BETA_TAC THEN ASM_REWRITE_TAC[x64_pc];
    (* Nonnegative fd -> save_jobs -> stat_call -> fstat@PLT *)
    DISCH_TAC THEN DISCH_THEN (X_CHOOSE_THEN `spillOld:num` ASSUME_TAC) THEN
    MATCH_MP_TAC X64_TERMINATES_BIND THEN
    EXISTS_TAC
      `\u. ?af. u = MK_x64_state (x64_tested_rax (x64_ret_data stop) af)
                      (W64 ((if x64_fd_neg stop then 1499671 else 1498386) + bias)) /\
                x64_call_sp (x64_ret_data stop) = W64 sp /\
                x64_regs (x64_ret_data stop) RSP = W64 (sp + 8) /\
                x64_load 8 (x64_dmem stop) (W64 sp) = SOME (U64 (W64 (1498378 + bias)))` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `u1:x64_state` THEN BETA_TAC THEN
    DISCH_THEN (X_CHOOSE_THEN `af:bool` (CONJUNCTS_THEN2 SUBST1_TAC (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `dt = x64_tested_rax (x64_ret_data stop) af` THEN
    SUBGOAL_THEN
      `x64_dmem dt = x64_dmem stop /\
       x64_regs dt RSP = W64 (sp + 8) /\
       x64_call_sp dt = W64 sp /\
       x64_regs dt RBX = jobs /\
       x64_regs dt R12 = path /\
       x64_fd_word dt = x64_fd_word stop /\
       x64_jobs_slot dt = W64 (sp + 40) /\
       x64_stat_buffer dt = W64 (sp + 48)`
      (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
     [EXPAND_TAC "dt" THEN
      REWRITE_TAC[x64_tested_rax; x64_tested32; x64_call_sp; x64_fd_word; x64_low_reg;
                  x64_jobs_slot; x64_stat_buffer; X64_DMEM_SET_FLAGS; X64_REGS_SET_FLAGS] THEN
      REWRITE_TAC[GSYM x64_call_sp] THEN ASM_REWRITE_TAC[X64_W64_OFFSET_W64] THEN
      REWRITE_TAC[x64_ret_data; X64_DMEM_SET_REG; X64_REGS_SET_REG; distinctness "reg16"] THEN
      ASM_REWRITE_TAC[GSYM ADD_ASSOC] THEN
      CONJ_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    MATCH_MP_TAC X64_TERMINATES_BIND THEN
    EXISTS_TAC `\u. u = MK_x64_state (x64_stat_prepared dt) (W64 (1498393 + bias))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC X64_MAIN_SAVE_JOBS THEN EXISTS_TAC `spillOld:num` THEN
      BETA_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `u2:x64_state` THEN BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
      `x64_dmem (x64_stat_prepared dt) = x64_store 8 (x64_dmem stop) (W64 (sp + 40)) (U64 jobs)`
      ASSUME_TAC THENL
     [REWRITE_TAC[x64_stat_prepared; x64_spill_data; x64_jobs_slot; X64_DMEM_SET_MEM;
                  X64_DMEM_SET_REG; X64_REGS_SET_REG; distinctness "reg16"] THEN
      REWRITE_TAC[GSYM x64_jobs_slot] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC X64_MAIN_STAT_CALL THEN
    EXISTS_TAC `U64 (W64 (1498378 + bias))` THEN
    REPEAT CONJ_TAC THENL
     [(* stat_at preserved across spill at sp + 40 *)
      ASM_REWRITE_TAC[x64_stat_at] THEN MATCH_MP_TAC X64_STORE_DISJOINT_BYTES_BELOW THEN
      REPEAT CONJ_TAC THENL
       [MP_TAC (ASSUME `x64_stat_at (x64_dmem stop) bias`) THEN REWRITE_TAC[x64_stat_at];
        REWRITE_TAC[X64_LEN_STAT_TEXT] THEN CONV_TAC NUM_REDUCE_CONV;
        MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `sp:num` THEN ASM_REWRITE_TAC[LE_ADD];
        SUBGOAL_THEN `(sp + 40) + 8 = sp + 48` SUBST1_TAC THENL
         [REWRITE_TAC[GSYM ADD_ASSOC] THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
          FIRST_ASSUM ACCEPT_TAC]];
      (* load 8 at call_sp preserved across disjoint spill at sp + 40 *)
      SUBGOAL_THEN `x64_call_sp (x64_stat_prepared dt) = W64 sp` SUBST1_TAC THENL
       [REWRITE_TAC[x64_stat_prepared; x64_spill_data; x64_call_sp; X64_REGS_SET_MEM;
                    X64_REGS_SET_REG; distinctness "reg16"] THEN
        REWRITE_TAC[GSYM x64_call_sp] THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[GSYM x64_seed] THEN
      TRANS_TAC EQ_TRANS `x64_load 8 (x64_dmem stop) (W64 sp)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC X64_SEED_LOCAL_DISJOINT THEN REPEAT CONJ_TAC THENL
         [SUBGOAL_THEN `(sp + 40) + 8 = sp + 48` SUBST1_TAC THENL
           [REWRITE_TAC[GSYM ADD_ASSOC] THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
            FIRST_ASSUM ACCEPT_TAC];
          MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 48` THEN
          ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
          DISJ2_TAC THEN REWRITE_TAC[LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV];
        FIRST_ASSUM ACCEPT_TAC];
      (* Postcondition at fstat@PLT *)
      BETA_TAC THEN REWRITE_TAC[x64_pc; x64_machine; x64_fstat_request; x64_stat_call_state;
                                x64_call_state; x64_stat_args; x64_stat_buffer; x64_fd_word;
                                x64_low_reg] THEN
      SUBGOAL_THEN
        `x64_regs (x64_stat_prepared dt) RBP = x64_fd_word stop /\
         x64_regs (x64_stat_prepared dt) R12 = path /\
         x64_regs (x64_stat_prepared dt) RSP = W64 (sp + 8) /\
         x64_regs (x64_stat_prepared dt) RAX = x64_regs dt RAX /\
         x64_call_sp (x64_stat_prepared dt) = W64 sp`
        (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
       [REWRITE_TAC[x64_stat_prepared; x64_spill_data; x64_call_sp; X64_REGS_SET_MEM;
                    X64_REGS_SET_REG; distinctness "reg16"] THEN
        REWRITE_TAC[GSYM x64_call_sp] THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[X64_REGS_SET_REG; X64_REGS_SET_MEM; X64_DMEM_SET_REG; X64_DMEM_SET_MEM;
                  x64_call_sp; distinctness "reg16"] THEN
      REWRITE_TAC[GSYM x64_call_sp] THEN ASM_REWRITE_TAC[X64_LOAD_STORE_WORD] THEN
      REWRITE_TAC[GSYM x64_low_reg; GSYM x64_fd_word; GSYM x64_stat_buffer] THEN
      ASM_REWRITE_TAC[X64_W64_OFFSET_W64; GSYM ADD_ASSOC] THEN
      CONJ_TAC THENL
       [AP_TERM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
        REWRITE_TAC[GSYM x64_seed] THEN
        TRANS_TAC EQ_TRANS `x64_load 8 (x64_seed (x64_dmem stop) (sp + 40) jobs) (W64 (sp + 40))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC X64_SEED_LOCAL_DISJOINT THEN REPEAT CONJ_TAC THENL
           [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 48` THEN
            ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
            SUBGOAL_THEN `(sp + 40) + 8 = sp + 48` SUBST1_TAC THENL
             [REWRITE_TAC[GSYM ADD_ASSOC] THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
              FIRST_ASSUM ACCEPT_TAC];
            DISJ1_TAC THEN REWRITE_TAC[LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV];
          REWRITE_TAC[X64_SEED_READ]]]]]);;

let X64_MAIN_STAT_RETURN = prove
 (`!bias sp jobs path desc sent stop p.
     x64_stat_at (x64_dmem sent) bias /\
     x64_fstat_request bias sp jobs path desc sent /\
     x64_fstat_frame bias sp sent stop p ==>
     x64_terminates x64_argv_step
       (\u. ?af. u = MK_x64_state (x64_tested_rax (x64_ret_data stop) af)
                       (W64 ((if ~(x64_low_reg stop RAX = 0) then 1498498 else 1498409) + bias)) /\
                 x64_regs (x64_machine u) RBP = desc /\
                 x64_regs (x64_machine u) R12 = path /\
                 x64_regs (x64_machine u) RSP = W64 (sp + 8) /\
                 x64_load 8 (x64_dmem (x64_machine u)) (W64 (sp + 40)) = SOME (U64 jobs) /\
                 x64_dmem (x64_machine u) = x64_dmem stop /\
                 x64_load 8 (x64_dmem (x64_machine u)) (x64_call_sp (x64_machine u)) =
                   SOME (U64 (W64 (1498405 + bias))))
       (MK_x64_state stop p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_fstat_request; x64_fstat_frame] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
  SUBGOAL_THEN `x64_stat_at (x64_dmem stop) bias` ASSUME_TAC THENL
   [REWRITE_TAC[x64_stat_at] THEN MATCH_MP_TAC X64_RET_FRAME_PRESERVES_BELOW THEN
    EXISTS_TAC `sent:x64_data` THEN EXISTS_TAC `p:word64` THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MP_TAC (ASSUME `x64_stat_at (x64_dmem sent) bias`) THEN REWRITE_TAC[x64_stat_at];
      REWRITE_TAC[X64_LEN_STAT_TEXT] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  MATCH_MP_TAC X64_TERMINATES_BIND THEN
  EXISTS_TAC `\u. u = MK_x64_state (x64_ret_data stop) (W64 (1498405 + bias)) /\
                  x64_call_sp (x64_ret_data stop) = W64 sp /\
                  x64_regs (x64_ret_data stop) RSP = W64 (sp + 8) /\
                  x64_load 8 (x64_dmem stop) (W64 sp) = SOME (U64 (W64 (1498405 + bias)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_ARGV_TERMINATES_LIFT_TEST THEN
    MATCH_MP_TAC (SPECL [`bias:num`; `sent:x64_data`; `stop:x64_data`; `p:word64`;
                         `W64 (1498405 + bias)`] X64_POPPED_RET) THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[x64_ret_data; X64_REGS_SET_REG] THEN
    MP_TAC (REWRITE_RULE[x64_ret_frame] (ASSUME `x64_ret_frame bias sent stop p`)) THEN
    DISCH_THEN (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 SUBST1_TAC (K ALL_TAC))) THEN
    ASM_REWRITE_TAC[W64_ADD_W64];
    ALL_TAC] THEN
  X_GEN_TAC `u0:x64_state` THEN BETA_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 SUBST1_TAC (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  MATCH_MP_TAC X64_MAIN_STAT_BRANCH THEN CONJ_TAC THENL
   [REWRITE_TAC[x64_ret_data; X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `af:bool` THEN BETA_TAC THEN EXISTS_TAC `af:bool` THEN
    SUBGOAL_THEN `x64_low_reg (x64_ret_data stop) RAX = x64_low_reg stop RAX` SUBST1_TAC THENL
     [REWRITE_TAC[x64_low_reg; x64_ret_data; X64_REGS_SET_REG; distinctness "reg16"]; ALL_TAC] THEN
    REWRITE_TAC[x64_machine; x64_tested_rax; x64_tested32; x64_call_sp;
                X64_REGS_SET_FLAGS; X64_DMEM_SET_FLAGS] THEN
    REWRITE_TAC[GSYM x64_call_sp] THEN ASM_REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[x64_ret_data; X64_REGS_SET_REG; X64_DMEM_SET_REG; distinctness "reg16"]]);;

(* ------------------------------------------------------------------------- *)
(* Closedness and axiom self-audit                                           *)
(* ------------------------------------------------------------------------- *)
let x64_numeric_main_fstat_theorems =
 [ "X64_LEN_STAT_TEXT", X64_LEN_STAT_TEXT;
   "X64_ELF_EMBEDDED_STAT_TEXT", X64_ELF_EMBEDDED_STAT_TEXT;
   "X64_STAT_SLICES", X64_STAT_SLICES;
   "X64_OPEN_ERROR_TARGET", X64_OPEN_ERROR_TARGET;
   "X64_DECODE_OPEN_ERROR", X64_DECODE_OPEN_ERROR;
   "X64_DECODE_SAVE_FD", X64_DECODE_SAVE_FD;
   "X64_DECODE_SPILL_JOBS", X64_DECODE_SPILL_JOBS;
   "X64_DECODE_BUFFER_PTR", X64_DECODE_BUFFER_PTR;
   "X64_DECODE_PASS_FD", X64_DECODE_PASS_FD;
   "X64_STAT_CALL_TARGET", X64_STAT_CALL_TARGET;
   "X64_DECODE_STAT_CALL", X64_DECODE_STAT_CALL;
   "X64_STAT_ERROR_TARGET", X64_STAT_ERROR_TARGET;
   "X64_DECODE_STAT_ERROR", X64_DECODE_STAT_ERROR;
   "X64_TEST_SIGN_CS", X64_TEST_SIGN_CS;
   "X64_MOV32_REG_EAX", X64_MOV32_REG_EAX;
   "X64_MAIN_OPEN_BRANCH", X64_MAIN_OPEN_BRANCH;
   "X64_MAIN_SAVE_JOBS", X64_MAIN_SAVE_JOBS;
   "X64_MAIN_STAT_CALL", X64_MAIN_STAT_CALL;
   "X64_MAIN_STAT_BRANCH", X64_MAIN_STAT_BRANCH;
   "X64_MAIN_OPEN_RETURN", X64_MAIN_OPEN_RETURN;
   "X64_MAIN_STAT_RETURN", X64_MAIN_STAT_RETURN ];;

let () =
  List.iter
    (fun (name, th) ->
      if hyp th <> [] || frees (concl th) <> [] then
        failwith ("Non-closed X64 numeric main fstat theorem: " ^ name);
      Printf.printf "[X64 NUMERIC MAIN FSTAT VERIFIED] %s\n%!" name)
    x64_numeric_main_fstat_theorems;
  if List.length (axioms ()) <> 3 then
    failwith "Unexpected HOL Light axiom count in x64_numeric_main_fstat";;
