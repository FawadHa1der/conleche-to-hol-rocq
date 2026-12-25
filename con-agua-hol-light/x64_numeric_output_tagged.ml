(* ========================================================================= *)
(* x64_numeric_output_tagged.ml: Faithful HOL Light port of                  *)
(* `X64OutputReason.v`, `X64OutputTable.v`, `X64OutputTagged.v`,             *)
(* `X64OutputBoundary.v`, and full 4-path `X64PLTDispatch.v` over genuine    *)
(* fixed-width `word64`/`byte8` and the concrete label-free x86-64 machine.  *)
(*                                                                           *)
(* Proves (zero-MESON, exact 3 HOL Light axioms):                            *)
(*   - Part 1: Exact byte slicing of all 28 remaining tagged-path rows of    *)
(*     `x64_output_text` (`1499896`..`1500027`), plus exact fixed-width      *)
(*     bitmask (`AND EAX, 3` -> `U64 x MOD 4`), shift (`SHR RCX, 2` ->       *)
(*     `U64 x DIV 4`), unsigned above (`CMP RDI, 639` + `JA` <->             *)
(*     `639 < U64 x`), 32-bit class compare (`CMP EAX, 2/1` for tag < 4),    *)
(*     and `MOVSXD` table address `[RSI + RCX*4]` arithmetic.                *)
(*   - Part 2: Concrete byte decodings for all remaining post-guard          *)
(*     instructions (`MOV EAX, EDI`, `AND EAX, 3`, `MOV RCX, RDI`,           *)
(*     `SHR RCX, 2`, `CMP RDI, 639`, `JA +16`, `LEA RSI, table`,             *)
(*     `MOVSXD RDX, [RSI + RCX*4]`, `ADD RDX, RSI`, `JMP +7`,                *)
(*     `LEA RDX, unknown`, `TEST RCX, RCX`, `LEA RCX, ""`, `LEA RSI, ": "`,  *)
(*     `CMOVE RSI, RCX`, `CMP EAX, 2`, `JE +26`, `CMP EAX, 1`, `JNE +42`,    *)
(*     and the reject/decline/error `LEA RDI` + `CALL printf@PLT` triplets). *)
(*   - Part 3 (`X64OutputReason.v`, `X64OutputTable.v`): 6-step tag/reason   *)
(*     decoding (`X64_OUTPUT_INDEX_RUN`) and bounded signed table lookup vs  *)
(*     unknown fallback (`X64_OUTPUT_MESSAGE_RUN`).                          *)
(*   - Part 4 (`X64OutputTagged.v`): 4-step separator selection via `CMOVE`  *)
(*     (`X64_OUTPUT_SEPARATOR_RUN`), all 3 format-call arms (`reject`,       *)
(*     `decline`, `error`), `X64_OUTPUT_CHOOSE_FORMAT`, and end-to-end       *)
(*     tagged dispatch `X64_OUTPUT_TAGGED_CALL`.                             *)
(*   - Part 5 (`X64OutputBoundary.v` & 4-path PLT-to-libc capstone):         *)
(*     `X64_OUTPUT_PRINT_BOUNDARY`, `X64_PLT_TAGGED_TO_LIBC`, and            *)
(*     `X64_PLT_ALL_PATHS_TO_LIBC` covering ALL 4 post-JE verdict paths      *)
(*     (`accept`, `resource`, `ok`, and `tagged` -> `decline`/`reject`/      *)
(*     `error`) directly to resolved libc `puts` (`value 2642560`) or        *)
(*     `printf` (`value 2642472`).                                           *)
(* ========================================================================= *)
open X64_words;;
open X64_semantics;;
open X64_memory_frames;;
open X64_execution_bound;;
open X64_caller_verdict;;
open X64_call_hoare;;
open X64_main_tail;;
open X64_code_overlay;;
open X64_loaded_execution;;
open X64_numeric_execution;;
open X64_sized_host;;
open X64_decode_checker;;
open X64_elf_mapping;;
open X64_elf_sparse;;
open X64_elf_checker_exec;;
open X64_elf_relocations;;
open X64_elf_call;;
open X64_elf_main_call;;
open X64_numeric_print_guard;;
open X64_numeric_main_tail_elf;;
open X64_numeric_output_return;;
open X64_numeric_output_plt;;

(* Extended decoder evaluation tactics handling shift, cmov, SIB, disp, and x64_drop *)
let step_eval_t = step_eval;;
let unsigned_le_conv_t = unsigned_le_conv;;
let tail_decode_eval_t =
  REWRITE_TAC[x64_numeric_decode; MAP; APPEND] THEN
  step_eval [x64_decode_at] THEN
  step_eval [x64_decode_prefixed; x64_decode_wide; x64_decode_wide_escape; x64_relative_cond] THEN
  step_eval [x64_decode_move; x64_decode_alu; x64_decode_stack; x64_alu_opcode] THEN
  step_eval [x64_alu_registers; x64_alu_group; x64_alu_shift; x64_decode_rm;
             x64_decode_sib; x64_decode_base; x64_decode_disp; x64_sib_scale;
             x64_rex_field; x64_middle_field; x64_reg_of; x64_decode_cond] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv) THEN
  REWRITE_TAC[] THEN
  step_eval [x64_alu_group_op; x64_alu_shift_op; x64_alu_immediate; x64_alu_emit] THEN
  CONV_TAC (ONCE_DEPTH_CONV num_CONV) THEN
  step_eval [ONE; x64_drop] THEN
  REWRITE_TAC[x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv) THEN
  REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[] THEN
  step_eval [x64_widen];;
let extra_eval_t =
  REWRITE_TAC[x64_decode_extra; MAP; APPEND] THEN
  step_eval [x64_decode_extra_wide; x64_decode_extra_narrow] THEN
  step_eval [x64_decode_rm; x64_decode_sib; x64_decode_base; x64_decode_disp; x64_sib_scale;
             x64_rex_field; x64_middle_field; x64_reg_of] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv) THEN
  REWRITE_TAC[] THEN
  step_eval [ONE; x64_drop] THEN
  REWRITE_TAC[x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv) THEN
  REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* Part 1: Tagged-Path Byte Slicing & Fixed-Width Arithmetic Lemmas          *)
(* ------------------------------------------------------------------------- *)
let X64_OUTPUT_TAGGED_SLICES = prove
 (`!m bias.
     x64_output_loaded m bias ==>
     x64_bytes_at m (W64 (1499896 + bias)) x64_out_copy_code /\
     x64_bytes_at m (W64 (1499898 + bias)) x64_out_mask_code /\
     x64_bytes_at m (W64 (1499901 + bias)) x64_out_copy_reason /\
     x64_bytes_at m (W64 (1499904 + bias)) x64_out_shift_reason /\
     x64_bytes_at m (W64 (1499908 + bias)) x64_out_compare_reason /\
     x64_bytes_at m (W64 (1499915 + bias)) x64_out_branch_unknown /\
     x64_bytes_at m (W64 (1499917 + bias)) x64_out_reason_table /\
     x64_bytes_at m (W64 (1499924 + bias)) x64_out_sign_offset /\
     x64_bytes_at m (W64 (1499928 + bias)) x64_out_add_table /\
     x64_bytes_at m (W64 (1499931 + bias)) x64_out_jump_message /\
     x64_bytes_at m (W64 (1499933 + bias)) x64_out_unknown_ptr /\
     x64_bytes_at m (W64 (1499940 + bias)) x64_out_test_reason /\
     x64_bytes_at m (W64 (1499943 + bias)) x64_out_empty_ptr /\
     x64_bytes_at m (W64 (1499950 + bias)) x64_out_separator_ptr /\
     x64_bytes_at m (W64 (1499957 + bias)) x64_out_select_separator /\
     x64_bytes_at m (W64 (1499961 + bias)) x64_out_compare_decline /\
     x64_bytes_at m (W64 (1499964 + bias)) x64_out_branch_decline /\
     x64_bytes_at m (W64 (1499966 + bias)) x64_out_compare_reject /\
     x64_bytes_at m (W64 (1499969 + bias)) x64_out_branch_error /\
     x64_bytes_at m (W64 (1499971 + bias)) x64_out_format_reject /\
     x64_bytes_at m (W64 (1499978 + bias)) x64_out_clear_reject /\
     x64_bytes_at m (W64 (1499980 + bias)) x64_out_call_reject /\
     x64_bytes_at m (W64 (1499992 + bias)) x64_out_format_decline /\
     x64_bytes_at m (W64 (1499999 + bias)) x64_out_clear_decline /\
     x64_bytes_at m (W64 (1500001 + bias)) x64_out_call_decline /\
     x64_bytes_at m (W64 (1500013 + bias)) x64_out_format_error /\
     x64_bytes_at m (W64 (1500020 + bias)) x64_out_clear_error /\
     x64_bytes_at m (W64 (1500022 + bias)) x64_out_call_error`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_output_loaded; x64_output_text; X64_BYTES_AT_APPEND; X64_W64_OFFSET_ADD;
              X64_W64_SITE_OFFSET;
              X64_LEN_OUTPUT_PRE_OK; X64_LEN_OUT_JUMP_OK; X64_LEN_OUTPUT_ACCEPT_ARM;
              X64_LEN_OUTPUT_RESOURCE_PRE; X64_LEN_OUT_JUMP_RESOURCE;
              X64_LEN_OUTPUT_REJECT_RET; X64_LEN_OUTPUT_DECLINE_RET;
              x64_output_tagged_mid; x64_output_decline_pre; x64_output_error_pre;
              x64_out_copy_code; x64_out_mask_code; x64_out_copy_reason;
              x64_out_shift_reason; x64_out_compare_reason; x64_out_branch_unknown;
              x64_out_reason_table; x64_out_sign_offset; x64_out_add_table;
              x64_out_jump_message; x64_out_unknown_ptr; x64_out_test_reason;
              x64_out_empty_ptr; x64_out_separator_ptr; x64_out_select_separator;
              x64_out_compare_decline; x64_out_branch_decline; x64_out_compare_reject;
              x64_out_branch_error; x64_out_format_reject; x64_out_clear_reject;
              x64_out_call_reject; x64_out_format_decline; x64_out_clear_decline;
              x64_out_call_decline; x64_out_format_error; x64_out_clear_error;
              x64_out_call_error;
              LENGTH_APPEND; LENGTH_MAP; LENGTH] THEN
  CONV_TAC (LAND_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM x64_out_copy_code; GSYM x64_out_mask_code; GSYM x64_out_copy_reason;
              GSYM x64_out_shift_reason; GSYM x64_out_compare_reason; GSYM x64_out_branch_unknown;
              GSYM x64_out_reason_table; GSYM x64_out_sign_offset; GSYM x64_out_add_table;
              GSYM x64_out_jump_message; GSYM x64_out_unknown_ptr; GSYM x64_out_test_reason;
              GSYM x64_out_empty_ptr; GSYM x64_out_separator_ptr; GSYM x64_out_select_separator;
              GSYM x64_out_compare_decline; GSYM x64_out_branch_decline; GSYM x64_out_compare_reject;
              GSYM x64_out_branch_error; GSYM x64_out_format_reject; GSYM x64_out_clear_reject;
              GSYM x64_out_call_reject; GSYM x64_out_format_decline; GSYM x64_out_clear_decline;
              GSYM x64_out_call_decline; GSYM x64_out_format_error; GSYM x64_out_clear_error;
              GSYM x64_out_call_error] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let BIT_OP_AND_ZERO = prove
 (`!n a. bit_op_n n (/\) a 0 = 0`,
  INDUCT_TAC THEN REWRITE_TAC[bit_op_n] THEN GEN_TAC THEN
  SUBGOAL_THEN `(ODD 0 <=> F) /\ 0 DIV 2 = 0` (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONV_TAC NUM_REDUCE_CONV; ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES]]);;

let ODD_EQ_MOD_2 = prove
 (`!n. (if ODD n then 1 else 0) = n MOD 2`,
  INDUCT_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[ODD; ADD1] THEN
    SUBGOAL_THEN `(n + 1) MOD 2 = (n MOD 2 + 1) MOD 2` SUBST1_TAC THENL
     [REWRITE_TAC[MOD_ADD_MOD_L]; ALL_TAC] THEN
    POP_ASSUM (fun th -> REWRITE_TAC[GSYM th]) THEN
    ASM_CASES_TAC `ODD n` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV]);;

let BIT_OP_AND_3 = prove
 (`!a. bit_op_n 64 (/\) a 3 = a MOD 4`,
  GEN_TAC THEN
  SUBGOAL_THEN `64 = SUC (SUC 62)` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[bit_op_n] THEN
  SUBGOAL_THEN `(ODD 3 <=> T) /\ 3 DIV 2 = 1 /\ (ODD 1 <=> T) /\ 1 DIV 2 = 0`
    (REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[BIT_OP_AND_ZERO; MULT_CLAUSES; ADD_CLAUSES; ODD_EQ_MOD_2] THEN
  MP_TAC (SPECL [`a:num`; `4`] DIVISION) THEN
  ANTS_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (fun th -> GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [th])
                               ASSUME_TAC) THEN
  SUBGOAL_THEN `!q r. (q * 4 + r) MOD 2 = r MOD 2 /\ (q * 4 + r) DIV 2 = q * 2 + r DIV 2`
    (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT GEN_TAC THEN CONJ_TAC THENL
     [SUBGOAL_THEN `q * 4 + r = 2 * (q * 2) + r` SUBST1_TAC THENL
       [AP_THM_TAC THEN AP_TERM_TAC THEN
        GEN_REWRITE_TAC RAND_CONV [MULT_SYM] THEN REWRITE_TAC[GSYM MULT_ASSOC] THEN
        AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
        REWRITE_TAC[MOD_MULT_ADD]];
      SUBGOAL_THEN `q * 4 + r = (q * 2) * 2 + r` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM MULT_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
        CONV_TAC NUM_REDUCE_CONV;
        MP_TAC (SPECL [`q * 2`; `r:num`; `2`] (CONJUNCT1 DIV_MULT_ADD)) THEN
        ANTS_TAC THENL [CONV_TAC NUM_REDUCE_CONV; DISCH_THEN SUBST1_TAC THEN REFL_TAC]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!q r. (q * 2 + r) MOD 2 = r MOD 2` (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT GEN_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o LAND_CONV) [MULT_SYM] THEN
    REWRITE_TAC[MOD_MULT_ADD];
    ALL_TAC] THEN
  MP_TAC (ASSUME `a MOD 4 < 4`) THEN
  SPEC_TAC (`a MOD 4`, `r:num`) THEN
  GEN_TAC THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `r1:num` SUBST1_TAC) (SPEC `r:num` num_CASES) THENL
   [DISCH_TAC THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `r2:num` SUBST1_TAC) (SPEC `r1:num` num_CASES) THENL
   [DISCH_TAC THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `r3:num` SUBST1_TAC) (SPEC `r2:num` num_CASES) THENL
   [DISCH_TAC THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `r4:num` SUBST1_TAC) (SPEC `r3:num` num_CASES) THENL
   [DISCH_TAC THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[num_CONV `4`; num_CONV `3`; num_CONV `2`; num_CONV `1`; LT_SUC; LT]);;

let BYTES_MODULUS_4 = prove
 (`bytes_modulus 4 = 4294967296`,
  REWRITE_TAC[num_CONV `4`; num_CONV `3`; num_CONV `2`; num_CONV `1`; bytes_modulus] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X64_LO32_W64_LO32 = prove
 (`!v. x64_lo32 (U64 (W64 (x64_lo32 v))) = x64_lo32 v`,
  GEN_TAC THEN REWRITE_TAC[x64_lo32; U64_W64] THEN
  SUBGOAL_THEN `v MOD 4294967296 < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `4294967296` THEN CONJ_TAC THENL
     [REWRITE_TAC[MOD_LT_EQ] THEN CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV];
    ASM_SIMP_TAC[MOD_LT; MOD_MOD_REFL]]);;

let X64_LO32_MOD_4 = prove
 (`!v. x64_lo32 v MOD 4 = v MOD 4`,
  GEN_TAC THEN REWRITE_TAC[x64_lo32] THEN
  SUBGOAL_THEN `4294967296 = 4 * 1073741824` SUBST1_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV; REWRITE_TAC[MOD_MOD]]);;

let X64_W64_AND_LO32_3 = prove
 (`!x. U64 (w64_and (W64 (x64_lo32 (U64 x))) (W64 (x64_lo32 (U64 (W64 3))))) = U64 x MOD 4`,
  GEN_TAC THEN REWRITE_TAC[w64_and; U64_W64] THEN
  SUBGOAL_THEN `x64_lo32 (3 MOD WORD64_MOD) MOD WORD64_MOD = 3` SUBST1_TAC THENL
   [REWRITE_TAC[x64_lo32; WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `x64_lo32 (U64 x) MOD WORD64_MOD = x64_lo32 (U64 x)` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN REWRITE_TAC[x64_lo32] THEN
    MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `4294967296` THEN CONJ_TAC THENL
     [REWRITE_TAC[MOD_LT_EQ] THEN CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[BIT_OP_AND_3; X64_LO32_MOD_4] THEN
  MATCH_MP_TAC MOD_LT THEN MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `4` THEN CONJ_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ] THEN CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV]);;

let X64_W64_SHR_2 = prove
 (`!x. w64_shr x (W64 2) = W64 (U64 x DIV 4)`,
  GEN_TAC THEN REWRITE_TAC[w64_shr; U64_W64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN REFL_TAC);;

let X64_U64_W64_DIV_4 = prove
 (`!x. U64 (W64 (U64 x DIV 4)) = U64 x DIV 4`,
  GEN_TAC THEN REWRITE_TAC[U64_W64] THEN MATCH_MP_TAC MOD_LT THEN
  MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `U64 x` THEN
  REWRITE_TAC[U64_LT; DIV_LE]);;

let X64_SUB_CARRY_UNSIGNED = prove
 (`!a b. ~(U64 (w64_sub a b) = U64 a - U64 b) <=> U64 a < U64 b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[w64_sub; U64_W64] THEN
  MP_TAC (SPEC `a:word64` U64_LT) THEN MP_TAC (SPEC `b:word64` U64_LT) THEN
  DISCH_TAC THEN DISCH_TAC THEN
  DISJ_CASES_TAC (SPECL [`U64 a`; `U64 b`] LTE_CASES) THENL
   [(* U64 a < U64 b *)
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `U64 a - U64 b = 0` SUBST1_TAC THENL
     [REWRITE_TAC[SUB_EQ_0] THEN MATCH_MP_TAC LT_IMP_LE THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `U64 a + (WORD64_MOD - U64 b) < WORD64_MOD` ASSUME_TAC THENL
     [GEN_REWRITE_TAC I [GSYM (SPECL [`U64 a + (WORD64_MOD - U64 b)`; `WORD64_MOD`; `U64 b`] LT_ADD_RCANCEL)] THEN
      SUBGOAL_THEN `(U64 a + (WORD64_MOD - U64 b)) + U64 b = U64 a + WORD64_MOD` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM ADD_ASSOC] THEN AP_TERM_TAC THEN MATCH_MP_TAC SUB_ADD THEN
        MATCH_MP_TAC LT_IMP_LE THEN FIRST_ASSUM ACCEPT_TAC;
        GEN_REWRITE_TAC LAND_CONV [ADD_SYM] THEN ASM_REWRITE_TAC[LT_ADD_LCANCEL]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MOD_LT] THEN
    SUBGOAL_THEN `0 < U64 a + (WORD64_MOD - U64 b)` MP_TAC THENL
     [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `WORD64_MOD - U64 b` THEN CONJ_TAC THENL
       [GEN_REWRITE_TAC I [GSYM (SPECL [`0`; `WORD64_MOD - U64 b`; `U64 b`] LT_ADD_RCANCEL)] THEN
        REWRITE_TAC[ADD_CLAUSES] THEN
        SUBGOAL_THEN `(WORD64_MOD - U64 b) + U64 b = WORD64_MOD` SUBST1_TAC THENL
         [MATCH_MP_TAC SUB_ADD THEN MATCH_MP_TAC LT_IMP_LE THEN FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC];
        REWRITE_TAC[LE_ADDR]];
      REWRITE_TAC[LT_NZ]];
    (* U64 b <= U64 a *)
    SUBGOAL_THEN `(U64 a < U64 b) <=> F` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[NOT_LT]; ALL_TAC] THEN
    SUBGOAL_THEN `U64 a + (WORD64_MOD - U64 b) = WORD64_MOD + (U64 a - U64 b)` SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [GSYM (SPECL [`U64 a + (WORD64_MOD - U64 b)`; `WORD64_MOD + (U64 a - U64 b)`; `U64 b`] EQ_ADD_RCANCEL)] THEN
      SUBGOAL_THEN `(U64 a + (WORD64_MOD - U64 b)) + U64 b = U64 a + WORD64_MOD` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM ADD_ASSOC] THEN AP_TERM_TAC THEN MATCH_MP_TAC SUB_ADD THEN
        MATCH_MP_TAC LT_IMP_LE THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[GSYM ADD_ASSOC] THEN
      SUBGOAL_THEN `(U64 a - U64 b) + U64 b = U64 a` SUBST1_TAC THENL
       [MATCH_MP_TAC SUB_ADD THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_ACCEPT_TAC ADD_SYM];
      ALL_TAC] THEN
    REWRITE_TAC[MOD_ADD_SELF_L] THEN
    SUBGOAL_THEN `U64 a - U64 b < WORD64_MOD` ASSUME_TAC THENL
     [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `U64 a` THEN REWRITE_TAC[U64_LT] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM (MATCH_MP SUB_ADD (ASSUME `U64 b <= U64 a`))] THEN
      REWRITE_TAC[LE_ADD];
      ASM_SIMP_TAC[MOD_LT]]]);;

let X64_CMP_ABOVE_639 = prove
 (`!x. x64_test_cond CA (x64_sub_flags x (W64 639) (w64_sub x (W64 639))) <=> 639 < U64 x`,
  GEN_TAC THEN
  REWRITE_TAC[x64_test_cond; x64_sub_flags; x64_flags_from_result; fl_cf; fl_zf;
              X64_SUB_CARRY_UNSIGNED; W64_SUB_ZERO_IFF; W64_EQ_IFF] THEN
  SUBGOAL_THEN `U64 (W64 639) = 639` SUBST1_TAC THENL
   [REWRITE_TAC[U64_W64; WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[NOT_LT; LE_LT] THEN
  EQ_TAC THENL
   [DISCH_THEN (CONJUNCTS_THEN2 (DISJ_CASES_THEN ASSUME_TAC) ASSUME_TAC) THENL
     [FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC `~(U64 x = 639)` THEN ASM_REWRITE_TAC[]];
    DISCH_TAC THEN CONJ_TAC THENL
     [DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN (fun th -> MP_TAC (ASSUME `639 < U64 x`) THEN REWRITE_TAC[th; LT_REFL])]]);;

let X64_CMP32_SMALL_EQ = prove
 (`!cls z.
     cls < 4 /\ z < 4 ==>
     (x64_test_cond CE (x64_cmp_flags32 (x64_lo32 (U64 (W64 cls))) (x64_lo32 (U64 (W64 z)))) <=>
      cls = z)`,
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `cls < WORD64_MOD /\ z < WORD64_MOD /\ cls < 4294967296 /\ z < 4294967296`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `4` THEN
    ASM_REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[x64_test_cond; x64_cmp_flags32; x64_flags32; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN REWRITE_TAC[fl_zf; x64_lo32; U64_W64] THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  DISJ_CASES_TAC (SPECL [`cls:num`; `z:num`] LTE_CASES) THENL
   [SUBGOAL_THEN `~(cls:num = z)` (fun th -> REWRITE_TAC[th]) THENL
     [DISCH_THEN (fun eq -> MP_TAC (ASSUME `cls < z`) THEN REWRITE_TAC[eq; LT_REFL]); ALL_TAC] THEN
    SUBGOAL_THEN `cls + (4294967296 - z) < 4294967296` ASSUME_TAC THENL
     [GEN_REWRITE_TAC I [GSYM (SPECL [`cls + (4294967296 - z)`; `4294967296`; `z:num`] LT_ADD_RCANCEL)] THEN
      SUBGOAL_THEN `(cls + (4294967296 - z)) + z = cls + 4294967296` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM ADD_ASSOC] THEN AP_TERM_TAC THEN MATCH_MP_TAC SUB_ADD THEN
        MATCH_MP_TAC LT_IMP_LE THEN FIRST_ASSUM ACCEPT_TAC;
        GEN_REWRITE_TAC LAND_CONV [ADD_SYM] THEN ASM_REWRITE_TAC[LT_ADD_LCANCEL]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MOD_LT] THEN
    SUBGOAL_THEN `0 < cls + (4294967296 - z)` MP_TAC THENL
     [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `4294967296 - z` THEN CONJ_TAC THENL
       [GEN_REWRITE_TAC I [GSYM (SPECL [`0`; `4294967296 - z`; `z:num`] LT_ADD_RCANCEL)] THEN
        REWRITE_TAC[ADD_CLAUSES] THEN
        SUBGOAL_THEN `(4294967296 - z) + z = 4294967296` SUBST1_TAC THENL
         [MATCH_MP_TAC SUB_ADD THEN MATCH_MP_TAC LT_IMP_LE THEN FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC];
        REWRITE_TAC[LE_ADDR]];
      REWRITE_TAC[LT_NZ]];
    SUBGOAL_THEN `cls + (4294967296 - z) = 4294967296 + (cls - z)` SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [GSYM (SPECL [`cls + (4294967296 - z)`; `4294967296 + (cls - z)`; `z:num`] EQ_ADD_RCANCEL)] THEN
      SUBGOAL_THEN `(cls + (4294967296 - z)) + z = cls + 4294967296` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM ADD_ASSOC] THEN AP_TERM_TAC THEN MATCH_MP_TAC SUB_ADD THEN
        MATCH_MP_TAC LT_IMP_LE THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[GSYM ADD_ASSOC] THEN
      SUBGOAL_THEN `(cls - z) + z = cls` SUBST1_TAC THENL
       [MATCH_MP_TAC SUB_ADD THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_ACCEPT_TAC ADD_SYM];
      ALL_TAC] THEN
    REWRITE_TAC[MOD_ADD_SELF_L] THEN
    SUBGOAL_THEN `cls - z < 4294967296` ASSUME_TAC THENL
     [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `cls:num` THEN ASM_REWRITE_TAC[] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM (MATCH_MP SUB_ADD (ASSUME `z <= cls`))] THEN
      REWRITE_TAC[LE_ADD];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MOD_LT; SUB_EQ_0] THEN
    EQ_TAC THENL
     [DISCH_TAC THEN REWRITE_TAC[GSYM LE_ANTISYM] THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LE_REFL]]]);;

let X64_LOAD_BOUND = prove
 (`!n m a v. x64_load n m a = SOME v ==> v < bytes_modulus n`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[x64_load; bytes_modulus] THENL
   [REWRITE_TAC[injectivity "option"] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `b:byte8` SUBST1_TAC)
    (ISPEC `(m:word64->byte8 option) a` X64_OPTION_CASES) THENL
   [REWRITE_TAC[distinctness "option"]; ALL_TAC] THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `w:num` ASSUME_TAC)
    (ISPEC `x64_load n m (w64_add a (W64 1))` X64_OPTION_CASES) THENL
   [REWRITE_TAC[distinctness "option"]; ALL_TAC] THEN
  ASM_REWRITE_TAC[injectivity "option"] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `w < bytes_modulus n` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN MAP_EVERY EXISTS_TAC [`m:word64->byte8 option`; `w64_add a (W64 1)`] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `256 + 256 * w` THEN CONJ_TAC THENL
   [REWRITE_TAC[LT_ADD_RCANCEL] THEN
    MP_TAC (SPEC `b:byte8` U8_LT) THEN REWRITE_TAC[BYTE8_MOD];
    SUBGOAL_THEN `256 + 256 * w = 256 * SUC w` SUBST1_TAC THENL
     [REWRITE_TAC[MULT_CLAUSES];
      REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
      REWRITE_TAC[GSYM LT_SUC_LE; LT_SUC] THEN FIRST_ASSUM ACCEPT_TAC]]);;

let X64_TABLE_EVAL_ADDR = prove
 (`!bias d.
     x64_eval_addr (x64_set_reg d RSI (W64 (1454308 + bias)))
       (MK_addr RSI (SOME (RCX, Sc4)) (W64 0)) =
     W64 ((1454308 + 4 * U64 (x64_regs d RCX)) + bias)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_eval_addr; X64_REGS_SET_REG; distinctness "reg16"; x64_scale_val;
              U64_W64; MOD_0; ADD_CLAUSES; W64_EQ_IFF] THEN
  REWRITE_TAC[MOD_ADD_MOD_L] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w)));;

(* ------------------------------------------------------------------------- *)
(* Part 2: Concrete Byte Decodings for All Tagged-Path Instructions          *)
(* ------------------------------------------------------------------------- *)
let X64_DECODE_COPY_CODE = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_out_copy_code tail) =
     SOME (XMov32 (XReg RAX) (XReg RDI), 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_out_copy_code] THEN tail_decode_eval_t);;

let X64_DECODE_NUM_MASK_CODE_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_out_mask_code tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_out_mask_code] THEN tail_decode_eval_t);;

let X64_DECODE_EXTRA_MASK_CODE = prove
 (`!tail. x64_decode_extra (APPEND x64_out_mask_code tail) = SOME (XAnd32 RAX (W64 3), 3)`,
  GEN_TAC THEN REWRITE_TAC[x64_out_mask_code] THEN extra_eval_t);;

let X64_DECODE_COPY_REASON = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_out_copy_reason tail) =
     SOME (XMov64 (XReg RCX) (XRM (XReg RDI)), 3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_out_copy_reason] THEN tail_decode_eval_t);;

let X64_DECODE_SHIFT_REASON = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_out_shift_reason tail) =
     SOME (XShift XShr (XReg RCX) (XCImm 2), 4)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_out_shift_reason] THEN tail_decode_eval_t);;

let X64_DECODE_COMPARE_REASON = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_out_compare_reason tail) =
     SOME (XCmp (XReg RDI) (XImm (W64 639)), 7)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_out_compare_reason] THEN tail_decode_eval_t);;

let X64_BRANCH_UNKNOWN_TARGET = prove
 (`!p tail.
     x64_numeric_target p (APPEND x64_out_branch_unknown tail) =
     w64_add (w64_offset p 2) (W64 16)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_out_branch_unknown; MAP; APPEND; x64_numeric_target;
              U8_B8; BYTE8_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[x64_displacement_target; x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_t) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let X64_DECODE_BRANCH_UNKNOWN = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_out_branch_unknown tail) =
     SOME (XJumpIf CA [], 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_out_branch_unknown; MAP; APPEND] THEN
  step_eval_t [x64_decode_at] THEN step_eval_t [x64_relative_cond; x64_decode_cond; x64_relative] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv) THEN REWRITE_TAC[] THEN
  REWRITE_TAC[x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_t) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 119) (CONS (B8 16) tail)) =
     w64_add (w64_offset p 2) (W64 16)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_out_branch_unknown; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_BRANCH_UNKNOWN_TARGET));
    REWRITE_TAC[]]);;

let X64_DECODE_NUM_REASON_TABLE_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_out_reason_table tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_out_reason_table] THEN tail_decode_eval_t);;

let X64_DECODE_EXTRA_REASON_TABLE = prove
 (`!tail.
     x64_decode_extra (APPEND x64_out_reason_table tail) =
     SOME (XLeaRip RSI (W64 (WORD64_MOD - 45616)), 7)`,
  GEN_TAC THEN REWRITE_TAC[x64_out_reason_table] THEN extra_eval_t THEN
  REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV);;

let X64_DECODE_NUM_SIGN_OFFSET_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_out_sign_offset tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_out_sign_offset] THEN tail_decode_eval_t);;

let X64_DECODE_EXTRA_SIGN_OFFSET = prove
 (`!tail.
     x64_decode_extra (APPEND x64_out_sign_offset tail) =
     SOME (XSignLoad RDX (MK_addr RSI (SOME (RCX, Sc4)) (W64 0)), 4)`,
  GEN_TAC THEN REWRITE_TAC[x64_out_sign_offset] THEN extra_eval_t);;

let X64_DECODE_ADD_TABLE = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_out_add_table tail) =
     SOME (XBin XAdd (XReg RDX) (XRM (XReg RSI)), 3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_out_add_table] THEN tail_decode_eval_t);;

let X64_JUMP_MESSAGE_TARGET = prove
 (`!p tail.
     x64_numeric_target p (APPEND x64_out_jump_message tail) =
     w64_add (w64_offset p 2) (W64 7)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_out_jump_message; MAP; APPEND; x64_numeric_target;
              U8_B8; BYTE8_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[x64_displacement_target; x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_t) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let X64_DECODE_JUMP_MESSAGE = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_out_jump_message tail) =
     SOME (XJump [], 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_out_jump_message; MAP; APPEND] THEN
  step_eval_t [x64_decode_at] THEN step_eval_t [x64_relative] THEN
  REWRITE_TAC[x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_t) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 235) (CONS (B8 7) tail)) =
     w64_add (w64_offset p 2) (W64 7)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_out_jump_message; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_JUMP_MESSAGE_TARGET));
    REWRITE_TAC[]]);;

let X64_DECODE_NUM_UNKNOWN_PTR_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_out_unknown_ptr tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_out_unknown_ptr] THEN tail_decode_eval_t);;

let X64_DECODE_EXTRA_UNKNOWN_PTR = prove
 (`!tail.
     x64_decode_extra (APPEND x64_out_unknown_ptr tail) =
     SOME (XLeaRip RDX (W64 (WORD64_MOD - 1491467)), 7)`,
  GEN_TAC THEN REWRITE_TAC[x64_out_unknown_ptr] THEN extra_eval_t THEN
  REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV);;

let X64_DECODE_NUM_TEST_REASON_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_out_test_reason tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_out_test_reason] THEN tail_decode_eval_t);;

let X64_DECODE_EXTRA_TEST_REASON = prove
 (`!tail. x64_decode_extra (APPEND x64_out_test_reason tail) = SOME (XTestSelf RCX, 3)`,
  GEN_TAC THEN REWRITE_TAC[x64_out_test_reason] THEN extra_eval_t);;

let X64_DECODE_NUM_EMPTY_PTR_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_out_empty_ptr tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_out_empty_ptr] THEN tail_decode_eval_t);;

let X64_DECODE_EXTRA_EMPTY_PTR = prove
 (`!tail.
     x64_decode_extra (APPEND x64_out_empty_ptr tail) =
     SOME (XLeaRip RCX (W64 (WORD64_MOD - 1495664)), 7)`,
  GEN_TAC THEN REWRITE_TAC[x64_out_empty_ptr] THEN extra_eval_t THEN
  REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV);;

let X64_DECODE_NUM_SEPARATOR_PTR_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_out_separator_ptr tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_out_separator_ptr] THEN tail_decode_eval_t);;

let X64_DECODE_EXTRA_SEPARATOR_PTR = prove
 (`!tail.
     x64_decode_extra (APPEND x64_out_separator_ptr tail) =
     SOME (XLeaRip RSI (W64 (WORD64_MOD - 1488877)), 7)`,
  GEN_TAC THEN REWRITE_TAC[x64_out_separator_ptr] THEN extra_eval_t THEN
  REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV);;

let X64_DECODE_SELECT_SEPARATOR = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_out_select_separator tail) =
     SOME (XCmov CE RSI (XReg RCX), 4)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_out_select_separator] THEN tail_decode_eval_t);;

let X64_DECODE_NUM_COMPARE_DECLINE_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_out_compare_decline tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_out_compare_decline] THEN tail_decode_eval_t);;

let X64_DECODE_EXTRA_COMPARE_DECLINE = prove
 (`!tail. x64_decode_extra (APPEND x64_out_compare_decline tail) = SOME (XCmp32 RAX (W64 2), 3)`,
  GEN_TAC THEN REWRITE_TAC[x64_out_compare_decline] THEN extra_eval_t);;

let X64_BRANCH_DECLINE_TARGET = prove
 (`!p tail.
     x64_numeric_target p (APPEND x64_out_branch_decline tail) =
     w64_add (w64_offset p 2) (W64 26)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_out_branch_decline; MAP; APPEND; x64_numeric_target;
              U8_B8; BYTE8_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[x64_displacement_target; x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_t) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let X64_DECODE_BRANCH_DECLINE = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_out_branch_decline tail) =
     SOME (XJumpIf CE [], 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_out_branch_decline; MAP; APPEND] THEN
  step_eval_t [x64_decode_at] THEN step_eval_t [x64_relative_cond; x64_decode_cond; x64_relative] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv) THEN REWRITE_TAC[] THEN
  REWRITE_TAC[x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_t) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 116) (CONS (B8 26) tail)) =
     w64_add (w64_offset p 2) (W64 26)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_out_branch_decline; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_BRANCH_DECLINE_TARGET));
    REWRITE_TAC[]]);;

let X64_DECODE_NUM_COMPARE_REJECT_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_out_compare_reject tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_out_compare_reject] THEN tail_decode_eval_t);;

let X64_DECODE_EXTRA_COMPARE_REJECT = prove
 (`!tail. x64_decode_extra (APPEND x64_out_compare_reject tail) = SOME (XCmp32 RAX (W64 1), 3)`,
  GEN_TAC THEN REWRITE_TAC[x64_out_compare_reject] THEN extra_eval_t);;

let X64_BRANCH_ERROR_TARGET = prove
 (`!p tail.
     x64_numeric_target p (APPEND x64_out_branch_error tail) =
     w64_add (w64_offset p 2) (W64 42)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_out_branch_error; MAP; APPEND; x64_numeric_target;
              U8_B8; BYTE8_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[x64_displacement_target; x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_t) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let X64_DECODE_BRANCH_ERROR = prove
 (`!p tail.
     x64_numeric_decode p (APPEND x64_out_branch_error tail) =
     SOME (XJumpIf CNE [], 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_out_branch_error; MAP; APPEND] THEN
  step_eval_t [x64_decode_at] THEN step_eval_t [x64_relative_cond; x64_decode_cond; x64_relative] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv) THEN REWRITE_TAC[] THEN
  REWRITE_TAC[x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_t) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 117) (CONS (B8 42) tail)) =
     w64_add (w64_offset p 2) (W64 42)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_out_branch_error; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_BRANCH_ERROR_TARGET));
    REWRITE_TAC[]]);;

let X64_DECODE_NUM_FORMAT_REJECT_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_out_format_reject tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_out_format_reject] THEN tail_decode_eval_t);;

let X64_DECODE_EXTRA_FORMAT_REJECT = prove
 (`!tail.
     x64_decode_extra (APPEND x64_out_format_reject tail) =
     SOME (XLeaRip RDI (W64 (WORD64_MOD - 1495927)), 7)`,
  GEN_TAC THEN REWRITE_TAC[x64_out_format_reject] THEN extra_eval_t THEN
  REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV);;

let X64_DECODE_CALL_REJECT_TARGET = prove
 (`!p tail.
     x64_numeric_target p (APPEND x64_out_call_reject tail) =
     w64_add (w64_offset p 5) (W64 1133471)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_out_call_reject; MAP; APPEND; x64_numeric_target;
              U8_B8; BYTE8_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[x64_displacement_target; x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_t) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let X64_DECODE_CALL_REJECT = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_out_call_reject tail) = SOME (XCall [], 5)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_out_call_reject; MAP; APPEND] THEN
  step_eval_t [x64_decode_at] THEN step_eval_t [x64_relative] THEN
  REWRITE_TAC[x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_t) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 232) (CONS (B8 159) (CONS (B8 75) (CONS (B8 17) (CONS (B8 0) tail))))) =
     w64_add (w64_offset p 5) (W64 1133471)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_out_call_reject; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_DECODE_CALL_REJECT_TARGET));
    REWRITE_TAC[]]);;

let X64_DECODE_NUM_FORMAT_DECLINE_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_out_format_decline tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_out_format_decline] THEN tail_decode_eval_t);;

let X64_DECODE_EXTRA_FORMAT_DECLINE = prove
 (`!tail.
     x64_decode_extra (APPEND x64_out_format_decline tail) =
     SOME (XLeaRip RDI (W64 (WORD64_MOD - 1489740)), 7)`,
  GEN_TAC THEN REWRITE_TAC[x64_out_format_decline] THEN extra_eval_t THEN
  REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV);;

let X64_DECODE_CALL_DECLINE_TARGET = prove
 (`!p tail.
     x64_numeric_target p (APPEND x64_out_call_decline tail) =
     w64_add (w64_offset p 5) (W64 1133450)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_out_call_decline; MAP; APPEND; x64_numeric_target;
              U8_B8; BYTE8_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[x64_displacement_target; x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_t) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let X64_DECODE_CALL_DECLINE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_out_call_decline tail) = SOME (XCall [], 5)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_out_call_decline; MAP; APPEND] THEN
  step_eval_t [x64_decode_at] THEN step_eval_t [x64_relative] THEN
  REWRITE_TAC[x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_t) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 232) (CONS (B8 138) (CONS (B8 75) (CONS (B8 17) (CONS (B8 0) tail))))) =
     w64_add (w64_offset p 5) (W64 1133450)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_out_call_decline; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_DECODE_CALL_DECLINE_TARGET));
    REWRITE_TAC[]]);;

let X64_DECODE_NUM_FORMAT_ERROR_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_out_format_error tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_out_format_error] THEN tail_decode_eval_t);;

let X64_DECODE_EXTRA_FORMAT_ERROR = prove
 (`!tail.
     x64_decode_extra (APPEND x64_out_format_error tail) =
     SOME (XLeaRip RDI (W64 (WORD64_MOD - 1495779)), 7)`,
  GEN_TAC THEN REWRITE_TAC[x64_out_format_error] THEN extra_eval_t THEN
  REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV);;

let X64_DECODE_CALL_ERROR_TARGET = prove
 (`!p tail.
     x64_numeric_target p (APPEND x64_out_call_error tail) =
     w64_add (w64_offset p 5) (W64 1133429)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_out_call_error; MAP; APPEND; x64_numeric_target;
              U8_B8; BYTE8_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[x64_displacement_target; x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_t) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let X64_DECODE_CALL_ERROR = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_out_call_error tail) = SOME (XCall [], 5)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_out_call_error; MAP; APPEND] THEN
  step_eval_t [x64_decode_at] THEN step_eval_t [x64_relative] THEN
  REWRITE_TAC[x64_signed_le_w64; WORD64_MOD; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_t) THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 232) (CONS (B8 117) (CONS (B8 75) (CONS (B8 17) (CONS (B8 0) tail))))) =
     w64_add (w64_offset p 5) (W64 1133429)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_out_call_error; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_DECODE_CALL_ERROR_TARGET));
    REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Part 3: Tag & Reason Index (`X64OutputReason.v`) and Table Lookup         *)
(* (`X64OutputTable.v`)                                                      *)
(* ------------------------------------------------------------------------- *)
let x64_out_tag = new_definition `x64_out_tag (x:word64) : num = U64 x MOD 4`;;
let x64_out_why = new_definition `x64_out_why (x:word64) : num = U64 x DIV 4`;;
let x64_out_table_entry = new_definition
 `x64_out_table_entry (bias:num) (i:num) : word64 = W64 ((1454308 + 4 * i) + bias)`;;

let x64_out_message = new_definition
 `x64_out_message (m:word64->byte8 option) (bias:num) (x:word64) (ptr:word64) <=>
    (639 < U64 x /\ ptr = W64 (8473 + bias)) \/
    (U64 x <= 639 /\
     ?raw. x64_load 4 m (x64_out_table_entry bias (x64_out_why x)) = SOME raw /\
           ptr = w64_add (x64_sign32_w64 raw) (W64 (1454308 + bias)))`;;

(* 6-instruction tag & reason decoding starting at 1499896 + bias *)
let X64_OUTPUT_INDEX_RUN = prove
 (`!bias d Q.
     x64_output_loaded (x64_dmem d) bias /\
     (!out.
        x64_dmem out = x64_dmem d /\
        x64_regs out RSP = x64_regs d RSP /\
        x64_regs out RDI = x64_regs d RDI /\
        x64_regs out RAX = W64 (x64_out_tag (x64_regs d RDI)) /\
        U64 (x64_regs out RCX) = x64_out_why (x64_regs d RDI) ==>
        Q (MK_x64_state out
             (W64 ((if 639 < U64 (x64_regs d RDI) then 1499933 else 1499917) + bias)))) ==>
     x64_terminates x64_output_step Q (MK_x64_state d (W64 (1499896 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC (MATCH_MP X64_OUTPUT_TAGGED_SLICES (ASSUME `x64_output_loaded (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* Step 1: MOV EAX, EDI *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN
    `?r1. x64_current_bytes (x64_dmem d) (W64 (1499896 + bias)) 15 = APPEND x64_out_copy_code r1`
    (X_CHOOSE_THEN `r1:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_out_copy_code; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_COPY_CODE; x64_interp_all; x64_read_rm_all; x64_write_rm_all;
                  BYTES_MODULUS_4; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN
    `U64 (W64 (U64 (x64_regs d RDI) MOD 4294967296)) MOD 4294967296 = x64_lo32 (U64 (x64_regs d RDI))`
    SUBST1_TAC THENL
   [MP_TAC (SPEC `U64 (x64_regs d RDI)` X64_LO32_W64_LO32) THEN
    REWRITE_TAC[x64_lo32] THEN DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `d1 = x64_set_reg d RAX (W64 (x64_lo32 (U64 (x64_regs d RDI))))` THEN
  (* Step 2: AND EAX, 3 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  SUBGOAL_THEN
    `?r2. x64_current_bytes (x64_dmem d1) (W64 (1499898 + bias)) 15 = APPEND x64_out_mask_code r2`
    (X_CHOOSE_THEN `r2:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "d1" THEN REWRITE_TAC[X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_out_mask_code; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_MASK_CODE_NONE; X64_DECODE_EXTRA_MASK_CODE;
                  x64_run_extra_all; X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  X_GEN_TAC `af1:bool` THEN
  SUBGOAL_THEN
    `U64 (w64_and (W64 (x64_lo32 (U64 (x64_regs d1 RAX)))) (W64 (x64_lo32 (U64 (W64 3))))) =
     x64_out_tag (x64_regs d RDI)` SUBST1_TAC THENL
   [EXPAND_TAC "d1" THEN REWRITE_TAC[X64_REGS_SET_REG; X64_W64_AND_LO32_3; x64_out_tag] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM X64_LO32_MOD_4] THEN
    REWRITE_TAC[X64_LO32_W64_LO32] THEN REWRITE_TAC[X64_LO32_MOD_4];
    ALL_TAC] THEN
  ABBREV_TAC `d2 = x64_narrow_result d1 RAX (x64_out_tag (x64_regs d RDI)) af1` THEN
  (* Step 3: MOV RCX, RDI *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  MATCH_MP_TAC X64_NUMERIC_MOVE_STEP THEN
  MAP_EVERY EXISTS_TAC [`x64_out_copy_reason`; `RCX`; `RDI`] THEN
  REPEAT CONJ_TAC THENL
   [ACCEPT_TAC (SPEC `W64 (1499901 + bias)` X64_DECODE_COPY_REASON);
    EXPAND_TAC "d2" THEN EXPAND_TAC "d1" THEN
    REWRITE_TAC[x64_narrow_result; X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[x64_out_copy_reason; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[X64_W64_SITE_OFFSET] THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  ABBREV_TAC `d3 = x64_set_reg d2 RCX (x64_regs d2 RDI)` THEN
  (* Step 4: SHR RCX, 2 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN
    `?r4. x64_current_bytes (x64_dmem d3) (W64 (1499904 + bias)) 15 = APPEND x64_out_shift_reason r4`
    (X_CHOOSE_THEN `r4:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "d3" THEN EXPAND_TAC "d2" THEN EXPAND_TAC "d1" THEN
      REWRITE_TAC[x64_narrow_result; X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_out_shift_reason; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_SHIFT_REASON; x64_interp_all; x64_shift_count;
                  X64_READ_REG64; X64_WRITE_REG64; X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[X64_W64_SHR_2; X64_WRITE_REG64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  X_GEN_TAC `cf4:bool` THEN X_GEN_TAC `af4:bool` THEN X_GEN_TAC `of4:bool` THEN
  ABBREV_TAC
    `d4 = x64_set_reg
            (x64_set_flags d3 (x64_flags_from_result (W64 (U64 (x64_regs d3 RCX) DIV 4)) cf4 af4 of4))
            RCX (W64 (U64 (x64_regs d3 RCX) DIV 4))` THEN
  (* Step 5: CMP RDI, 639 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN
    `?r5. x64_current_bytes (x64_dmem d4) (W64 (1499908 + bias)) 15 = APPEND x64_out_compare_reason r5`
    (X_CHOOSE_THEN `r5:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "d4" THEN EXPAND_TAC "d3" THEN EXPAND_TAC "d2" THEN EXPAND_TAC "d1" THEN
      REWRITE_TAC[x64_narrow_result; X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_out_compare_reason; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_COMPARE_REASON; x64_interp_all; x64_read_op_all;
                  X64_READ_REG64; X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  ABBREV_TAC
    `d5 = x64_set_flags d4
            (x64_sub_flags (x64_regs d4 RDI) (W64 639) (w64_sub (x64_regs d4 RDI) (W64 639)))` THEN
  (* Step 6: JA +16 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN
    `?r6. x64_current_bytes (x64_dmem d5) (W64 (1499915 + bias)) 15 = APPEND x64_out_branch_unknown r6`
    (X_CHOOSE_THEN `r6:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "d5" THEN EXPAND_TAC "d4" THEN EXPAND_TAC "d3" THEN EXPAND_TAC "d2" THEN EXPAND_TAC "d1" THEN
      REWRITE_TAC[x64_narrow_result; X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_out_branch_unknown; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_BRANCH_UNKNOWN; x64_interp_all; X64_BRANCH_UNKNOWN_TARGET;
                  X64_W64_SITE_OFFSET; W64_ADD_W64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  SUBGOAL_THEN `x64_test_cond CA (x64_stat d5) <=> 639 < U64 (x64_regs d RDI)` SUBST1_TAC THENL
   [EXPAND_TAC "d5" THEN REWRITE_TAC[x64_set_flags; x64_stat; X64_CMP_ABOVE_639] THEN
    EXPAND_TAC "d4" THEN EXPAND_TAC "d3" THEN EXPAND_TAC "d2" THEN EXPAND_TAC "d1" THEN
    REWRITE_TAC[x64_narrow_result; X64_REGS_SET_REG; X64_REGS_SET_FLAGS; distinctness "reg16"];
    ALL_TAC] THEN
  SUBGOAL_THEN `1499915 + 2 = 1499917` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `(1499917 + bias) + 16 = 1499933 + bias` SUBST1_TAC THENL
   [SUBGOAL_THEN `(1499917 + bias) + 16 = (1499917 + 16) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  ASM_CASES_TAC `639 < U64 (x64_regs d RDI)` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC X64_TERMINATES_BASE THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `d5:x64_data`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  EXPAND_TAC "d5" THEN EXPAND_TAC "d4" THEN EXPAND_TAC "d3" THEN EXPAND_TAC "d2" THEN EXPAND_TAC "d1" THEN
  REWRITE_TAC[x64_narrow_result; X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS;
              X64_REGS_SET_REG; X64_REGS_SET_FLAGS; distinctness "reg16";
              X64_U64_W64_DIV_4; x64_out_why]);;
let X64_OUTPUT_MESSAGE_RUN = prove
 (`!bias d x Q.
     x64_output_loaded (x64_dmem d) bias /\
     U64 (x64_regs d RCX) = x64_out_why x /\
     (U64 x <= 639 ==> ?raw. x64_load 4 (x64_dmem d) (x64_out_table_entry bias (x64_out_why x)) = SOME raw) /\
     (!out.
        x64_dmem out = x64_dmem d /\
        x64_regs out RSP = x64_regs d RSP /\
        x64_regs out RAX = x64_regs d RAX /\
        x64_regs out RCX = x64_regs d RCX /\
        x64_out_message (x64_dmem d) bias x (x64_regs out RDX) ==>
        Q (MK_x64_state out (W64 (1499940 + bias)))) ==>
     x64_terminates x64_output_step Q
       (MK_x64_state d (W64 ((if 639 < U64 x then 1499933 else 1499917) + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (MATCH_MP X64_OUTPUT_TAGGED_SLICES (ASSUME `x64_output_loaded (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_CASES_TAC `639 < U64 x` THEN ASM_REWRITE_TAC[] THENL
   [(* Branch 1: 639 < U64 x -> LEA RDX, [RIP - 1491467] (unknownPtr -> 8473 + bias) *)
    MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
    SUBGOAL_THEN
      `?ru. x64_current_bytes (x64_dmem d) (W64 (1499933 + bias)) 15 = APPEND x64_out_unknown_ptr ru`
      (X_CHOOSE_THEN `ru:byte8 list` ASSUME_TAC) THENL
     [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[x64_out_unknown_ptr; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    ASM_REWRITE_TAC[X64_DECODE_NUM_UNKNOWN_PTR_NONE; X64_DECODE_EXTRA_UNKNOWN_PTR;
                    x64_run_extra_all; X64_W64_SITE_OFFSET] THEN
    CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
    SUBGOAL_THEN
      `w64_add (W64 (1499940 + bias)) (W64 (WORD64_MOD - 1491467)) = W64 (8473 + bias)`
      SUBST1_TAC THENL
     [MATCH_MP_TAC X64_W64_SITE_SUB THEN REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    MATCH_MP_TAC X64_TERMINATES_BASE THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[X64_DMEM_SET_REG; X64_REGS_SET_REG; distinctness "reg16"; x64_out_message] THEN
    DISJ1_TAC THEN ASM_REWRITE_TAC[];
    (* Branch 2: U64 x <= 639 -> LEA RSI, table; MOVSXD RDX, [RSI+RCX*4]; ADD RDX, RSI; JMP +7 *)
    SUBGOAL_THEN `U64 x <= 639` ASSUME_TAC THENL
     [UNDISCH_TAC `~(639 < U64 x)` THEN REWRITE_TAC[NOT_LT]; ALL_TAC] THEN
    SUBGOAL_THEN `?raw. x64_load 4 (x64_dmem d) (x64_out_table_entry bias (x64_out_why x)) = SOME raw`
      (X_CHOOSE_THEN `raw:num` ASSUME_TAC) THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    (* Step 2.1: LEA RSI, [RIP - 45616] -> RSI = 1454308 + bias *)
    MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
    SUBGOAL_THEN
      `?rt. x64_current_bytes (x64_dmem d) (W64 (1499917 + bias)) 15 = APPEND x64_out_reason_table rt`
      (X_CHOOSE_THEN `rt:byte8 list` ASSUME_TAC) THENL
     [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[x64_out_reason_table; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    ASM_REWRITE_TAC[X64_DECODE_NUM_REASON_TABLE_NONE; X64_DECODE_EXTRA_REASON_TABLE;
                    x64_run_extra_all; X64_W64_SITE_OFFSET] THEN
    CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
    SUBGOAL_THEN
      `w64_add (W64 (1499924 + bias)) (W64 (WORD64_MOD - 45616)) = W64 (1454308 + bias)`
      SUBST1_TAC THENL
     [MATCH_MP_TAC X64_W64_SITE_SUB THEN REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    ABBREV_TAC `da = x64_set_reg d RSI (W64 (1454308 + bias))` THEN
    (* Step 2.2: MOVSXD RDX, [RSI + RCX*4] *)
    MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
    SUBGOAL_THEN
      `?rs. x64_current_bytes (x64_dmem da) (W64 (1499924 + bias)) 15 = APPEND x64_out_sign_offset rs`
      (X_CHOOSE_THEN `rs:byte8 list` ASSUME_TAC) THENL
     [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
       [EXPAND_TAC "da" THEN REWRITE_TAC[X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[x64_out_sign_offset; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    ASM_REWRITE_TAC[X64_DECODE_NUM_SIGN_OFFSET_NONE; X64_DECODE_EXTRA_SIGN_OFFSET;
                    x64_run_extra_all; x64_read_mem_all; X64_W64_SITE_OFFSET] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
    SUBGOAL_THEN
      `x64_load 4 (x64_dmem da) (x64_eval_addr da (MK_addr RSI (SOME (RCX, Sc4)) (W64 0))) =
       SOME raw` SUBST1_TAC THENL
     [EXPAND_TAC "da" THEN REWRITE_TAC[X64_DMEM_SET_REG; X64_TABLE_EVAL_ADDR] THEN
      ASM_REWRITE_TAC[GSYM x64_out_table_entry];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `x64_sign32_w64 (U64 (W64 raw)) = x64_sign32_w64 raw` SUBST1_TAC THENL
     [SUBGOAL_THEN `raw < bytes_modulus 4` ASSUME_TAC THENL
       [MATCH_MP_TAC X64_LOAD_BOUND THEN
        MAP_EVERY EXISTS_TAC [`x64_dmem d`; `x64_out_table_entry bias (x64_out_why x)`] THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `raw < WORD64_MOD` ASSUME_TAC THENL
       [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `4294967296` THEN CONJ_TAC THENL
         [UNDISCH_TAC `raw < bytes_modulus 4` THEN REWRITE_TAC[BYTES_MODULUS_4];
          REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV];
        ASM_SIMP_TAC[U64_W64; MOD_LT]];
      ALL_TAC] THEN
    ABBREV_TAC `dv = x64_set_reg da RDX (x64_sign32_w64 raw)` THEN
    (* Step 2.3: ADD RDX, RSI *)
    MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
    MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
    SUBGOAL_THEN
      `?ra. x64_current_bytes (x64_dmem dv) (W64 (1499928 + bias)) 15 = APPEND x64_out_add_table ra`
      (X_CHOOSE_THEN `ra:byte8 list` ASSUME_TAC) THENL
     [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
       [EXPAND_TAC "dv" THEN EXPAND_TAC "da" THEN REWRITE_TAC[X64_DMEM_SET_REG] THEN
        FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[x64_out_add_table; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    ASM_REWRITE_TAC[X64_DECODE_ADD_TABLE; x64_interp_all; x64_read_op_all;
                    X64_READ_REG64; X64_WRITE_REG64; X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
    ABBREV_TAC
      `ds = x64_set_reg
              (x64_set_flags dv (x64_add_flags (x64_regs dv RSI) (x64_regs dv RDX)
                                   (w64_add (x64_regs dv RDX) (x64_regs dv RSI))))
              RDX (w64_add (x64_regs dv RDX) (x64_regs dv RSI))` THEN
    (* Step 2.4: JMP +7 -> 1499940 + bias *)
    MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
    MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
    SUBGOAL_THEN
      `?rj. x64_current_bytes (x64_dmem ds) (W64 (1499931 + bias)) 15 = APPEND x64_out_jump_message rj`
      (X_CHOOSE_THEN `rj:byte8 list` ASSUME_TAC) THENL
     [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
       [EXPAND_TAC "ds" THEN EXPAND_TAC "dv" THEN EXPAND_TAC "da" THEN
        REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[x64_out_jump_message; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    ASM_REWRITE_TAC[X64_DECODE_JUMP_MESSAGE; x64_interp_all; X64_JUMP_MESSAGE_TARGET;
                    X64_W64_SITE_OFFSET; W64_ADD_W64; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    SUBGOAL_THEN `1499931 + 2 = 1499933` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    SUBGOAL_THEN `(1499933 + bias) + 7 = 1499940 + bias` SUBST1_TAC THENL
     [SUBGOAL_THEN `(1499933 + bias) + 7 = (1499933 + 7) + bias` SUBST1_TAC THENL
       [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
        AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    MATCH_MP_TAC X64_TERMINATES_BASE THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "ds" THEN EXPAND_TAC "dv" THEN EXPAND_TAC "da" THEN
      REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS];
      EXPAND_TAC "ds" THEN EXPAND_TAC "dv" THEN EXPAND_TAC "da" THEN
      REWRITE_TAC[X64_REGS_SET_REG; X64_REGS_SET_FLAGS; distinctness "reg16"];
      EXPAND_TAC "ds" THEN EXPAND_TAC "dv" THEN EXPAND_TAC "da" THEN
      REWRITE_TAC[X64_REGS_SET_REG; X64_REGS_SET_FLAGS; distinctness "reg16"];
      EXPAND_TAC "ds" THEN EXPAND_TAC "dv" THEN EXPAND_TAC "da" THEN
      REWRITE_TAC[X64_REGS_SET_REG; X64_REGS_SET_FLAGS; distinctness "reg16"];
      EXPAND_TAC "ds" THEN EXPAND_TAC "dv" THEN EXPAND_TAC "da" THEN
      REWRITE_TAC[X64_REGS_SET_REG; X64_REGS_SET_FLAGS; distinctness "reg16"; x64_out_message] THEN
      DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `raw:num` THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Part 4: Separator Selection & Format/Call Selection (`X64OutputTagged.v`) *)
(* ------------------------------------------------------------------------- *)
let x64_out_format_of = new_definition
 `x64_out_format_of (cls:num) : num =
    if cls = 2 then 10259 else if cls = 1 then 4051 else 4241`;;

let x64_out_resume_at = new_definition
 `x64_out_resume_at (cls:num) : num =
    if cls = 2 then 1500006 else if cls = 1 then 1499985 else 1500027`;;

let X64_OUTPUT_SEPARATOR_RUN = prove
 (`!bias d Q.
     x64_output_loaded (x64_dmem d) bias /\
     (!out.
        x64_dmem out = x64_dmem d /\
        x64_regs out RSP = x64_regs d RSP /\
        x64_regs out RAX = x64_regs d RAX /\
        x64_regs out RDX = x64_regs d RDX /\
        x64_regs out RSI = W64 ((if U64 (x64_regs d RCX) = 0 then 4286 else 11080) + bias) ==>
        Q (MK_x64_state out (W64 (1499961 + bias)))) ==>
     x64_terminates x64_output_step Q (MK_x64_state d (W64 (1499940 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC (MATCH_MP X64_OUTPUT_TAGGED_SLICES (ASSUME `x64_output_loaded (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* Step 1: TEST RCX, RCX *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  SUBGOAL_THEN
    `?r1. x64_current_bytes (x64_dmem d) (W64 (1499940 + bias)) 15 = APPEND x64_out_test_reason r1`
    (X_CHOOSE_THEN `r1:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_out_test_reason; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_TEST_REASON_NONE; X64_DECODE_EXTRA_TEST_REASON;
                  x64_run_extra_all; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  X_GEN_TAC `af1:bool` THEN
  ABBREV_TAC `dt = x64_set_flags d (x64_flags_from_result (x64_regs d RCX) F af1 F)` THEN
  (* Step 2: LEA RCX, [RIP - 1495664] -> RCX = 4286 + bias *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  SUBGOAL_THEN
    `?r2. x64_current_bytes (x64_dmem dt) (W64 (1499943 + bias)) 15 = APPEND x64_out_empty_ptr r2`
    (X_CHOOSE_THEN `r2:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "dt" THEN REWRITE_TAC[X64_DMEM_SET_FLAGS] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_out_empty_ptr; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_EMPTY_PTR_NONE; X64_DECODE_EXTRA_EMPTY_PTR;
                  x64_run_extra_all; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN
    `w64_add (W64 (1499950 + bias)) (W64 (WORD64_MOD - 1495664)) = W64 (4286 + bias)`
    SUBST1_TAC THENL
   [MATCH_MP_TAC X64_W64_SITE_SUB THEN REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ABBREV_TAC `de = x64_set_reg dt RCX (W64 (4286 + bias))` THEN
  (* Step 3: LEA RSI, [RIP - 1488877] -> RSI = 11080 + bias *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  SUBGOAL_THEN
    `?r3. x64_current_bytes (x64_dmem de) (W64 (1499950 + bias)) 15 = APPEND x64_out_separator_ptr r3`
    (X_CHOOSE_THEN `r3:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "de" THEN EXPAND_TAC "dt" THEN REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_out_separator_ptr; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_SEPARATOR_PTR_NONE; X64_DECODE_EXTRA_SEPARATOR_PTR;
                  x64_run_extra_all; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN
    `w64_add (W64 (1499957 + bias)) (W64 (WORD64_MOD - 1488877)) = W64 (11080 + bias)`
    SUBST1_TAC THENL
   [MATCH_MP_TAC X64_W64_SITE_SUB THEN REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ABBREV_TAC `ds = x64_set_reg de RSI (W64 (11080 + bias))` THEN
  (* Step 4: CMOVE RSI, RCX *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN
    `?r4. x64_current_bytes (x64_dmem ds) (W64 (1499957 + bias)) 15 = APPEND x64_out_select_separator r4`
    (X_CHOOSE_THEN `r4:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "ds" THEN EXPAND_TAC "de" THEN EXPAND_TAC "dt" THEN
      REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_out_select_separator; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_SELECT_SEPARATOR; x64_interp_all; X64_READ_REG64;
                  X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  MATCH_MP_TAC X64_TERMINATES_BASE THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXPAND_TAC "ds" THEN EXPAND_TAC "de" THEN EXPAND_TAC "dt" THEN
  REWRITE_TAC[X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS; X64_REGS_SET_REG; X64_REGS_SET_FLAGS;
              distinctness "reg16"] THEN
  REWRITE_TAC[x64_set_reg; x64_set_flags; x64_stat;
              x64_test_cond; x64_flags_from_result; fl_zf] THEN
  ASM_CASES_TAC `U64 (x64_regs d RCX) = 0` THEN ASM_REWRITE_TAC[]);;

(* Helper for the three 3-instruction printf calls (reject / decline / error):
   LEA RDI, fmt -> XOR EAX, EAX -> CALL printf@PLT *)
let X64_OUTPUT_SEND_PRINTF_ARM = prove
 (`!bias d slotOld a fmt_bytes call_bytes delta fmt_addr disp ret_addr Q.
     x64_bytes_at (x64_dmem d) (W64 (a + bias)) fmt_bytes /\
     x64_bytes_at (x64_dmem d) (W64 ((a + 7) + bias)) x64_out_clear_accept /\
     x64_bytes_at (x64_dmem d) (W64 ((a + 9) + bias)) call_bytes /\
     LENGTH fmt_bytes <= 15 /\
     LENGTH call_bytes <= 15 /\
     (!p tail. x64_numeric_decode p (APPEND fmt_bytes tail) = NONE) /\
     (!tail. x64_decode_extra (APPEND fmt_bytes tail) = SOME (XLeaRip RDI (W64 (WORD64_MOD - delta)), 7)) /\
     fmt_addr + delta = a + 7 /\
     delta <= WORD64_MOD /\
     (!p tail. x64_numeric_target p (APPEND call_bytes tail) = w64_add (w64_offset p 5) (W64 disp)) /\
     (!p tail. x64_numeric_decode p (APPEND call_bytes tail) = SOME (XCall [], 5)) /\
     a + 14 = ret_addr /\
     ret_addr + disp = 2633456 /\
     x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME slotOld /\
     (!out.
        x64_regs out RDI = W64 (fmt_addr + bias) /\
        x64_regs out RSI = x64_regs d RSI /\
        x64_regs out RDX = x64_regs d RDX /\
        x64_regs out RAX = W64 0 /\
        x64_regs out RSP = x64_call_sp d /\
        x64_dmem out = x64_store 8 (x64_dmem d) (x64_call_sp d) (U64 (W64 (ret_addr + bias))) ==>
        Q (MK_x64_state out (W64 (2633456 + bias)))) ==>
     x64_terminates x64_output_step Q (MK_x64_state d (W64 (a + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* Step 1: LEA RDI, [RIP - delta] *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  SUBGOAL_THEN
    `?r1. x64_current_bytes (x64_dmem d) (W64 (a + bias)) 15 = APPEND fmt_bytes r1`
    (X_CHOOSE_THEN `r1:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[x64_run_extra_all; X64_W64_SITE_OFFSET] THEN
  SUBGOAL_THEN
    `w64_add (W64 ((a + 7) + bias)) (W64 (WORD64_MOD - delta)) = W64 (fmt_addr + bias)`
    SUBST1_TAC THENL
   [MATCH_MP_TAC X64_W64_SITE_SUB THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `d1 = x64_set_reg d RDI (W64 (fmt_addr + bias))` THEN
  (* Step 2: XOR EAX, EAX *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  SUBGOAL_THEN
    `?r2. x64_current_bytes (x64_dmem d1) (W64 ((a + 7) + bias)) 15 = APPEND x64_out_clear_accept r2`
    (X_CHOOSE_THEN `r2:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "d1" THEN REWRITE_TAC[X64_DMEM_SET_REG] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_out_clear_accept; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_CLEAR_ACCEPT_NONE; X64_DECODE_EXTRA_CLEAR_ACCEPT;
                  x64_run_extra_all; X64_W64_SITE_OFFSET] THEN
  SUBGOAL_THEN `(a + 7) + 2 = a + 9` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM ADD_ASSOC] THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  X_GEN_TAC `af:bool` THEN
  ABBREV_TAC `d2 = x64_narrow_result d1 RAX 0 af` THEN
  (* Step 3: CALL printf@PLT *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN
    `?r3. x64_current_bytes (x64_dmem d2) (W64 ((a + 9) + bias)) 15 = APPEND call_bytes r3`
    (X_CHOOSE_THEN `r3:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "d2" THEN EXPAND_TAC "d1" THEN
      REWRITE_TAC[x64_narrow_result; X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS] THEN
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[x64_interp_all; x64_write_mem_all; X64_W64_SITE_OFFSET; W64_ADD_W64;
                  X64_DMEM_SET_REG; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  SUBGOAL_THEN `x64_dmem d2 = x64_dmem d /\ x64_regs d2 RSP = x64_regs d RSP`
    (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THENL
   [EXPAND_TAC "d2" THEN EXPAND_TAC "d1" THEN
    REWRITE_TAC[x64_narrow_result; X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS;
                X64_REGS_SET_REG; X64_REGS_SET_FLAGS; distinctness "reg16"];
    ALL_TAC] THEN
  SUBGOAL_THEN `w64_sub (x64_regs d RSP) (W64 8) = x64_call_sp d` SUBST1_TAC THENL
   [REWRITE_TAC[x64_call_sp]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  SUBGOAL_THEN `(a + 9) + 5 = ret_addr` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM ADD_ASSOC] THEN
    SUBGOAL_THEN `9 + 5 = 14` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ret_addr + bias) + disp = 2633456 + bias` SUBST1_TAC THENL
   [SUBGOAL_THEN `(ret_addr + bias) + disp = (ret_addr + disp) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w)); ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC X64_TERMINATES_BASE THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[X64_DMEM_SET_REG; x64_set_mem; x64_dmem; x64_regs; X64_REGS_SET_REG;
              distinctness "reg16"] THEN
  EXPAND_TAC "d2" THEN EXPAND_TAC "d1" THEN
  REWRITE_TAC[x64_narrow_result; X64_REGS_SET_REG; X64_REGS_SET_FLAGS;
              X64_DMEM_SET_REG; X64_DMEM_SET_FLAGS; distinctness "reg16"]);;

let X64_OUTPUT_SEND_REJECT = prove
 (`!bias d slotOld Q.
     x64_output_loaded (x64_dmem d) bias /\
     x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME slotOld /\
     (!out.
        x64_regs out RDI = W64 (4051 + bias) /\
        x64_regs out RSI = x64_regs d RSI /\
        x64_regs out RDX = x64_regs d RDX /\
        x64_regs out RAX = W64 0 /\
        x64_regs out RSP = x64_call_sp d /\
        x64_dmem out = x64_store 8 (x64_dmem d) (x64_call_sp d) (U64 (W64 (1499985 + bias))) ==>
        Q (MK_x64_state out (W64 (2633456 + bias)))) ==>
     x64_terminates x64_output_step Q (MK_x64_state d (W64 (1499971 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (MATCH_MP X64_OUTPUT_TAGGED_SLICES (ASSUME `x64_output_loaded (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC X64_OUTPUT_SEND_PRINTF_ARM THEN
  MAP_EVERY EXISTS_TAC
    [`slotOld:num`; `x64_out_format_reject`; `x64_out_call_reject`;
     `1495927`; `4051`; `1133471`; `1499985`] THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
   [CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
    MP_TAC (ASSUME `x64_bytes_at (x64_dmem d) (W64 (1499978 + bias)) x64_out_clear_reject`) THEN
    REWRITE_TAC[x64_out_clear_reject; x64_out_clear_accept] THEN DISCH_THEN ACCEPT_TAC;
    CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[x64_out_format_reject; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[x64_out_call_reject; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    ACCEPT_TAC X64_DECODE_NUM_FORMAT_REJECT_NONE;
    ACCEPT_TAC X64_DECODE_EXTRA_FORMAT_REJECT;
    CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
    ACCEPT_TAC X64_DECODE_CALL_REJECT_TARGET;
    ACCEPT_TAC X64_DECODE_CALL_REJECT;
    CONV_TAC NUM_REDUCE_CONV;
    CONV_TAC NUM_REDUCE_CONV]);;

let X64_OUTPUT_SEND_DECLINE = prove
 (`!bias d slotOld Q.
     x64_output_loaded (x64_dmem d) bias /\
     x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME slotOld /\
     (!out.
        x64_regs out RDI = W64 (10259 + bias) /\
        x64_regs out RSI = x64_regs d RSI /\
        x64_regs out RDX = x64_regs d RDX /\
        x64_regs out RAX = W64 0 /\
        x64_regs out RSP = x64_call_sp d /\
        x64_dmem out = x64_store 8 (x64_dmem d) (x64_call_sp d) (U64 (W64 (1500006 + bias))) ==>
        Q (MK_x64_state out (W64 (2633456 + bias)))) ==>
     x64_terminates x64_output_step Q (MK_x64_state d (W64 (1499992 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (MATCH_MP X64_OUTPUT_TAGGED_SLICES (ASSUME `x64_output_loaded (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC X64_OUTPUT_SEND_PRINTF_ARM THEN
  MAP_EVERY EXISTS_TAC
    [`slotOld:num`; `x64_out_format_decline`; `x64_out_call_decline`;
     `1489740`; `10259`; `1133450`; `1500006`] THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
   [CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
    MP_TAC (ASSUME `x64_bytes_at (x64_dmem d) (W64 (1499999 + bias)) x64_out_clear_decline`) THEN
    REWRITE_TAC[x64_out_clear_decline; x64_out_clear_accept] THEN DISCH_THEN ACCEPT_TAC;
    CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[x64_out_format_decline; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[x64_out_call_decline; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    ACCEPT_TAC X64_DECODE_NUM_FORMAT_DECLINE_NONE;
    ACCEPT_TAC X64_DECODE_EXTRA_FORMAT_DECLINE;
    CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
    ACCEPT_TAC X64_DECODE_CALL_DECLINE_TARGET;
    ACCEPT_TAC X64_DECODE_CALL_DECLINE;
    CONV_TAC NUM_REDUCE_CONV;
    CONV_TAC NUM_REDUCE_CONV]);;

let X64_OUTPUT_SEND_ERROR = prove
 (`!bias d slotOld Q.
     x64_output_loaded (x64_dmem d) bias /\
     x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME slotOld /\
     (!out.
        x64_regs out RDI = W64 (4241 + bias) /\
        x64_regs out RSI = x64_regs d RSI /\
        x64_regs out RDX = x64_regs d RDX /\
        x64_regs out RAX = W64 0 /\
        x64_regs out RSP = x64_call_sp d /\
        x64_dmem out = x64_store 8 (x64_dmem d) (x64_call_sp d) (U64 (W64 (1500027 + bias))) ==>
        Q (MK_x64_state out (W64 (2633456 + bias)))) ==>
     x64_terminates x64_output_step Q (MK_x64_state d (W64 (1500013 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (MATCH_MP X64_OUTPUT_TAGGED_SLICES (ASSUME `x64_output_loaded (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC X64_OUTPUT_SEND_PRINTF_ARM THEN
  MAP_EVERY EXISTS_TAC
    [`slotOld:num`; `x64_out_format_error`; `x64_out_call_error`;
     `1495779`; `4241`; `1133429`; `1500027`] THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THENL
   [CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
    MP_TAC (ASSUME `x64_bytes_at (x64_dmem d) (W64 (1500020 + bias)) x64_out_clear_error`) THEN
    REWRITE_TAC[x64_out_clear_error; x64_out_clear_accept] THEN DISCH_THEN ACCEPT_TAC;
    CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[x64_out_format_error; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[x64_out_call_error; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    ACCEPT_TAC X64_DECODE_NUM_FORMAT_ERROR_NONE;
    ACCEPT_TAC X64_DECODE_EXTRA_FORMAT_ERROR;
    CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
    ACCEPT_TAC X64_DECODE_CALL_ERROR_TARGET;
    ACCEPT_TAC X64_DECODE_CALL_ERROR;
    CONV_TAC NUM_REDUCE_CONV;
    CONV_TAC NUM_REDUCE_CONV]);;

(* Class dispatch at 1499961 + bias: CMP EAX, 2; JE +26; CMP EAX, 1; JNE +42 -> printf@PLT *)
let X64_OUTPUT_CHOOSE_FORMAT = prove
 (`!bias d cls slotOld Q.
     x64_output_loaded (x64_dmem d) bias /\
     x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME slotOld /\
     x64_regs d RAX = W64 cls /\
     cls < 4 /\
     (!out.
        x64_regs out RDI = W64 (x64_out_format_of cls + bias) /\
        x64_regs out RSI = x64_regs d RSI /\
        x64_regs out RDX = x64_regs d RDX /\
        x64_regs out RAX = W64 0 /\
        x64_regs out RSP = x64_call_sp d /\
        x64_dmem out = x64_store 8 (x64_dmem d) (x64_call_sp d)
                         (U64 (W64 (x64_out_resume_at cls + bias))) ==>
        Q (MK_x64_state out (W64 (2633456 + bias)))) ==>
     x64_terminates x64_output_step Q (MK_x64_state d (W64 (1499961 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (MATCH_MP X64_OUTPUT_TAGGED_SLICES (ASSUME `x64_output_loaded (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* Step 1: CMP EAX, 2 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  SUBGOAL_THEN
    `?r1. x64_current_bytes (x64_dmem d) (W64 (1499961 + bias)) 15 = APPEND x64_out_compare_decline r1`
    (X_CHOOSE_THEN `r1:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_out_compare_decline; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_COMPARE_DECLINE_NONE; X64_DECODE_EXTRA_COMPARE_DECLINE;
                  x64_run_extra_all; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  ABBREV_TAC `d1 = x64_set_flags d (x64_cmp_flags32 (x64_lo32 (U64 (W64 cls))) (x64_lo32 (U64 (W64 2))))` THEN
  (* Step 2: JE +26 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN
    `?r2. x64_current_bytes (x64_dmem d1) (W64 (1499964 + bias)) 15 = APPEND x64_out_branch_decline r2`
    (X_CHOOSE_THEN `r2:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "d1" THEN REWRITE_TAC[X64_DMEM_SET_FLAGS] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_out_branch_decline; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_BRANCH_DECLINE; x64_interp_all; X64_BRANCH_DECLINE_TARGET;
                  X64_W64_SITE_OFFSET; W64_ADD_W64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  SUBGOAL_THEN `x64_test_cond CE (x64_stat d1) <=> cls = 2` SUBST1_TAC THENL
   [EXPAND_TAC "d1" THEN REWRITE_TAC[x64_set_flags; x64_stat] THEN
    MATCH_MP_TAC X64_CMP32_SMALL_EQ THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN `1499964 + 2 = 1499966` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `(1499966 + bias) + 26 = 1499992 + bias` SUBST1_TAC THENL
   [SUBGOAL_THEN `(1499966 + bias) + 26 = (1499966 + 26) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  ASM_CASES_TAC `cls = 2` THEN ASM_REWRITE_TAC[] THENL
   [(* cls = 2: decline *)
    MATCH_MP_TAC X64_OUTPUT_SEND_DECLINE THEN EXISTS_TAC `slotOld:num` THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "d1" THEN REWRITE_TAC[X64_DMEM_SET_FLAGS] THEN FIRST_ASSUM ACCEPT_TAC;
      EXPAND_TAC "d1" THEN REWRITE_TAC[x64_call_sp; X64_DMEM_SET_FLAGS; X64_REGS_SET_FLAGS] THEN
      REWRITE_TAC[GSYM x64_call_sp] THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `out:x64_data` THEN EXPAND_TAC "d1" THEN
      REWRITE_TAC[x64_call_sp; X64_DMEM_SET_FLAGS; X64_REGS_SET_FLAGS] THEN
      REWRITE_TAC[GSYM x64_call_sp] THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[x64_out_format_of; x64_out_resume_at]];
    (* cls <> 2: Step 3: CMP EAX, 1 *)
    MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
    SUBGOAL_THEN
      `?r3. x64_current_bytes (x64_dmem d1) (W64 (1499966 + bias)) 15 = APPEND x64_out_compare_reject r3`
      (X_CHOOSE_THEN `r3:byte8 list` ASSUME_TAC) THENL
     [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
       [EXPAND_TAC "d1" THEN REWRITE_TAC[X64_DMEM_SET_FLAGS] THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[x64_out_compare_reject; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    ASM_REWRITE_TAC[X64_DECODE_NUM_COMPARE_REJECT_NONE; X64_DECODE_EXTRA_COMPARE_REJECT;
                    x64_run_extra_all; X64_W64_SITE_OFFSET] THEN
    CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
    SUBGOAL_THEN `x64_regs d1 RAX = W64 cls` SUBST1_TAC THENL
     [EXPAND_TAC "d1" THEN REWRITE_TAC[X64_REGS_SET_FLAGS] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ABBREV_TAC `d2 = x64_set_flags d1 (x64_cmp_flags32 (x64_lo32 (U64 (W64 cls))) (x64_lo32 (U64 (W64 1))))` THEN
    (* Step 4: JNE +42 *)
    MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
    MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
    SUBGOAL_THEN
      `?r4. x64_current_bytes (x64_dmem d2) (W64 (1499969 + bias)) 15 = APPEND x64_out_branch_error r4`
      (X_CHOOSE_THEN `r4:byte8 list` ASSUME_TAC) THENL
     [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
       [EXPAND_TAC "d2" THEN EXPAND_TAC "d1" THEN REWRITE_TAC[X64_DMEM_SET_FLAGS] THEN
        FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[x64_out_branch_error; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    ASM_REWRITE_TAC[X64_DECODE_BRANCH_ERROR; x64_interp_all; X64_BRANCH_ERROR_TARGET;
                    X64_W64_SITE_OFFSET; W64_ADD_W64; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    SUBGOAL_THEN `x64_test_cond CNE (x64_stat d2) <=> ~(cls = 1)` SUBST1_TAC THENL
     [EXPAND_TAC "d2" THEN REWRITE_TAC[x64_set_flags; x64_stat; x64_test_cond] THEN
      MP_TAC (SPECL [`cls:num`; `1`] X64_CMP32_SMALL_EQ) THEN
      ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV]; ALL_TAC] THEN
      REWRITE_TAC[x64_test_cond] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `1499969 + 2 = 1499971` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    SUBGOAL_THEN `(1499971 + bias) + 42 = 1500013 + bias` SUBST1_TAC THENL
     [SUBGOAL_THEN `(1499971 + bias) + 42 = (1499971 + 42) + bias` SUBST1_TAC THENL
       [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
        AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    ASM_CASES_TAC `cls = 1` THEN ASM_REWRITE_TAC[] THENL
     [(* cls = 1: reject *)
      MATCH_MP_TAC X64_OUTPUT_SEND_REJECT THEN EXISTS_TAC `slotOld:num` THEN
      REPEAT CONJ_TAC THENL
       [EXPAND_TAC "d2" THEN EXPAND_TAC "d1" THEN REWRITE_TAC[X64_DMEM_SET_FLAGS] THEN
        FIRST_ASSUM ACCEPT_TAC;
        EXPAND_TAC "d2" THEN EXPAND_TAC "d1" THEN
        REWRITE_TAC[x64_call_sp; X64_DMEM_SET_FLAGS; X64_REGS_SET_FLAGS] THEN
        REWRITE_TAC[GSYM x64_call_sp] THEN FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `out:x64_data` THEN EXPAND_TAC "d2" THEN EXPAND_TAC "d1" THEN
        REWRITE_TAC[x64_call_sp; X64_DMEM_SET_FLAGS; X64_REGS_SET_FLAGS] THEN
        REWRITE_TAC[GSYM x64_call_sp] THEN DISCH_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[x64_out_format_of; x64_out_resume_at] THEN
        CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]];
      (* cls <> 2 /\ cls <> 1: error *)
      MATCH_MP_TAC X64_OUTPUT_SEND_ERROR THEN EXISTS_TAC `slotOld:num` THEN
      REPEAT CONJ_TAC THENL
       [EXPAND_TAC "d2" THEN EXPAND_TAC "d1" THEN REWRITE_TAC[X64_DMEM_SET_FLAGS] THEN
        FIRST_ASSUM ACCEPT_TAC;
        EXPAND_TAC "d2" THEN EXPAND_TAC "d1" THEN
        REWRITE_TAC[x64_call_sp; X64_DMEM_SET_FLAGS; X64_REGS_SET_FLAGS] THEN
        REWRITE_TAC[GSYM x64_call_sp] THEN FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `out:x64_data` THEN EXPAND_TAC "d2" THEN EXPAND_TAC "d1" THEN
        REWRITE_TAC[x64_call_sp; X64_DMEM_SET_FLAGS; X64_REGS_SET_FLAGS] THEN
        REWRITE_TAC[GSYM x64_call_sp] THEN DISCH_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[x64_out_format_of; x64_out_resume_at]]]]);;

let x64_tagged_call_post = new_definition
 `x64_tagged_call_post (bias:num) (d:x64_data) (out:x64_data) <=>
    let x = x64_regs d RDI in
    x64_regs out RDI = W64 (x64_out_format_of (x64_out_tag x) + bias) /\
    x64_regs out RSI = W64 ((if x64_out_why x = 0 then 4286 else 11080) + bias) /\
    x64_out_message (x64_dmem d) bias x (x64_regs out RDX) /\
    x64_regs out RAX = W64 0 /\
    x64_regs out RSP = x64_call_sp d /\
    x64_dmem out = x64_store 8 (x64_dmem d) (x64_call_sp d)
                     (U64 (W64 (x64_out_resume_at (x64_out_tag x) + bias)))`;;

let X64_OUTPUT_TAGGED_CALL = prove
 (`!bias d slotOld Q.
     x64_output_loaded (x64_dmem d) bias /\
     ~(x64_regs d RSI = W64 1) /\
     ~(x64_regs d RSI = W64 0) /\
     x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME slotOld /\
     (U64 (x64_regs d RDI) <= 639 ==>
      ?raw. x64_load 4 (x64_dmem d) (x64_out_table_entry bias (x64_out_why (x64_regs d RDI))) = SOME raw) /\
     (!out. x64_tagged_call_post bias d out ==> Q (MK_x64_state out (W64 (2633456 + bias)))) ==>
     x64_terminates x64_output_step Q (MK_x64_state d (W64 (1499827 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* Stage 1: Entry dispatch -> 1499896 + bias *)
  MATCH_MP_TAC X64_TERMINATES_BIND THEN
  EXISTS_TAC `\s. ?af. s = MK_x64_state
      (x64_set_flags (x64_compared_rsi1 d) (x64_flags_from_result (x64_regs d RSI) F af F))
      (W64 (1499896 + bias))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_OUTPUT_TAGGED_ENTRY THEN REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `af:bool` THEN BETA_TAC THEN EXISTS_TAC `af:bool` THEN REFL_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `s1:x64_state` THEN BETA_TAC THEN
  DISCH_THEN (X_CHOOSE_THEN `af0:bool` SUBST1_TAC) THEN
  ABBREV_TAC `d1 = x64_set_flags (x64_compared_rsi1 d) (x64_flags_from_result (x64_regs d RSI) F af0 F)` THEN
  SUBGOAL_THEN `x64_dmem d1 = x64_dmem d /\ x64_regs d1 RSP = x64_regs d RSP /\ x64_regs d1 RDI = x64_regs d RDI`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THENL
   [EXPAND_TAC "d1" THEN REWRITE_TAC[x64_compared_rsi1; X64_DMEM_SET_FLAGS; X64_REGS_SET_FLAGS];
    ALL_TAC] THEN
  (* Stage 2: Index decode -> 1499933 or 1499917 + bias *)
  MATCH_MP_TAC X64_TERMINATES_BIND THEN
  EXISTS_TAC
    `\s. ?d2.
       s = MK_x64_state d2 (W64 ((if 639 < U64 (x64_regs d RDI) then 1499933 else 1499917) + bias)) /\
       x64_dmem d2 = x64_dmem d /\
       x64_regs d2 RSP = x64_regs d RSP /\
       x64_regs d2 RAX = W64 (x64_out_tag (x64_regs d RDI)) /\
       U64 (x64_regs d2 RCX) = x64_out_why (x64_regs d RDI)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_OUTPUT_INDEX_RUN THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      X_GEN_TAC `d2:x64_data` THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      BETA_TAC THEN EXISTS_TAC `d2:x64_data` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `s2:x64_state` THEN BETA_TAC THEN
  DISCH_THEN (X_CHOOSE_THEN `d2:x64_data`
    (CONJUNCTS_THEN2 SUBST1_TAC (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
  (* Stage 3: Message lookup -> 1499940 + bias *)
  MATCH_MP_TAC X64_TERMINATES_BIND THEN
  EXISTS_TAC
    `\s. ?d3.
       s = MK_x64_state d3 (W64 (1499940 + bias)) /\
       x64_dmem d3 = x64_dmem d /\
       x64_regs d3 RSP = x64_regs d RSP /\
       x64_regs d3 RAX = W64 (x64_out_tag (x64_regs d RDI)) /\
       U64 (x64_regs d3 RCX) = x64_out_why (x64_regs d RDI) /\
       x64_out_message (x64_dmem d) bias (x64_regs d RDI) (x64_regs d3 RDX)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_OUTPUT_MESSAGE_RUN THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `d3:x64_data` THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      BETA_TAC THEN EXISTS_TAC `d3:x64_data` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `x64_out_message (x64_dmem d2) bias (x64_regs d RDI) (x64_regs d3 RDX)` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `s3:x64_state` THEN BETA_TAC THEN
  DISCH_THEN (X_CHOOSE_THEN `d3:x64_data`
    (CONJUNCTS_THEN2 SUBST1_TAC (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
  (* Stage 4: Separator selection -> 1499961 + bias *)
  MATCH_MP_TAC X64_TERMINATES_BIND THEN
  EXISTS_TAC
    `\s. ?d4.
       s = MK_x64_state d4 (W64 (1499961 + bias)) /\
       x64_dmem d4 = x64_dmem d /\
       x64_regs d4 RSP = x64_regs d RSP /\
       x64_regs d4 RAX = W64 (x64_out_tag (x64_regs d RDI)) /\
       x64_regs d4 RDX = x64_regs d3 RDX /\
       x64_regs d4 RSI = W64 ((if x64_out_why (x64_regs d RDI) = 0 then 4286 else 11080) + bias)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_OUTPUT_SEPARATOR_RUN THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      X_GEN_TAC `d4:x64_data` THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      BETA_TAC THEN EXISTS_TAC `d4:x64_data` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `s4:x64_state` THEN BETA_TAC THEN
  DISCH_THEN (X_CHOOSE_THEN `d4:x64_data`
    (CONJUNCTS_THEN2 SUBST1_TAC (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
  (* Stage 5: Format & CALL printf@PLT *)
  MATCH_MP_TAC (SPECL [`bias:num`; `d4:x64_data`; `x64_out_tag (x64_regs d RDI)`; `slotOld:num`]
    X64_OUTPUT_CHOOSE_FORMAT) THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[x64_call_sp] THEN REWRITE_TAC[GSYM x64_call_sp] THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[x64_out_tag] THEN REWRITE_TAC[MOD_LT_EQ] THEN CONV_TAC NUM_REDUCE_CONV;
    X_GEN_TAC `out:x64_data` THEN ASM_REWRITE_TAC[x64_call_sp] THEN
    REWRITE_TAC[GSYM x64_call_sp] THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[x64_tagged_call_post; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Part 5: Unified 4-Path Output Boundary (`X64OutputBoundary.v`) and        *)
(* Full 4-Path PLT-to-Libc Dispatch (`X64PLTDispatch.v`)                     *)
(* ------------------------------------------------------------------------- *)
let x64_accepted = new_definition
 `x64_accepted (x:word64) (y:word64) <=> y = W64 0 /\ x = CHECKER_ACCEPT`;;

let x64_output_boundary_post = new_definition
 `x64_output_boundary_post (bias:num) (d:x64_data) (s:x64_state) <=>
    if x64_accepted (x64_regs d RDI) (x64_regs d RSI) then
      s = MK_x64_state
            (x64_call_state (x64_set_reg d RDI (W64 (10639 + bias))) (W64 (1499875 + bias)))
            (W64 (2633632 + bias))
    else if x64_regs d RSI = W64 1 then
      s = MK_x64_state
            (x64_call_state
               (x64_set_reg (x64_compared_rsi1 d) RDI (W64 (11070 + bias)))
               (W64 (1499891 + bias)))
            (W64 (2633632 + bias))
    else if x64_regs d RSI = W64 0 then
      ?out.
        s = MK_x64_state out (W64 (2633456 + bias)) /\
        x64_regs out RDI = W64 (4713 + bias) /\
        x64_regs out RSI = x64_regs d RDI /\
        x64_regs out RAX = W64 0 /\
        x64_regs out RSP = x64_call_sp d /\
        x64_dmem out = x64_store 8 (x64_dmem d) (x64_call_sp d) (U64 (W64 (1499858 + bias)))
    else
      ?out.
        s = MK_x64_state out (W64 (2633456 + bias)) /\
        x64_tagged_call_post bias d out`;;

let x64_libc_boundary_post = new_definition
 `x64_libc_boundary_post (bias:num) (value:num->word64) (d:x64_data) (s:x64_state) <=>
    if x64_accepted (x64_regs d RDI) (x64_regs d RSI) then
      s = MK_x64_state
            (x64_call_state (x64_set_reg d RDI (W64 (10639 + bias))) (W64 (1499875 + bias)))
            (value 2642560)
    else if x64_regs d RSI = W64 1 then
      s = MK_x64_state
            (x64_call_state
               (x64_set_reg (x64_compared_rsi1 d) RDI (W64 (11070 + bias)))
               (W64 (1499891 + bias)))
            (value 2642560)
    else if x64_regs d RSI = W64 0 then
      ?out.
        s = MK_x64_state out (value 2642472) /\
        x64_regs out RDI = W64 (4713 + bias) /\
        x64_regs out RSI = x64_regs d RDI /\
        x64_regs out RAX = W64 0 /\
        x64_regs out RSP = x64_call_sp d /\
        x64_dmem out = x64_store 8 (x64_dmem d) (x64_call_sp d) (U64 (W64 (1499858 + bias)))
    else
      ?out.
        s = MK_x64_state out (value 2642472) /\
        x64_tagged_call_post bias d out`;;

let X64_OUTPUT_PRINT_BOUNDARY = prove
 (`!bias d slotOld.
     x64_output_loaded (x64_dmem d) bias /\
     x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME slotOld /\
     (U64 (x64_regs d RDI) <= 639 ==>
      ?raw. x64_load 4 (x64_dmem d) (x64_out_table_entry bias (x64_out_why (x64_regs d RDI))) = SOME raw) ==>
     x64_terminates x64_output_step (x64_output_boundary_post bias d)
       (MK_x64_state d
          (W64 ((if x64_accepted (x64_regs d RDI) (x64_regs d RSI) then 1499863 else 1499827) + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_CASES_TAC `x64_accepted (x64_regs d RDI) (x64_regs d RSI)` THEN ASM_REWRITE_TAC[] THENL
   [(* Path 1: accept -> puts@PLT *)
    MATCH_MP_TAC X64_OUTPUT_ACCEPT_CALL THEN EXISTS_TAC `slotOld:num` THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[x64_output_boundary_post] THEN ASM_REWRITE_TAC[];
    ASM_CASES_TAC `x64_regs d RSI = W64 1` THENL
     [(* Path 2: resource -> puts@PLT *)
      MATCH_MP_TAC X64_OUTPUT_RESOURCE_CALL THEN EXISTS_TAC `slotOld:num` THEN
      REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
      REWRITE_TAC[x64_output_boundary_post] THEN ASM_REWRITE_TAC[];
      ASM_CASES_TAC `x64_regs d RSI = W64 0` THENL
       [(* Path 3: ok -> printf@PLT *)
        MATCH_MP_TAC X64_OUTPUT_OK_CALL THEN EXISTS_TAC `slotOld:num` THEN
        REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
        X_GEN_TAC `out:x64_data` THEN DISCH_TAC THEN
        REWRITE_TAC[x64_output_boundary_post] THEN ASM_REWRITE_TAC[] THEN
        EXISTS_TAC `out:x64_data` THEN ASM_REWRITE_TAC[];
        (* Path 4: tagged (decline / reject / error) -> printf@PLT *)
        MATCH_MP_TAC X64_OUTPUT_TAGGED_CALL THEN EXISTS_TAC `slotOld:num` THEN
        REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
        X_GEN_TAC `out:x64_data` THEN DISCH_TAC THEN
        REWRITE_TAC[x64_output_boundary_post] THEN ASM_REWRITE_TAC[] THEN
        EXISTS_TAC `out:x64_data` THEN ASM_REWRITE_TAC[]]]]);;

let X64_PLT_TAGGED_TO_LIBC = prove
 (`!bias value d sp slotOld Q.
     x64_output_loaded (x64_dmem d) bias /\
     x64_plt_loaded bias value (x64_dmem d) /\
     ~(x64_regs d RSI = W64 1) /\
     ~(x64_regs d RSI = W64 0) /\
     x64_regs d RSP = W64 (sp + 8) /\
     2642696 + bias <= sp /\
     sp + 8 < WORD64_MOD /\
     x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME slotOld /\
     (U64 (x64_regs d RDI) <= 639 ==>
      ?raw. x64_load 4 (x64_dmem d) (x64_out_table_entry bias (x64_out_why (x64_regs d RDI))) = SOME raw) /\
     (!out. x64_tagged_call_post bias d out ==> Q (MK_x64_state out (value 2642472))) ==>
     x64_terminates x64_plt_step Q (MK_x64_state d (W64 (1499827 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC X64_TERMINATES_BIND THEN
  EXISTS_TAC `\s. ?out. s = MK_x64_state out (W64 (2633456 + bias)) /\ x64_tagged_call_post bias d out` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_PLT_TERMINATES_LIFT_OUTPUT THEN
    MATCH_MP_TAC X64_OUTPUT_TAGGED_CALL THEN EXISTS_TAC `slotOld:num` THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `out:x64_data` THEN DISCH_TAC THEN BETA_TAC THEN
    EXISTS_TAC `out:x64_data` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `s:x64_state` THEN BETA_TAC THEN
  DISCH_THEN (X_CHOOSE_THEN `out:x64_data` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_PLT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_PLT_PRINTF_STEP THEN EXISTS_TAC `value:num->word64` THEN CONJ_TAC THENL
   [MP_TAC (REWRITE_RULE[x64_tagged_call_post; LET_DEF; LET_END_DEF]
      (ASSUME `x64_tagged_call_post bias d out`)) THEN
    CONV_TAC (LAND_CONV (REDEPTH_CONV BETA_CONV)) THEN
    DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    ASM_REWRITE_TAC[x64_call_sp; X64_W64_SUB_8] THEN
    MATCH_MP_TAC X64_STORE_PRESERVES_PLT_LOADED THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC X64_TERMINATES_BASE THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* Unified 4-Path PLT-to-Libc Capstone:
   Every post-JE branch of `print_verdict` (`accept`, `resource`, `ok`, and
   `tagged` -> `decline`/`reject`/`error`) terminates under the full concrete
   `x64_plt_step` machine directly at the resolved libc entry point
   `value 2642560` (`puts`) or `value 2642472` (`printf`) with exact ABI args
   and return address pushed on the stack! *)
let X64_PLT_ALL_PATHS_TO_LIBC = prove
 (`!bias value d sp slotOld.
     x64_output_loaded (x64_dmem d) bias /\
     x64_plt_loaded bias value (x64_dmem d) /\
     x64_regs d RSP = W64 (sp + 8) /\
     2642696 + bias <= sp /\
     sp + 8 < WORD64_MOD /\
     x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME slotOld /\
     (U64 (x64_regs d RDI) <= 639 ==>
      ?raw. x64_load 4 (x64_dmem d) (x64_out_table_entry bias (x64_out_why (x64_regs d RDI))) = SOME raw) ==>
     x64_terminates x64_plt_step (x64_libc_boundary_post bias value d)
       (MK_x64_state d
          (W64 ((if x64_accepted (x64_regs d RDI) (x64_regs d RSI) then 1499863 else 1499827) + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_CASES_TAC `x64_accepted (x64_regs d RDI) (x64_regs d RSI)` THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC X64_PLT_ACCEPT_TO_LIBC THEN
    MAP_EVERY EXISTS_TAC [`value:num->word64`; `sp:num`; `slotOld:num`] THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[x64_libc_boundary_post] THEN ASM_REWRITE_TAC[];
    ASM_CASES_TAC `x64_regs d RSI = W64 1` THENL
     [MATCH_MP_TAC X64_PLT_RESOURCE_TO_LIBC THEN
      MAP_EVERY EXISTS_TAC [`value:num->word64`; `sp:num`; `slotOld:num`] THEN
      REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
      REWRITE_TAC[x64_libc_boundary_post] THEN ASM_REWRITE_TAC[];
      ASM_CASES_TAC `x64_regs d RSI = W64 0` THENL
       [MATCH_MP_TAC X64_PLT_OK_TO_LIBC THEN
        MAP_EVERY EXISTS_TAC [`value:num->word64`; `sp:num`; `slotOld:num`] THEN
        REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
        X_GEN_TAC `out:x64_data` THEN DISCH_TAC THEN
        REWRITE_TAC[x64_libc_boundary_post] THEN ASM_REWRITE_TAC[] THEN
        EXISTS_TAC `out:x64_data` THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC X64_PLT_TAGGED_TO_LIBC THEN
        MAP_EVERY EXISTS_TAC [`value:num->word64`; `sp:num`; `slotOld:num`] THEN
        REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
        X_GEN_TAC `out:x64_data` THEN DISCH_TAC THEN
        REWRITE_TAC[x64_libc_boundary_post] THEN ASM_REWRITE_TAC[] THEN
        EXISTS_TAC `out:x64_data` THEN ASM_REWRITE_TAC[]]]]);;

(* ------------------------------------------------------------------------- *)
(* Closedness and axiom self-audit                                           *)
(* ------------------------------------------------------------------------- *)
let x64_numeric_output_tagged_theorems =
 [ "X64_OUTPUT_TAGGED_SLICES", X64_OUTPUT_TAGGED_SLICES;
   "BIT_OP_AND_ZERO", BIT_OP_AND_ZERO;
   "ODD_EQ_MOD_2", ODD_EQ_MOD_2;
   "BIT_OP_AND_3", BIT_OP_AND_3;
   "BYTES_MODULUS_4", BYTES_MODULUS_4;
   "X64_LO32_W64_LO32", X64_LO32_W64_LO32;
   "X64_LO32_MOD_4", X64_LO32_MOD_4;
   "X64_W64_AND_LO32_3", X64_W64_AND_LO32_3;
   "X64_W64_SHR_2", X64_W64_SHR_2;
   "X64_U64_W64_DIV_4", X64_U64_W64_DIV_4;
   "X64_SUB_CARRY_UNSIGNED", X64_SUB_CARRY_UNSIGNED;
   "X64_CMP_ABOVE_639", X64_CMP_ABOVE_639;
   "X64_CMP32_SMALL_EQ", X64_CMP32_SMALL_EQ;
   "X64_LOAD_BOUND", X64_LOAD_BOUND;
   "X64_TABLE_EVAL_ADDR", X64_TABLE_EVAL_ADDR;
   "X64_DECODE_COPY_CODE", X64_DECODE_COPY_CODE;
   "X64_DECODE_NUM_MASK_CODE_NONE", X64_DECODE_NUM_MASK_CODE_NONE;
   "X64_DECODE_EXTRA_MASK_CODE", X64_DECODE_EXTRA_MASK_CODE;
   "X64_DECODE_COPY_REASON", X64_DECODE_COPY_REASON;
   "X64_DECODE_SHIFT_REASON", X64_DECODE_SHIFT_REASON;
   "X64_DECODE_COMPARE_REASON", X64_DECODE_COMPARE_REASON;
   "X64_BRANCH_UNKNOWN_TARGET", X64_BRANCH_UNKNOWN_TARGET;
   "X64_DECODE_BRANCH_UNKNOWN", X64_DECODE_BRANCH_UNKNOWN;
   "X64_DECODE_NUM_REASON_TABLE_NONE", X64_DECODE_NUM_REASON_TABLE_NONE;
   "X64_DECODE_EXTRA_REASON_TABLE", X64_DECODE_EXTRA_REASON_TABLE;
   "X64_DECODE_NUM_SIGN_OFFSET_NONE", X64_DECODE_NUM_SIGN_OFFSET_NONE;
   "X64_DECODE_EXTRA_SIGN_OFFSET", X64_DECODE_EXTRA_SIGN_OFFSET;
   "X64_DECODE_ADD_TABLE", X64_DECODE_ADD_TABLE;
   "X64_JUMP_MESSAGE_TARGET", X64_JUMP_MESSAGE_TARGET;
   "X64_DECODE_JUMP_MESSAGE", X64_DECODE_JUMP_MESSAGE;
   "X64_DECODE_NUM_UNKNOWN_PTR_NONE", X64_DECODE_NUM_UNKNOWN_PTR_NONE;
   "X64_DECODE_EXTRA_UNKNOWN_PTR", X64_DECODE_EXTRA_UNKNOWN_PTR;
   "X64_DECODE_NUM_TEST_REASON_NONE", X64_DECODE_NUM_TEST_REASON_NONE;
   "X64_DECODE_EXTRA_TEST_REASON", X64_DECODE_EXTRA_TEST_REASON;
   "X64_DECODE_NUM_EMPTY_PTR_NONE", X64_DECODE_NUM_EMPTY_PTR_NONE;
   "X64_DECODE_EXTRA_EMPTY_PTR", X64_DECODE_EXTRA_EMPTY_PTR;
   "X64_DECODE_NUM_SEPARATOR_PTR_NONE", X64_DECODE_NUM_SEPARATOR_PTR_NONE;
   "X64_DECODE_EXTRA_SEPARATOR_PTR", X64_DECODE_EXTRA_SEPARATOR_PTR;
   "X64_DECODE_SELECT_SEPARATOR", X64_DECODE_SELECT_SEPARATOR;
   "X64_DECODE_NUM_COMPARE_DECLINE_NONE", X64_DECODE_NUM_COMPARE_DECLINE_NONE;
   "X64_DECODE_EXTRA_COMPARE_DECLINE", X64_DECODE_EXTRA_COMPARE_DECLINE;
   "X64_BRANCH_DECLINE_TARGET", X64_BRANCH_DECLINE_TARGET;
   "X64_DECODE_BRANCH_DECLINE", X64_DECODE_BRANCH_DECLINE;
   "X64_DECODE_NUM_COMPARE_REJECT_NONE", X64_DECODE_NUM_COMPARE_REJECT_NONE;
   "X64_DECODE_EXTRA_COMPARE_REJECT", X64_DECODE_EXTRA_COMPARE_REJECT;
   "X64_BRANCH_ERROR_TARGET", X64_BRANCH_ERROR_TARGET;
   "X64_DECODE_BRANCH_ERROR", X64_DECODE_BRANCH_ERROR;
   "X64_DECODE_NUM_FORMAT_REJECT_NONE", X64_DECODE_NUM_FORMAT_REJECT_NONE;
   "X64_DECODE_EXTRA_FORMAT_REJECT", X64_DECODE_EXTRA_FORMAT_REJECT;
   "X64_DECODE_CALL_REJECT_TARGET", X64_DECODE_CALL_REJECT_TARGET;
   "X64_DECODE_CALL_REJECT", X64_DECODE_CALL_REJECT;
   "X64_DECODE_NUM_FORMAT_DECLINE_NONE", X64_DECODE_NUM_FORMAT_DECLINE_NONE;
   "X64_DECODE_EXTRA_FORMAT_DECLINE", X64_DECODE_EXTRA_FORMAT_DECLINE;
   "X64_DECODE_CALL_DECLINE_TARGET", X64_DECODE_CALL_DECLINE_TARGET;
   "X64_DECODE_CALL_DECLINE", X64_DECODE_CALL_DECLINE;
   "X64_DECODE_NUM_FORMAT_ERROR_NONE", X64_DECODE_NUM_FORMAT_ERROR_NONE;
   "X64_DECODE_EXTRA_FORMAT_ERROR", X64_DECODE_EXTRA_FORMAT_ERROR;
   "X64_DECODE_CALL_ERROR_TARGET", X64_DECODE_CALL_ERROR_TARGET;
   "X64_DECODE_CALL_ERROR", X64_DECODE_CALL_ERROR;
   "X64_OUTPUT_INDEX_RUN", X64_OUTPUT_INDEX_RUN;
   "X64_OUTPUT_MESSAGE_RUN", X64_OUTPUT_MESSAGE_RUN;
   "X64_OUTPUT_SEPARATOR_RUN", X64_OUTPUT_SEPARATOR_RUN;
   "X64_OUTPUT_SEND_PRINTF_ARM", X64_OUTPUT_SEND_PRINTF_ARM;
   "X64_OUTPUT_SEND_REJECT", X64_OUTPUT_SEND_REJECT;
   "X64_OUTPUT_SEND_DECLINE", X64_OUTPUT_SEND_DECLINE;
   "X64_OUTPUT_SEND_ERROR", X64_OUTPUT_SEND_ERROR;
   "X64_OUTPUT_CHOOSE_FORMAT", X64_OUTPUT_CHOOSE_FORMAT;
   "X64_OUTPUT_TAGGED_CALL", X64_OUTPUT_TAGGED_CALL;
   "X64_OUTPUT_PRINT_BOUNDARY", X64_OUTPUT_PRINT_BOUNDARY;
   "X64_PLT_TAGGED_TO_LIBC", X64_PLT_TAGGED_TO_LIBC;
   "X64_PLT_ALL_PATHS_TO_LIBC", X64_PLT_ALL_PATHS_TO_LIBC ];;

let () =
  List.iter
    (fun (name, th) ->
      if hyp th <> [] || frees (concl th) <> [] then
        failwith ("Non-closed X64 numeric output tagged theorem: " ^ name);
      Printf.printf "[X64 NUMERIC OUTPUT TAGGED VERIFIED] %s\n%!" name)
    x64_numeric_output_tagged_theorems;
  if List.length (axioms ()) <> 3 then
    failwith "Unexpected HOL Light axiom count in x64_numeric_output_tagged";;
