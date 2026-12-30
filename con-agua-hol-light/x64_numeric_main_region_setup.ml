(* ========================================================================= *)
(* x64_numeric_main_region_setup.ml: Faithful HOL Light port of              *)
(* `X64CallerExecution.v`, `X64MainRegionSetup.v`, `X64MainRegionCall.v`,    *)
(* `X64MainRegionReturn.v`, and `X64MainAdvise.v` (plus read-only PT_LOAD    *)
(* constant embedding and 64-bit page-mask bitwise algebra) over genuine     *)
(* fixed-width `word64`/`byte8` and concrete label-free execution.           *)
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

let step_eval_rs = X64_numeric_output_tagged.step_eval_t;;
let tail_decode_eval_rs = X64_numeric_output_tagged.tail_decode_eval_t;;
let extra_eval_rs = X64_numeric_output_tagged.extra_eval_t;;
let unsigned_le_conv_rs = X64_numeric_output_tagged.unsigned_le_conv_t;;

let rec el_num_conv_rs tm =
  match tm with
  | Comb (Comb (Const ("EL", _), n), xs) ->
      if is_numeral n && dest_numeral n = num_0 then
        (REWR_CONV (CONJUNCT1 EL) THENC REWRITE_CONV [HD]) tm
      else
        let m = dest_numeral n -/ num_1 in
        let step_th = NUM_SUC_CONV (mk_comb (`SUC`, mk_numeral m)) in
        (LAND_CONV (K (SYM step_th)) THENC REWR_CONV (CONJUNCT2 EL) THENC
         REWRITE_CONV [TL] THENC el_num_conv_rs) tm
  | _ -> failwith "el_num_conv_rs";;

let X64_READ_REG64 = prove
 (`!d r k. x64_read_rm_all 8 d (XReg r) k <=> k (x64_regs d r) d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_read_rm_all; BYTES_MODULUS_8] THEN
  SUBGOAL_THEN `U64 (x64_regs d r) MOD WORD64_MOD = U64 (x64_regs d r)` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN REWRITE_TAC[U64_LT]; REWRITE_TAC[W64_U64]]);;

let X64_WRITE_REG64 = prove
 (`!d r v k. x64_write_rm_all 8 d (XReg r) v k <=> k (x64_set_reg d r v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_write_rm_all; BYTES_MODULUS_8] THEN
  SUBGOAL_THEN `U64 v MOD WORD64_MOD = U64 v` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN REWRITE_TAC[U64_LT]; REWRITE_TAC[W64_U64]]);;

(* ------------------------------------------------------------------------- *)
(* Part 1: `X64CallerExecution.v` — REX.B 32-bit group-1 CMP + signed JL     *)
(* ------------------------------------------------------------------------- *)
let x64_decode_compare = new_definition
 `x64_decode_compare (xs:byte8 list) : (x64_extra # num) option =
    match xs with
    | CONS prefix (CONS op args) ->
        if U8 prefix = 65 /\ U8 op = 131 then
          match x64_decode_rm 65 args, x64_signed_le_w64 1 (x64_drop 1 args) with
          | SOME (RDI, XReg r, n), SOME z -> SOME (XCmp32 r z, 4)
          | _ -> NONE
        else NONE
    | _ -> NONE`;;

let x64_caller_fresh = new_definition
 `x64_caller_fresh (p:word64) (xs:byte8 list) <=>
    x64_close_fresh p xs /\ x64_decode_close xs = NONE`;;

let x64_caller_step = new_definition
 `x64_caller_step (P:x64_state->bool) (s:x64_state) <=>
    x64_close_step P s \/
    (let p = x64_pc s in
     let d = x64_machine s in
     let xs = x64_current_bytes (x64_dmem d) p 15 in
     x64_caller_fresh p xs /\
     match x64_decode_compare xs with
     | NONE -> F
     | SOME (op, width) -> x64_run_extra_all d (w64_offset p width) op P)`;;

let X64_CALLER_STEP_MONO = prove
 (`!P Q. (!t. P t ==> Q t) ==> (!s. x64_caller_step P s ==> x64_caller_step Q s)`,
  REPEAT GEN_TAC THEN DISCH_THEN (fun hpq ->
    X_GEN_TAC `s:x64_state` THEN
    REWRITE_TAC[x64_caller_step; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    DISCH_THEN (DISJ_CASES_THEN2
      (fun h -> DISJ1_TAC THEN
                ACCEPT_TAC (MP (SPEC `s:x64_state` (MP (SPECL [`P:x64_state->bool`; `Q:x64_state->bool`] X64_CLOSE_STEP_MONO) hpq)) h))
      (fun h -> DISJ2_TAC THEN CONJ_TAC THENL
                 [ACCEPT_TAC (CONJUNCT1 h);
                  MP_TAC (CONJUNCT2 h) THEN
                  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `pr:x64_extra#num` SUBST1_TAC)
                    (ISPEC `x64_decode_compare (x64_current_bytes (x64_dmem (x64_machine s)) (x64_pc s) 15)`
                      X64_OPTION_CASES) THENL
                   [REWRITE_TAC[];
                    SUBGOAL_THEN `?op width. pr = (op:x64_extra, width:num)`
                      (X_CHOOSE_THEN `op:x64_extra` (X_CHOOSE_THEN `width:num` SUBST1_TAC)) THENL
                     [EXISTS_TAC `FST (pr:x64_extra#num)` THEN EXISTS_TAC `SND (pr:x64_extra#num)` THEN REWRITE_TAC[];
                      REWRITE_TAC[] THEN DISCH_TAC THEN
                      MATCH_MP_TAC X64_RUN_EXTRA_MONO THEN EXISTS_TAC `P:x64_state->bool` THEN
                      CONJ_TAC THENL [ACCEPT_TAC hpq; FIRST_ASSUM ACCEPT_TAC]]]]))));;

let X64_CALLER_STEP_LIFT_CLOSE = prove
 (`!P s. x64_close_step P s ==> x64_caller_step P s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x64_caller_step] THEN DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_CALLER_STEP_LIFT_OUTPUT = prove
 (`!P s. x64_output_step P s ==> x64_caller_step P s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC X64_CALLER_STEP_LIFT_CLOSE THEN
  MATCH_MP_TAC X64_CLOSE_STEP_LIFT_OUTPUT THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_CALLER_TERMINATES_LIFT_CLOSE = prove
 (`!P s. x64_terminates x64_close_step P s ==> x64_terminates x64_caller_step P s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_terminates] THEN DISCH_THEN (fun hterm ->
    X_GEN_TAC `R:x64_state->bool` THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    MATCH_MP_TAC (SPEC `R:x64_state->bool` hterm) THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `u:x64_state` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC X64_CALLER_STEP_LIFT_CLOSE THEN FIRST_ASSUM ACCEPT_TAC]));;

let X64_CALLER_TERMINATES_LIFT_LOOP = prove
 (`!P s. x64_terminates x64_loop_step P s ==> x64_terminates x64_caller_step P s`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC X64_CALLER_TERMINATES_LIFT_CLOSE THEN
  MATCH_MP_TAC X64_CLOSE_TERMINATES_LIFT_MAP THEN
  MATCH_MP_TAC X64_MAP_TERMINATES_LIFT_ARGV THEN
  MATCH_MP_TAC X64_ARGV_TERMINATES_LIFT_TEST THEN
  MATCH_MP_TAC X64_TEST_TERMINATES_LIFT_LOOP THEN
  FIRST_ASSUM ACCEPT_TAC);;

let X64_CALLER_TERMINATES_LIFT_OUTPUT = prove
 (`!P s. x64_terminates x64_output_step P s ==> x64_terminates x64_caller_step P s`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC X64_CALLER_TERMINATES_LIFT_LOOP THEN
  MATCH_MP_TAC X64_LOOP_TERMINATES_LIFT_PLT THEN
  MATCH_MP_TAC X64_PLT_TERMINATES_LIFT_OUTPUT THEN
  FIRST_ASSUM ACCEPT_TAC);;

let X64_TERMINATES_IDEM = prove
 (`!step Q s.
     x64_terminates step (x64_terminates step Q) s ==>
     x64_terminates step Q s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC X64_TERMINATES_BIND THEN
  EXISTS_TAC `x64_terminates (step:(x64_state->bool)->x64_state->bool) Q` THEN
  ASM_REWRITE_TAC[]);;

let X64_REGS_CALL_STATE = prove
 (`!d next r. x64_regs (x64_call_state d next) r = if r = RSP then x64_call_sp d else x64_regs d r`,
  REWRITE_TAC[x64_call_state; x64_set_mem; x64_set_reg; x64_regs; put_reg]);;

(* Signed 32-bit `JL` mode predicate: `sign32 (lo32 (U64 mode)) < 2` *)
let x64_sequential_mode = new_definition
 `x64_sequential_mode (mode:word64) <=>
    let lo = x64_lo32 (U64 mode) in
    lo < 2 \/ 2147483648 <= lo`;;

let X64_SIGNED_CMP_TWO = prove
 (`!x. x < 4294967296 ==>
       (x64_test_cond CL (x64_cmp_flags32 x 2) <=> x < 2 \/ 2147483648 <= x)`,
  X_GEN_TAC `x:num` THEN DISCH_TAC THEN
  REWRITE_TAC[x64_test_cond; x64_cmp_flags32; x64_flags32; fl_sf; fl_ofl;
              x64_lo32; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  SUBGOAL_THEN `x MOD 4294967296 = x` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `2 MOD 4294967296 = 2` SUBST1_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `4294967296 - 2 = 4294967294` SUBST1_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `2147483648 <= 2 <=> F` SUBST1_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `((x + 4294967294) MOD 4294967296) MOD 4294967296 = (x + 4294967294) MOD 4294967296`
    SUBST1_TAC THENL
   [REWRITE_TAC[MOD_MOD_REFL]; ALL_TAC] THEN
  DISJ_CASES_TAC (SPECL [`x:num`; `2147483648`] LTE_CASES) THENL
   [(* Case 1: x < 2147483648 *)
    SUBGOAL_THEN `~(2147483648 <= x)` (fun h -> REWRITE_TAC[h]) THENL
     [REWRITE_TAC[NOT_LE] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISJ_CASES_TAC (SPECL [`x:num`; `2`] LTE_CASES) THENL
     [(* Case 1a: x < 2 *)
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(x + 4294967294) MOD 4294967296 = x + 4294967294` SUBST1_TAC THENL
       [MATCH_MP_TAC MOD_LT THEN
        SUBGOAL_THEN `4294967296 = 2 + 4294967294` SUBST1_TAC THENL
         [CONV_TAC NUM_REDUCE_CONV; ASM_REWRITE_TAC[LT_ADD_RCANCEL]];
        MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `4294967294` THEN CONJ_TAC THENL
         [CONV_TAC NUM_REDUCE_CONV; REWRITE_TAC[LE_ADDR]]];
      (* Case 1b: 2 <= x /\ x < 2147483648 *)
      SUBGOAL_THEN `~(x < 2)` (fun h -> REWRITE_TAC[h]) THENL
       [REWRITE_TAC[NOT_LT] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MP_TAC (REWRITE_RULE[LE_EXISTS] (ASSUME `2 <= x`)) THEN
      DISCH_THEN (X_CHOOSE_THEN `k:num` ASSUME_TAC) THEN
      SUBGOAL_THEN `x + 4294967294 = k + 4294967296` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[GSYM ADD_ASSOC] THEN
        GEN_REWRITE_TAC LAND_CONV [ADD_SYM] THEN
        REWRITE_TAC[GSYM ADD_ASSOC] THEN AP_TERM_TAC THEN
        GEN_REWRITE_TAC LAND_CONV [ADD_SYM] THEN CONV_TAC NUM_REDUCE_CONV;
        ALL_TAC] THEN
      SUBGOAL_THEN `(k + 4294967296) MOD 4294967296 = k` SUBST1_TAC THENL
       [ONCE_REWRITE_TAC[GSYM MOD_ADD_MOD] THEN REWRITE_TAC[MOD_REFL; ADD_CLAUSES; MOD_MOD_REFL] THEN
        MATCH_MP_TAC MOD_LT THEN MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `2147483648` THEN CONJ_TAC THENL
         [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `x:num` THEN
          ASM_REWRITE_TAC[LE_ADDR];
          CONV_TAC NUM_REDUCE_CONV];
        REWRITE_TAC[NOT_LE] THEN MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `x:num` THEN
        ASM_REWRITE_TAC[LE_ADDR]]];
    (* Case 2: 2147483648 <= x *)
    ASM_REWRITE_TAC[] THEN
    DISJ_CASES_TAC (SPEC `2147483648 <= (x + 4294967294) MOD 4294967296` EXCLUDED_MIDDLE) THEN
    ASM_REWRITE_TAC[]]);;

let X64_SIGNED_MODE = prove
 (`!mode.
     x64_test_cond CL (x64_cmp_flags32 (x64_lo32 (U64 mode)) (x64_lo32 2)) <=>
     x64_sequential_mode mode`,
  GEN_TAC THEN
  SUBGOAL_THEN `x64_lo32 2 = 2` SUBST1_TAC THENL
   [REWRITE_TAC[x64_lo32] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[x64_sequential_mode; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  MATCH_MP_TAC X64_SIGNED_CMP_TWO THEN
  REWRITE_TAC[x64_lo32; MOD_LT_EQ] THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Part 2: Read-Only PT_LOAD Constant Embedding & Disjoint Stack Locals      *)
(* ------------------------------------------------------------------------- *)
let x64_saved_word = new_definition
 `x64_saved_word (v:word64) : byte8 list =
    MAP (\j. x64_byte_at j (U64 v)) [0; 1; 2; 3; 4; 5; 6; 7]`;;

let X64_LEN_SAVED_WORD = prove
 (`!v. LENGTH (x64_saved_word v) = 8`,
  GEN_TAC THEN REWRITE_TAC[x64_saved_word; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;

let X64_LOAD_SAVED_WORD = prove
 (`!m a v. x64_bytes_at m a (x64_saved_word v) ==> x64_load 8 m a = SOME (U64 v)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `U64 v = U64 v MOD bytes_modulus 8` SUBST1_TAC THENL
   [REWRITE_TAC[BYTES_MODULUS_8] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC MOD_LT THEN REWRITE_TAC[U64_LT];
    ALL_TAC] THEN
  MATCH_MP_TAC X64_LOAD_CELLS THEN
  MP_TAC (REWRITE_RULE[X64_BYTES_AT_INDEX; X64_LEN_SAVED_WORD]
    (ASSUME `x64_bytes_at m a (x64_saved_word v)`)) THEN
  DISCH_THEN (fun h ->
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC (SPEC `j:num` h) THEN ASM_REWRITE_TAC[x64_saved_word; MAP] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    let case_lt n =
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [num_CONV (mk_small_numeral n)] THEN
      REWRITE_TAC[LT] THEN DISCH_THEN (DISJ_CASES_THEN2
        (fun heq -> SUBST1_TAC heq THEN CONV_TAC (ONCE_DEPTH_CONV el_num_conv_rs) THEN REFL_TAC)
        MP_TAC) in
    MP_TAC (ASSUME `j < 8`) THEN
    case_lt 8 THEN case_lt 7 THEN case_lt 6 THEN case_lt 5 THEN
    case_lt 4 THEN case_lt 3 THEN case_lt 2 THEN
    REWRITE_TAC[ONE; LT] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC (ONCE_DEPTH_CONV el_num_conv_rs) THEN REFL_TAC));;

(* General read-only PT_LOAD slice preservation under pinned 35-slot relocations *)
let X64_ELF_EMBEDDED_RO_SLICE = prove
 (`!f pos xs bias value old.
     elf_file_at f pos xs /\
     pos + LENGTH xs <= 1493968 /\
     2642696 + bias < WORD64_MOD ==>
     x64_bytes_at (elf_install_image f bias elf_checker_relocations value old)
       (W64 (pos + bias)) xs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[elf_file_at; GSYM X64_ELF_BYTES_AT_EQ; elf_bytes_at] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `i < LENGTH (xs:byte8 list)` ASSUME_TAC THENL
   [MATCH_MP_TAC ELF_NTH_LT THEN EXISTS_TAC `x:byte8` THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `pos + i < 1493968` ASSUME_TAC THENL
   [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `pos + LENGTH (xs:byte8 list)` THEN
    ASM_REWRITE_TAC[LT_ADD_LCANCEL];
    ALL_TAC] THEN
  SUBGOAL_THEN `bias + (pos + i) < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `2642696 + bias` THEN
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC RAND_CONV [ADD_SYM] THEN
    REWRITE_TAC[LT_ADD_LCANCEL] THEN
    MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `1493968` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[elf_install_image; X64_W64_OFFSET_W64; U64_W64] THEN
  SUBGOAL_THEN `((pos + bias) + i) = bias + (pos + i)` SUBST1_TAC THENL
   [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w)); ALL_TAC] THEN
  SUBGOAL_THEN `(bias + (pos + i)) MOD WORD64_MOD = bias + (pos + i)` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(bias + (pos + i) < bias)` (fun h -> REWRITE_TAC[h]) THENL
   [REWRITE_TAC[NOT_LT; LE_ADD]; ALL_TAC] THEN
  CONV_TAC (LAND_CONV let_CONV) THEN
  REWRITE_TAC[ADD_SUB2] THEN
  SUBGOAL_THEN
    `elf_relocate elf_checker_relocations value (pos + i)
       (elf_map_byte elf_checker_loads f (pos + i) (old (W64 (bias + (pos + i))))) =
     elf_map_byte elf_checker_loads f (pos + i) (old (W64 (bias + (pos + i))))`
    SUBST1_TAC THENL
   [MATCH_MP_TAC ELF_RELOCATE_OUTSIDE THEN X_GEN_TAC `slot:num` THEN DISCH_TAC THEN
    DISJ1_TAC THEN MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2633170` THEN CONJ_TAC THENL
     [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `1493968` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      ACCEPT_TAC (CONJUNCT1 (MATCH_MP ELF_CHECKER_RELOCATIONS
        (ASSUME `MEM slot elf_checker_relocations`)))];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ELF_READ_ONLY_MAPPING] THEN
  FIRST_ASSUM (fun h -> MATCH_MP_TAC h THEN FIRST_ASSUM ACCEPT_TAC));;

let X64_ELF_EMBEDDED_RO_WORD = prove
 (`!f pos v bias value old.
     elf_file_at f pos (x64_saved_word v) /\
     pos + 8 <= 1493968 /\
     2642696 + bias < WORD64_MOD ==>
     x64_load 8 (elf_install_image f bias elf_checker_relocations value old)
       (W64 (pos + bias)) = SOME (U64 v)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC X64_LOAD_SAVED_WORD THEN
  MATCH_MP_TAC X64_ELF_EMBEDDED_RO_SLICE THEN
  ASM_REWRITE_TAC[X64_LEN_SAVED_WORD]);;

let X64_APART_LOCALS = prove
 (`!x y. x + 8 < WORD64_MOD /\ y + 8 < WORD64_MOD /\ (x + 8 <= y \/ y + 8 <= x) ==>
         x64_disjoint_words (W64 x) (W64 y)`,
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  REWRITE_TAC[x64_disjoint_words; X64_W64_OFFSET_W64] THEN
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  DISCH_THEN (fun heq ->
    MP_TAC (AP_TERM `U64` heq) THEN REWRITE_TAC[U64_W64] THEN
    SUBGOAL_THEN `x + i < WORD64_MOD` ASSUME_TAC THENL
     [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `x + 8` THEN ASM_REWRITE_TAC[LT_ADD_LCANCEL]; ALL_TAC] THEN
    SUBGOAL_THEN `y + j < WORD64_MOD` ASSUME_TAC THENL
     [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `y + 8` THEN ASM_REWRITE_TAC[LT_ADD_LCANCEL]; ALL_TAC] THEN
    ASM_SIMP_TAC[MOD_LT] THEN DISCH_TAC THEN
    DISJ_CASES_TAC (ASSUME `x + 8 <= y \/ y + 8 <= x`) THENL
     [SUBGOAL_THEN `x + i < y + j` MP_TAC THENL
       [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `x + 8` THEN CONJ_TAC THENL
         [ASM_REWRITE_TAC[LT_ADD_LCANCEL];
          MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `y:num` THEN ASM_REWRITE_TAC[LE_ADD]];
        ASM_REWRITE_TAC[LT_REFL]];
      SUBGOAL_THEN `y + j < x + i` MP_TAC THENL
       [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `y + 8` THEN CONJ_TAC THENL
         [ASM_REWRITE_TAC[LT_ADD_LCANCEL];
          MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `x:num` THEN ASM_REWRITE_TAC[LE_ADD]];
        ASM_REWRITE_TAC[LT_REFL]]]));;

(* ------------------------------------------------------------------------- *)
(* Part 3: `X64MainRegionSetup.v` & `X64MainRegionCall.v`                    *)
(* ------------------------------------------------------------------------- *)
let x64_region_size = new_definition `x64_region_size : num = 6253472382992`;;

let x64_lea_size     = new_definition `x64_lea_size     : byte8 list = MAP B8 [72; 141; 5; 110; 235; 255; 255]`;;
let x64_get_size     = new_definition `x64_get_size     : byte8 list = MAP B8 [72; 139; 48]`;;
let x64_no_hint      = new_definition `x64_no_hint      : byte8 list = MAP B8 [49; 255]`;;
let x64_spill_size   = new_definition `x64_spill_size   : byte8 list = MAP B8 [72; 137; 116; 36; 8]`;;
let x64_read_write   = new_definition `x64_read_write   : byte8 list = MAP B8 [186; 3; 0; 0; 0]`;;
let x64_anon_private = new_definition `x64_anon_private : byte8 list = MAP B8 [185; 34; 64; 0; 0]`;;
let x64_no_file      = new_definition `x64_no_file      : byte8 list = MAP B8 [65; 184; 255; 255; 255; 255]`;;
let x64_zero_offset  = new_definition `x64_zero_offset  : byte8 list = MAP B8 [69; 49; 201]`;;
let x64_region_disp  = new_definition `x64_region_disp  : byte8 list = MAP B8 [14; 80; 17; 0]`;;
let x64_region_call_code = new_definition `x64_region_call_code : byte8 list = CONS (B8 232) x64_region_disp`;;

let x64_setup_text = new_definition
 `x64_setup_text : byte8 list =
    APPEND x64_lea_size (APPEND x64_get_size (APPEND x64_no_hint (APPEND x64_spill_size
      (APPEND x64_read_write (APPEND x64_anon_private (APPEND x64_no_file
        (APPEND x64_zero_offset x64_region_call_code)))))))`;;

let x64_setup_at = new_definition
 `x64_setup_at (m:word64->byte8 option) (bias:num) <=>
    x64_bytes_at m (W64 (1498697 + bias)) x64_setup_text`;;

let x64_setup_file = new_definition
 `x64_setup_file (f:elf_file) <=>
    elf_file_at f 1494601 x64_setup_text /\
    elf_file_at f 1493438 (x64_saved_word (W64 x64_region_size))`;;

let X64_LEN_SETUP_TEXT = prove
 (`LENGTH x64_setup_text = 41`,
  REWRITE_TAC[x64_setup_text; x64_lea_size; x64_get_size; x64_no_hint; x64_spill_size;
              x64_read_write; x64_anon_private; x64_no_file; x64_zero_offset;
              x64_region_call_code; x64_region_disp; LENGTH_APPEND; LENGTH_MAP; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X64_ELF_EMBEDDED_SETUP_FILE = prove
 (`!f bias value old.
     x64_setup_file f /\ 2642696 + bias < WORD64_MOD ==>
     x64_setup_at (elf_install_image f bias elf_checker_relocations value old) bias /\
     x64_load 8 (elf_install_image f bias elf_checker_relocations value old) (W64 (1493438 + bias)) =
       SOME (U64 (W64 x64_region_size))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_setup_file; x64_setup_at] THEN STRIP_TAC THEN CONJ_TAC THENL
   [SUBGOAL_THEN `W64 (1498697 + bias) = W64 ((1494601 + 4096) + bias)` SUBST1_TAC THENL
     [AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
      MATCH_MP_TAC X64_ELF_EMBEDDED_EXEC_SLICE THEN
      ASM_REWRITE_TAC[X64_LEN_SETUP_TEXT] THEN CONV_TAC NUM_REDUCE_CONV];
    MATCH_MP_TAC X64_ELF_EMBEDDED_RO_WORD THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV]);;

let X64_SETUP_SLICES = prove
 (`!m bias.
     x64_setup_at m bias ==>
     x64_bytes_at m (W64 (1498697 + bias)) x64_lea_size /\
     x64_bytes_at m (W64 (1498704 + bias)) x64_get_size /\
     x64_bytes_at m (W64 (1498707 + bias)) x64_no_hint /\
     x64_bytes_at m (W64 (1498709 + bias)) x64_spill_size /\
     x64_bytes_at m (W64 (1498714 + bias)) x64_read_write /\
     x64_bytes_at m (W64 (1498719 + bias)) x64_anon_private /\
     x64_bytes_at m (W64 (1498724 + bias)) x64_no_file /\
     x64_bytes_at m (W64 (1498730 + bias)) x64_zero_offset /\
     x64_bytes_at m (W64 (1498733 + bias)) x64_region_call_code`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_setup_at; x64_setup_text; X64_BYTES_AT_APPEND; X64_W64_SITE_OFFSET] THEN
  REWRITE_TAC[x64_lea_size; x64_get_size; x64_no_hint; x64_spill_size;
              x64_read_write; x64_anon_private; x64_no_file; x64_zero_offset;
              x64_region_call_code; x64_region_disp; LENGTH_MAP; LENGTH] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  DISCH_THEN (fun h -> ACCEPT_TAC h));;

(* Decode lemmas for all 9 instructions in `x64_setup_text` *)
let X64_DECODE_NUM_LEA_SIZE_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_lea_size tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_lea_size] THEN tail_decode_eval_rs);;

let X64_DECODE_EXTRA_LEA_SIZE = prove
 (`!tail. x64_decode_extra (APPEND x64_lea_size tail) =
          SOME (XLeaRip RAX (W64 (WORD64_MOD - 5266)), 7)`,
  GEN_TAC THEN REWRITE_TAC[x64_lea_size; WORD64_MOD] THEN extra_eval_rs);;

let X64_DECODE_GET_SIZE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_get_size tail) =
            SOME (XMov64 (XReg RSI) (XRM (XMem (MK_addr RAX NONE (W64 0)))), 3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_get_size] THEN tail_decode_eval_rs);;

let X64_DECODE_NUM_NO_HINT_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_no_hint tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_no_hint] THEN tail_decode_eval_rs);;

let X64_DECODE_EXTRA_NO_HINT = prove
 (`!tail. x64_decode_extra (APPEND x64_no_hint tail) = SOME (XZero32 RDI, 2)`,
  GEN_TAC THEN REWRITE_TAC[x64_no_hint] THEN extra_eval_rs);;

let X64_DECODE_SPILL_SIZE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_spill_size tail) =
            SOME (XMov64 (XMem (MK_addr RSP NONE (W64 8))) (XRM (XReg RSI)), 5)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_spill_size] THEN tail_decode_eval_rs);;

let X64_DECODE_NUM_READ_WRITE_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_read_write tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_read_write] THEN tail_decode_eval_rs);;

let X64_DECODE_EXTRA_READ_WRITE = prove
 (`!tail. x64_decode_extra (APPEND x64_read_write tail) = SOME (XImm32 RDX 3, 5)`,
  GEN_TAC THEN REWRITE_TAC[x64_read_write] THEN extra_eval_rs);;

let X64_DECODE_NUM_ANON_PRIVATE_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_anon_private tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_anon_private] THEN tail_decode_eval_rs);;

let X64_DECODE_EXTRA_ANON_PRIVATE = prove
 (`!tail. x64_decode_extra (APPEND x64_anon_private tail) = SOME (XImm32 RCX 16418, 5)`,
  GEN_TAC THEN REWRITE_TAC[x64_anon_private] THEN extra_eval_rs);;

let X64_CLOSE_FRESH_NO_FILE = prove
 (`!p tail. x64_close_fresh p (APPEND x64_no_file tail)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_close_fresh; x64_map_fresh; x64_no_file] THEN
  REPEAT CONJ_TAC THENL
   [tail_decode_eval_rs;
    extra_eval_rs;
    REWRITE_TAC[x64_decode_dec64; MAP; APPEND] THEN step_eval_rs [];
    REWRITE_TAC[x64_decode_test32; MAP; APPEND] THEN step_eval_rs [];
    REWRITE_TAC[x64_decode_dec32; MAP; APPEND] THEN step_eval_rs [];
    REWRITE_TAC[x64_decode_scalar; MAP; APPEND] THEN step_eval_rs []]);;

let X64_DECODE_CLOSE_NO_FILE = prove
 (`!tail. x64_decode_close (APPEND x64_no_file tail) = SOME (XUpperImm R8 4294967295, 6)`,
  GEN_TAC THEN REWRITE_TAC[x64_decode_close; x64_no_file; MAP; APPEND] THEN
  step_eval_rs [] THEN step_eval_rs [x64_reg_of] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv_rs) THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rs) THEN
  step_eval_rs []);;

let X64_MAP_FRESH_ZERO_OFFSET = prove
 (`!p tail. x64_map_fresh p (APPEND x64_zero_offset tail)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_map_fresh; x64_zero_offset] THEN
  REPEAT CONJ_TAC THENL
   [tail_decode_eval_rs;
    extra_eval_rs;
    REWRITE_TAC[x64_decode_dec64; MAP; APPEND] THEN step_eval_rs [];
    REWRITE_TAC[x64_decode_test32; MAP; APPEND] THEN step_eval_rs [];
    REWRITE_TAC[x64_decode_dec32; MAP; APPEND] THEN step_eval_rs []]);;

let X64_DECODE_SCALAR_ZERO_OFFSET = prove
 (`!tail. x64_decode_scalar (APPEND x64_zero_offset tail) = SOME (XScalarExtra (XZero32 R9), 3)`,
  GEN_TAC THEN REWRITE_TAC[x64_zero_offset] THEN scalar_decode_tac);;

let X64_REGION_CALL_TARGET = prove
 (`!p tail.
     x64_numeric_target p (APPEND x64_region_call_code tail) =
     w64_add (w64_offset p 5) (W64 1134606)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_numeric_target; x64_region_call_code; x64_region_disp; MAP; APPEND] THEN
  step_eval_rs [x64_displacement_target; x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rs) THEN
  step_eval_rs []);;

let X64_DECODE_REGION_CALL = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_region_call_code tail) = SOME (XCall [], 5)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_numeric_decode; x64_region_call_code; x64_region_disp; MAP; APPEND] THEN
  step_eval_rs [x64_decode_at; x64_relative; x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rs) THEN
  step_eval_rs [] THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 232) (CONS (B8 14) (CONS (B8 80) (CONS (B8 17) (CONS (B8 0) tail))))) =
     w64_add (w64_offset p 5) (W64 1134606)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_region_call_code; x64_region_disp; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_REGION_CALL_TARGET));
    REWRITE_TAC[]]);;

(* Region setup/request states & postcondition *)
let x64_region_first_args = new_definition
 `x64_region_first_args (bias:num) (d:x64_data) (af:bool) : x64_data =
    x64_narrow_result (x64_set_reg (x64_set_reg d RAX (W64 (1493438 + bias))) RSI (W64 x64_region_size))
      RDI 0 af`;;

let x64_region_size_word = new_definition
 `x64_region_size_word (d:x64_data) : word64 = w64_offset (x64_regs d RSP) 8`;;

let x64_region_staged = new_definition
 `x64_region_staged (bias:num) (d:x64_data) (af:bool) : x64_data =
    x64_set_mem (x64_region_first_args bias d af)
      (x64_store 8 (x64_dmem d) (x64_region_size_word d) (U64 (W64 x64_region_size)))`;;

let x64_region_args = new_definition
 `x64_region_args (d:x64_data) (af:bool) : x64_data =
    let a = x64_set_reg d RDX (W64 3) in
    let k = x64_set_reg a RCX (W64 16418) in
    x64_narrow_result (x64_set_reg k R8 (W64 4294967295)) R9 0 af`;;

let x64_region_call_state = new_definition
 `x64_region_call_state (bias:num) (d:x64_data) (af:bool) : x64_data =
    x64_call_state (x64_region_args d af) (W64 (1498738 + bias))`;;

let x64_region_request = new_definition
 `x64_region_request (bias:num) (sp:num) (jobs:word64) (size:word64) (ptr:word64) (out:x64_data) <=>
    x64_regs out RDI = W64 0 /\
    x64_regs out RSI = W64 x64_region_size /\
    x64_regs out RDX = W64 3 /\
    x64_regs out RCX = W64 16418 /\
    x64_regs out R8 = W64 4294967295 /\
    x64_regs out R9 = W64 0 /\
    x64_regs out R14 = size /\
    x64_regs out R15 = ptr /\
    x64_regs out RSP = W64 sp /\
    x64_load 8 (x64_dmem out) (x64_regs out RSP) = SOME (U64 (W64 (1498738 + bias))) /\
    x64_load 8 (x64_dmem out) (W64 (sp + 16)) = SOME (U64 (W64 x64_region_size)) /\
    x64_load 8 (x64_dmem out) (W64 (sp + 40)) = SOME (U64 jobs)`;;

let x64_region_stores = new_definition
 `x64_region_stores (bias:num) (sp:num) (m:word64->byte8 option) : word64->byte8 option =
    x64_store 8 (x64_store 8 m (W64 (sp + 16)) (U64 (W64 x64_region_size)))
      (W64 sp) (U64 (W64 (1498738 + bias)))`;;

(* 4-step concrete setup: `1498697 + bias` -> `1498714 + bias` *)
let X64_MAIN_REGION_SETUP_RUN = prove
 (`!bias d Q.
     x64_setup_at (x64_dmem d) bias /\
     x64_load 8 (x64_dmem d) (W64 (1493438 + bias)) = SOME (U64 (W64 x64_region_size)) /\
     (?x. x64_load 8 (x64_dmem d) (x64_region_size_word d) = SOME x) /\
     (!af. Q (MK_x64_state (x64_region_staged bias d af) (W64 (1498714 + bias)))) ==>
     x64_terminates x64_close_step Q (MK_x64_state d (W64 (1498697 + bias)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `old:num` ASSUME_TAC) ASSUME_TAC))) THEN
  MP_TAC (MATCH_MP X64_SETUP_SLICES (ASSUME `x64_setup_at (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* Step 1: lea rax, [rip - 5266] *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_CLOSE_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_CLOSE_STEP_LIFT_OUTPUT THEN
  SUBGOAL_THEN `?r1. x64_current_bytes (x64_dmem d) (W64 (1498697 + bias)) 15 = APPEND x64_lea_size r1`
    (X_CHOOSE_THEN `r1:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[x64_lea_size; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_LEA_SIZE_NONE; X64_DECODE_EXTRA_LEA_SIZE;
                  x64_run_extra_all; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `w64_add (W64 (1498704 + bias)) (W64 (WORD64_MOD - 5266)) = W64 (1493438 + bias)`
    SUBST1_TAC THENL
   [SUBGOAL_THEN `1498704 = 1493438 + 5266` SUBST1_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV;
      SUBGOAL_THEN `(1493438 + 5266) + bias = (1493438 + bias) + 5266` SUBST1_TAC THENL
       [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
        REWRITE_TAC[W64_ADD_W64; GSYM ADD_ASSOC] THEN
        SUBGOAL_THEN `5266 + (WORD64_MOD - 5266) = WORD64_MOD` SUBST1_TAC THENL
         [REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
          REWRITE_TAC[W64_EQ_IFF; U64_W64; ADD_ASSOC] THEN GEN_REWRITE_TAC LAND_CONV [GSYM MOD_ADD_MOD] THEN REWRITE_TAC[MOD_REFL; ADD_CLAUSES; MOD_MOD_REFL]]]];
    ALL_TAC] THEN
  ABBREV_TAC `d1 = x64_set_reg d RAX (W64 (1493438 + bias))` THEN
  (* Step 2: mov rsi, [rax] *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_CLOSE_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_CLOSE_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r2. x64_current_bytes (x64_dmem d1) (W64 (1498704 + bias)) 15 = APPEND x64_get_size r2`
    (X_CHOOSE_THEN `r2:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "d1" THEN REWRITE_TAC[x64_set_reg; x64_dmem] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_get_size; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_GET_SIZE; x64_interp_all; x64_read_op_all; x64_read_rm_all;
                  x64_read_mem_all; x64_eval_addr; X64_WRITE_REG64; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `x64_dmem d1 = x64_dmem d /\ x64_regs d1 RAX = W64 (1493438 + bias)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
   [EXPAND_TAC "d1" THEN REWRITE_TAC[x64_set_reg; x64_dmem; X64_REGS_SET_REG]; ALL_TAC] THEN
  SUBGOAL_THEN `W64 (U64 (W64 (1493438 + bias)) + U64 (W64 0) + 0) = W64 (1493438 + bias)` SUBST1_TAC THENL
   [REWRITE_TAC[W64_EQ_IFF; U64_W64; MOD_0; ADD_CLAUSES; MOD_MOD_REFL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[W64_U64] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ABBREV_TAC `d2 = x64_set_reg d1 RSI (W64 x64_region_size)` THEN
  (* Step 3: xor edi, edi *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_CLOSE_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_CLOSE_STEP_LIFT_OUTPUT THEN
  SUBGOAL_THEN `?r3. x64_current_bytes (x64_dmem d2) (W64 (1498707 + bias)) 15 = APPEND x64_no_hint r3`
    (X_CHOOSE_THEN `r3:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "d2" THEN EXPAND_TAC "d1" THEN REWRITE_TAC[x64_set_reg; x64_dmem] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_no_hint; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_NO_HINT_NONE; X64_DECODE_EXTRA_NO_HINT;
                  x64_run_extra_all; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  X_GEN_TAC `af:bool` THEN
  (* Step 4: mov [rsp+8], rsi *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_CLOSE_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_CLOSE_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  ABBREV_TAC `d3 = x64_narrow_result d2 RDI 0 af` THEN
  SUBGOAL_THEN `?r4. x64_current_bytes (x64_dmem d3) (W64 (1498709 + bias)) 15 = APPEND x64_spill_size r4`
    (X_CHOOSE_THEN `r4:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "d3" THEN EXPAND_TAC "d2" THEN EXPAND_TAC "d1" THEN
      REWRITE_TAC[x64_narrow_result; x64_set_reg; x64_set_flags; x64_dmem] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_spill_size; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_SPILL_SIZE; x64_interp_all; x64_read_op_all; X64_READ_REG64;
                  x64_write_rm_all; x64_write_mem_all; x64_eval_addr; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `d3 = x64_region_first_args bias d af` ASSUME_TAC THENL
   [EXPAND_TAC "d3" THEN EXPAND_TAC "d2" THEN EXPAND_TAC "d1" THEN
    REWRITE_TAC[x64_region_first_args]; ALL_TAC] THEN
  SUBGOAL_THEN `x64_dmem d3 = x64_dmem d /\ x64_regs d3 RSP = x64_regs d RSP /\ x64_regs d3 RSI = W64 x64_region_size`
    (REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THENL
   [SUBST1_TAC (ASSUME `d3 = x64_region_first_args bias d af`) THEN
    REWRITE_TAC[x64_region_first_args; x64_narrow_result; x64_set_reg; x64_set_flags;
                x64_dmem; x64_regs; put_reg; distinctness "reg16"];
    ALL_TAC] THEN
  SUBGOAL_THEN `W64 (U64 (x64_regs d RSP) + U64 (W64 8) + 0) = x64_region_size_word d` SUBST1_TAC THENL
   [REWRITE_TAC[x64_region_size_word; w64_offset; U64_W64; WORD64_MOD; ADD_CLAUSES] THEN
    CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN REFL_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  MATCH_MP_TAC X64_TERMINATES_BASE THEN
  SUBST1_TAC (ASSUME `d3 = x64_region_first_args bias d af`) THEN
  REWRITE_TAC[GSYM x64_region_staged] THEN
  FIRST_ASSUM MATCH_ACCEPT_TAC);;

(* 5-step concrete request: `1498714 + bias` -> `2633344 + bias` (mmap@PLT) *)
let X64_MAIN_REGION_REQUEST_RUN = prove
 (`!bias d Q.
     x64_setup_at (x64_dmem d) bias /\
     (?x. x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME x) /\
     (!af. Q (MK_x64_state (x64_region_call_state bias d af) (W64 (2633344 + bias)))) ==>
     x64_terminates x64_close_step Q (MK_x64_state d (W64 (1498714 + bias)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `old:num` ASSUME_TAC) ASSUME_TAC)) THEN
  MP_TAC (MATCH_MP X64_SETUP_SLICES (ASSUME `x64_setup_at (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* Step 1: mov edx, 3 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_CLOSE_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_CLOSE_STEP_LIFT_OUTPUT THEN
  SUBGOAL_THEN `?r1. x64_current_bytes (x64_dmem d) (W64 (1498714 + bias)) 15 = APPEND x64_read_write r1`
    (X_CHOOSE_THEN `r1:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[x64_read_write; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_READ_WRITE_NONE; X64_DECODE_EXTRA_READ_WRITE;
                  x64_run_extra_all; x64_lo32; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  ABBREV_TAC `a = x64_set_reg d RDX (W64 3)` THEN
  (* Step 2: mov ecx, 16418 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_CLOSE_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_CLOSE_STEP_LIFT_OUTPUT THEN
  SUBGOAL_THEN `?r2. x64_current_bytes (x64_dmem a) (W64 (1498719 + bias)) 15 = APPEND x64_anon_private r2`
    (X_CHOOSE_THEN `r2:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "a" THEN REWRITE_TAC[x64_set_reg; x64_dmem] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_anon_private; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_ANON_PRIVATE_NONE; X64_DECODE_EXTRA_ANON_PRIVATE;
                  x64_run_extra_all; x64_lo32; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  ABBREV_TAC `k = x64_set_reg a RCX (W64 16418)` THEN
  (* Step 3: mov r8d, 4294967295 (close_step XUpperImm) *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_CLOSE_STEP_MONO; ALL_TAC] THEN
  REWRITE_TAC[x64_close_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN DISJ2_TAC THEN
  SUBGOAL_THEN `?r3. x64_current_bytes (x64_dmem k) (W64 (1498724 + bias)) 15 = APPEND x64_no_file r3`
    (X_CHOOSE_THEN `r3:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "k" THEN EXPAND_TAC "a" THEN REWRITE_TAC[x64_set_reg; x64_dmem] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_no_file; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[X64_CLOSE_FRESH_NO_FILE; X64_DECODE_CLOSE_NO_FILE;
                  x64_run_close_all; x64_run_extra_all; x64_lo32; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  ABBREV_TAC `u = x64_set_reg k R8 (W64 4294967295)` THEN
  (* Step 4: xor r9d, r9d (map_step XScalarExtra (XZero32 R9)) *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_CLOSE_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_CLOSE_STEP_LIFT_MAP THEN
  REWRITE_TAC[x64_map_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN DISJ2_TAC THEN
  SUBGOAL_THEN `?r4. x64_current_bytes (x64_dmem u) (W64 (1498730 + bias)) 15 = APPEND x64_zero_offset r4`
    (X_CHOOSE_THEN `r4:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "u" THEN EXPAND_TAC "k" THEN EXPAND_TAC "a" THEN
      REWRITE_TAC[x64_set_reg; x64_dmem] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_zero_offset; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[X64_MAP_FRESH_ZERO_OFFSET; X64_DECODE_SCALAR_ZERO_OFFSET;
                  x64_run_scalar_all; x64_run_extra_all; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  X_GEN_TAC `af:bool` THEN
  (* Step 5: call mmap@PLT (+1134606) *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_CLOSE_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_CLOSE_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  ABBREV_TAC `v = x64_narrow_result u R9 0 af` THEN
  SUBGOAL_THEN `v = x64_region_args d af` ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN EXPAND_TAC "u" THEN EXPAND_TAC "k" THEN EXPAND_TAC "a" THEN
    REWRITE_TAC[x64_region_args; LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN REFL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `?r5. x64_current_bytes (x64_dmem v) (W64 (1498733 + bias)) 15 = APPEND x64_region_call_code r5`
    (X_CHOOSE_THEN `r5:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [SUBST1_TAC (ASSUME `v = x64_region_args d af`) THEN
      REWRITE_TAC[x64_region_args; x64_narrow_result; LET_DEF; LET_END_DEF] THEN
      CONV_TAC (REDEPTH_CONV BETA_CONV) THEN REWRITE_TAC[x64_set_reg; x64_set_flags; x64_dmem] THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_region_call_code; x64_region_disp; MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_REGION_CALL; X64_REGION_CALL_TARGET; x64_interp_all;
                  X64_W64_SITE_OFFSET; W64_ADD_W64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[x64_write_mem_all; X64_DMEM_SET_REG; GSYM x64_call_sp] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  SUBGOAL_THEN `x64_dmem (x64_region_args d af) = x64_dmem d /\ x64_call_sp (x64_region_args d af) = x64_call_sp d`
    (CONJUNCTS_THEN ASSUME_TAC) THENL
   [REWRITE_TAC[x64_region_args; x64_narrow_result; x64_call_sp; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[x64_set_reg; x64_set_flags; x64_dmem; x64_regs; put_reg; distinctness "reg16"];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(1498738 + bias) + 1134606 = 2633344 + bias` SUBST1_TAC THENL
   [SUBGOAL_THEN `(1498738 + bias) + 1134606 = (1498738 + 1134606) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  MATCH_MP_TAC X64_TERMINATES_BASE THEN
  SUBGOAL_THEN
    `x64_set_mem (x64_set_reg (x64_region_args d af) RSP (x64_call_sp d))
       (x64_store 8 (x64_dmem d) (x64_call_sp d) (U64 (W64 (1498738 + bias)))) =
     x64_region_call_state bias d af` SUBST1_TAC THENL
   [REWRITE_TAC[x64_region_call_state; x64_call_state] THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM MATCH_ACCEPT_TAC]);;

(* Combined 9-step concrete region mmap call (`X64MainRegionCall.send`) *)
let X64_MAIN_REGION_SEND = prove
 (`!bias sp jobs size ptr d.
     2642696 + bias <= sp /\
     sp + 48 < WORD64_MOD /\
     x64_setup_at (x64_dmem d) bias /\
     x64_load 8 (x64_dmem d) (W64 (1493438 + bias)) = SOME (U64 (W64 x64_region_size)) /\
     x64_input_ready sp jobs size ptr d /\
     (?x. x64_load 8 (x64_dmem d) (W64 (sp + 16)) = SOME x) ==>
     x64_terminates x64_close_step
       (\u. x64_pc u = W64 (2633344 + bias) /\
            x64_region_request bias sp jobs size ptr (x64_machine u) /\
            x64_dmem (x64_machine u) = x64_region_stores bias sp (x64_dmem d))
       (MK_x64_state d (W64 (1498697 + bias)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_input_ready] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) ASSUME_TAC))))) THEN
  SUBGOAL_THEN `x64_call_sp d = W64 sp` ASSUME_TAC THENL
   [REWRITE_TAC[x64_call_sp] THEN ASM_REWRITE_TAC[X64_W64_SUB_8]; ALL_TAC] THEN
  SUBGOAL_THEN `x64_region_size_word d = W64 (sp + 16)` ASSUME_TAC THENL
   [REWRITE_TAC[x64_region_size_word] THEN ASM_REWRITE_TAC[X64_W64_OFFSET_W64; GSYM ADD_ASSOC] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  MATCH_MP_TAC X64_TERMINATES_IDEM THEN
  MATCH_MP_TAC X64_MAIN_REGION_SETUP_RUN THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[];
    X_GEN_TAC `af1:bool` THEN
    ABBREV_TAC `st = x64_region_staged bias d af1` THEN
    SUBGOAL_THEN `x64_dmem st = x64_store 8 (x64_dmem d) (W64 (sp + 16)) (U64 (W64 x64_region_size))`
      ASSUME_TAC THENL
     [EXPAND_TAC "st" THEN REWRITE_TAC[x64_region_staged; x64_set_mem; x64_dmem] THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `x64_call_sp st = W64 sp` ASSUME_TAC THENL
     [EXPAND_TAC "st" THEN REWRITE_TAC[x64_region_staged; x64_region_first_args; x64_narrow_result;
                                       x64_call_sp; x64_set_mem; x64_set_reg; x64_set_flags;
                                       x64_regs; put_reg; distinctness "reg16"] THEN
      ASM_REWRITE_TAC[X64_W64_SUB_8];
      ALL_TAC] THEN
    SUBGOAL_THEN `sp + 8 < WORD64_MOD /\ (sp + 16) + 8 < WORD64_MOD /\ (sp + 40) + 8 < WORD64_MOD`
      (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 48` THEN
      ASM_REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    SUBGOAL_THEN `x64_disjoint_words (W64 sp) (W64 (sp + 16))` ASSUME_TAC THENL
     [MATCH_MP_TAC X64_APART_LOCALS THEN ASM_REWRITE_TAC[] THEN DISJ1_TAC THEN
      REWRITE_TAC[LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    SUBGOAL_THEN `x64_disjoint_words (W64 (sp + 16)) (W64 sp)` ASSUME_TAC THENL
     [MATCH_MP_TAC X64_DISJOINT_WORDS_SYM THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `x64_disjoint_words (W64 sp) (W64 (sp + 40))` ASSUME_TAC THENL
     [MATCH_MP_TAC X64_APART_LOCALS THEN ASM_REWRITE_TAC[] THEN DISJ1_TAC THEN
      REWRITE_TAC[LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    SUBGOAL_THEN `x64_disjoint_words (W64 (sp + 16)) (W64 (sp + 40))` ASSUME_TAC THENL
     [MATCH_MP_TAC X64_APART_LOCALS THEN ASM_REWRITE_TAC[] THEN DISJ1_TAC THEN
      REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    MATCH_MP_TAC X64_MAIN_REGION_REQUEST_RUN THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[x64_setup_at] THEN MATCH_MP_TAC X64_STORE_DISJOINT_BYTES_BELOW THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[GSYM x64_setup_at] THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[X64_LEN_SETUP_TEXT] THEN CONV_TAC NUM_REDUCE_CONV;
        MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `sp:num` THEN ASM_REWRITE_TAC[LE_ADD];
        FIRST_ASSUM ACCEPT_TAC];
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `x64_load 8 (x64_store 8 (x64_dmem d) (W64 (sp + 16)) (U64 (W64 x64_region_size))) (W64 sp) =
                    x64_load 8 (x64_dmem d) (W64 sp)` SUBST1_TAC THENL
       [MATCH_MP_TAC X64_STORE_PRESERVES_DISJOINT_WORD THEN FIRST_ASSUM ACCEPT_TAC;
        X_CHOOSE_THEN `v:num` (fun hv -> EXISTS_TAC `v:num` THEN
          ACCEPT_TAC (REWRITE_RULE[ASSUME `x64_call_sp d = W64 sp`] hv))
          (ASSUME `?v. x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME v`)];
      X_GEN_TAC `af2:bool` THEN BETA_TAC THEN
      REWRITE_TAC[x64_pc; x64_machine; x64_region_request; x64_region_stores] THEN
      SUBGOAL_THEN
        `x64_dmem (x64_region_call_state bias st af2) =
         x64_store 8 (x64_store 8 (x64_dmem d) (W64 (sp + 16)) (U64 (W64 x64_region_size)))
           (W64 sp) (U64 (W64 (1498738 + bias)))` ASSUME_TAC THENL
       [REWRITE_TAC[x64_region_call_state; x64_call_state; x64_region_args; x64_narrow_result;
                    x64_call_sp; x64_set_mem; x64_set_reg; x64_set_flags; x64_dmem; x64_regs;
                    put_reg; distinctness "reg16"; LET_DEF; LET_END_DEF] THEN
        CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
        REWRITE_TAC[x64_set_reg; x64_set_flags; x64_dmem; x64_regs; put_reg; distinctness "reg16"] THEN
        ASM_REWRITE_TAC[X64_W64_SUB_8] THEN ASM_REWRITE_TAC[GSYM x64_call_sp];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [REPEAT CONJ_TAC THENL
         [REWRITE_TAC[x64_region_call_state; X64_REGS_CALL_STATE; distinctness "reg16";
                      x64_region_args; x64_narrow_result; LET_DEF; LET_END_DEF] THEN
          CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
          REWRITE_TAC[x64_set_reg; x64_set_flags; x64_regs; put_reg; distinctness "reg16"] THEN
          EXPAND_TAC "st" THEN REWRITE_TAC[x64_region_staged; x64_region_first_args;
                                           x64_narrow_result; x64_set_mem; x64_set_reg;
                                           x64_set_flags; x64_regs; put_reg; distinctness "reg16"];
          REWRITE_TAC[x64_region_call_state; X64_REGS_CALL_STATE; distinctness "reg16";
                      x64_region_args; x64_narrow_result; LET_DEF; LET_END_DEF] THEN
          CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
          REWRITE_TAC[x64_set_reg; x64_set_flags; x64_regs; put_reg; distinctness "reg16"] THEN
          EXPAND_TAC "st" THEN REWRITE_TAC[x64_region_staged; x64_region_first_args;
                                           x64_narrow_result; x64_set_mem; x64_set_reg;
                                           x64_set_flags; x64_regs; put_reg; distinctness "reg16"];
          REWRITE_TAC[x64_region_call_state; X64_REGS_CALL_STATE; distinctness "reg16";
                      x64_region_args; x64_narrow_result; LET_DEF; LET_END_DEF] THEN
          CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
          REWRITE_TAC[x64_set_reg; x64_set_flags; x64_regs; put_reg; distinctness "reg16"];
          REWRITE_TAC[x64_region_call_state; X64_REGS_CALL_STATE; distinctness "reg16";
                      x64_region_args; x64_narrow_result; LET_DEF; LET_END_DEF] THEN
          CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
          REWRITE_TAC[x64_set_reg; x64_set_flags; x64_regs; put_reg; distinctness "reg16"];
          REWRITE_TAC[x64_region_call_state; X64_REGS_CALL_STATE; distinctness "reg16";
                      x64_region_args; x64_narrow_result; LET_DEF; LET_END_DEF] THEN
          CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
          REWRITE_TAC[x64_set_reg; x64_set_flags; x64_regs; put_reg; distinctness "reg16"];
          REWRITE_TAC[x64_region_call_state; X64_REGS_CALL_STATE; distinctness "reg16";
                      x64_region_args; x64_narrow_result; LET_DEF; LET_END_DEF] THEN
          CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
          REWRITE_TAC[x64_set_reg; x64_set_flags; x64_regs; put_reg; distinctness "reg16"];
          REWRITE_TAC[x64_region_call_state; X64_REGS_CALL_STATE; distinctness "reg16";
                      x64_region_args; x64_narrow_result; LET_DEF; LET_END_DEF] THEN
          CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
          REWRITE_TAC[x64_set_reg; x64_set_flags; x64_regs; put_reg; distinctness "reg16"] THEN
          EXPAND_TAC "st" THEN REWRITE_TAC[x64_region_staged; x64_region_first_args;
                                           x64_narrow_result; x64_set_mem; x64_set_reg;
                                           x64_set_flags; x64_regs; put_reg; distinctness "reg16"] THEN
          FIRST_ASSUM ACCEPT_TAC;
          REWRITE_TAC[x64_region_call_state; X64_REGS_CALL_STATE; distinctness "reg16";
                      x64_region_args; x64_narrow_result; LET_DEF; LET_END_DEF] THEN
          CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
          REWRITE_TAC[x64_set_reg; x64_set_flags; x64_regs; put_reg; distinctness "reg16"] THEN
          EXPAND_TAC "st" THEN REWRITE_TAC[x64_region_staged; x64_region_first_args;
                                           x64_narrow_result; x64_set_mem; x64_set_reg;
                                           x64_set_flags; x64_regs; put_reg; distinctness "reg16"] THEN
          FIRST_ASSUM ACCEPT_TAC;
          REWRITE_TAC[x64_region_call_state; X64_CALL_STACK; x64_call_sp;
                      x64_region_args; x64_narrow_result; LET_DEF; LET_END_DEF] THEN
          CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
          REWRITE_TAC[x64_set_reg; x64_set_flags; x64_regs; put_reg; distinctness "reg16"] THEN
          REWRITE_TAC[GSYM x64_call_sp] THEN
          FIRST_ASSUM ACCEPT_TAC;
          REWRITE_TAC[x64_region_call_state; X64_CALL_RETURN_WORD];
          ASM_REWRITE_TAC[] THEN
          SUBGOAL_THEN
            `x64_load 8 (x64_store 8 (x64_store 8 (x64_dmem d) (W64 (sp + 16)) (U64 (W64 x64_region_size)))
               (W64 sp) (U64 (W64 (1498738 + bias)))) (W64 (sp + 16)) =
             x64_load 8 (x64_store 8 (x64_dmem d) (W64 (sp + 16)) (U64 (W64 x64_region_size))) (W64 (sp + 16))`
            SUBST1_TAC THENL
           [MATCH_MP_TAC X64_STORE_PRESERVES_DISJOINT_WORD THEN FIRST_ASSUM ACCEPT_TAC;
            REWRITE_TAC[X64_LOAD_STORE_WORD]];
          ASM_REWRITE_TAC[] THEN
          SUBGOAL_THEN
            `x64_load 8 (x64_store 8 (x64_store 8 (x64_dmem d) (W64 (sp + 16)) (U64 (W64 x64_region_size)))
               (W64 sp) (U64 (W64 (1498738 + bias)))) (W64 (sp + 40)) =
             x64_load 8 (x64_store 8 (x64_dmem d) (W64 (sp + 16)) (U64 (W64 x64_region_size))) (W64 (sp + 40))`
            SUBST1_TAC THENL
           [MATCH_MP_TAC X64_STORE_PRESERVES_DISJOINT_WORD THEN FIRST_ASSUM ACCEPT_TAC;
            SUBGOAL_THEN
              `x64_load 8 (x64_store 8 (x64_dmem d) (W64 (sp + 16)) (U64 (W64 x64_region_size))) (W64 (sp + 40)) =
               x64_load 8 (x64_dmem d) (W64 (sp + 40))` SUBST1_TAC THENL
             [MATCH_MP_TAC X64_STORE_PRESERVES_DISJOINT_WORD THEN FIRST_ASSUM ACCEPT_TAC;
              FIRST_ASSUM ACCEPT_TAC]]];
        FIRST_ASSUM ACCEPT_TAC]]]);;

(* ------------------------------------------------------------------------- *)
(* Part 4: `X64MainRegionReturn.v` — post-mmap save, compare -1, and branch  *)
(* ------------------------------------------------------------------------- *)
let x64_save_base    = new_definition `x64_save_base    : byte8 list = MAP B8 [72; 137; 4; 36]`;;
let x64_failure_disp = new_definition `x64_failure_disp : byte8 list = MAP B8 [174; 3; 0; 0]`;;
let x64_jump_failure = new_definition `x64_jump_failure : byte8 list = CONS (B8 15) (CONS (B8 132) x64_failure_disp)`;;

let x64_result_text = new_definition
 `x64_result_text : byte8 list =
    APPEND x64_save_base (APPEND x64_cmp_failed x64_jump_failure)`;;

let x64_result_at = new_definition
 `x64_result_at (m:word64->byte8 option) (bias:num) <=>
    x64_bytes_at m (W64 (1498738 + bias)) x64_result_text`;;

let x64_put_base = new_definition
 `x64_put_base (d:x64_data) : x64_data =
    x64_set_mem d (x64_store 8 (x64_dmem d) (x64_regs d RSP) (U64 (x64_regs d RAX)))`;;

let x64_region_next_site = new_definition
 `x64_region_next_site (w:word64) : num =
    if w = W64 (WORD64_MOD - 1) then 1499694 else 1498752`;;

let x64_slot = new_definition
 `x64_slot (d:x64_data) (i:num) (v:word64) <=>
    x64_load 8 (x64_dmem d) (w64_offset (x64_regs d RSP) i) = SOME (U64 v)`;;

let x64_region_frame = new_definition
 `x64_region_frame (bias:num) (sp:num) (sent:x64_data) (stop:x64_data) (p:word64) <=>
    x64_close_frame bias sp sent stop p /\
    x64_load 8 (x64_dmem stop) (W64 (sp + 16)) = x64_load 8 (x64_dmem sent) (W64 (sp + 16)) /\
    (?x. x64_load 8 (x64_dmem stop) (W64 (sp + 8)) = SOME x)`;;

let x64_loop_input = new_definition
 `x64_loop_input (sp:num) (jobs:word64) (size:word64) (ptr:word64) (v:word64) (d:x64_data) <=>
    x64_input_ready sp jobs size ptr d /\
    x64_call_sp d = W64 sp /\
    x64_slot d 0 v /\
    x64_load 8 (x64_dmem d) (W64 (sp + 16)) = SOME (U64 (W64 x64_region_size))`;;

let X64_LEN_RESULT_TEXT = prove
 (`LENGTH x64_result_text = 14`,
  REWRITE_TAC[x64_result_text; x64_save_base; x64_cmp_failed; x64_jump_failure;
              x64_failure_disp; LENGTH_APPEND; LENGTH_MAP; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X64_ELF_EMBEDDED_RESULT_TEXT = prove
 (`!f bias value old.
     elf_file_at f 1494642 x64_result_text /\ 2642696 + bias < WORD64_MOD ==>
     x64_result_at (elf_install_image f bias elf_checker_relocations value old) bias`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x64_result_at] THEN
  SUBGOAL_THEN `W64 (1498738 + bias) = W64 ((1494642 + 4096) + bias)` SUBST1_TAC THENL
   [AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC X64_ELF_EMBEDDED_EXEC_SLICE THEN
    ASM_REWRITE_TAC[X64_LEN_RESULT_TEXT] THEN CONV_TAC NUM_REDUCE_CONV]);;

let X64_RESULT_SLICES = prove
 (`!m bias.
     x64_result_at m bias ==>
     x64_bytes_at m (W64 (1498738 + bias)) x64_save_base /\
     x64_bytes_at m (W64 (1498742 + bias)) x64_cmp_failed /\
     x64_bytes_at m (W64 (1498746 + bias)) x64_jump_failure`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_result_at; x64_result_text; X64_BYTES_AT_APPEND; X64_W64_SITE_OFFSET] THEN
  REWRITE_TAC[x64_save_base; x64_cmp_failed; x64_jump_failure; x64_failure_disp;
              LENGTH_MAP; LENGTH] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  DISCH_THEN (fun h -> ACCEPT_TAC h));;

let X64_DECODE_SAVE_BASE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_save_base tail) =
            SOME (XMov64 (XMem (MK_addr RSP NONE (W64 0))) (XRM (XReg RAX)), 4)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_save_base] THEN tail_decode_eval_rs);;

let X64_JUMP_FAILURE_TARGET = prove
 (`!p tail.
     x64_numeric_target p (APPEND x64_jump_failure tail) = w64_add (w64_offset p 6) (W64 942)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_numeric_target; x64_jump_failure; x64_failure_disp; MAP; APPEND] THEN
  step_eval_rs [x64_displacement_target; x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rs) THEN
  step_eval_rs []);;

let X64_DECODE_JUMP_FAILURE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_jump_failure tail) = SOME (XJumpIf CE [], 6)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_numeric_decode; x64_jump_failure; x64_failure_disp; MAP; APPEND] THEN
  step_eval_rs [x64_decode_at; x64_relative_cond; x64_decode_cond; x64_relative;
                x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv_rs) THEN REWRITE_TAC[] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rs) THEN
  step_eval_rs [] THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 15) (CONS (B8 132) (CONS (B8 174) (CONS (B8 3) (CONS (B8 0) (CONS (B8 0) tail)))))) =
     w64_add (w64_offset p 6) (W64 942)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_jump_failure; x64_failure_disp; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_JUMP_FAILURE_TARGET));
    REWRITE_TAC[]]);;

(* 3-step concrete result dispatch: `1498738 + bias` -> `1499694 + bias` (failed) or `1498752 + bias` (ok) *)
let X64_MAIN_REGION_RESULT_RUN = prove
 (`!bias d Q.
     x64_result_at (x64_dmem d) bias /\
     x64_result_at (x64_dmem (x64_put_base d)) bias /\
     (?x. x64_load 8 (x64_dmem d) (x64_regs d RSP) = SOME x) /\
     Q (MK_x64_state (x64_checked_map (x64_put_base d)) (W64 (x64_region_next_site (x64_regs d RAX) + bias))) ==>
     x64_terminates x64_close_step Q (MK_x64_state d (W64 (1498738 + bias)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `old:num` ASSUME_TAC) ASSUME_TAC))) THEN
  MP_TAC (MATCH_MP X64_RESULT_SLICES (ASSUME `x64_result_at (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (MATCH_MP X64_RESULT_SLICES (ASSUME `x64_result_at (x64_dmem (x64_put_base d)) bias`)) THEN
  DISCH_THEN (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  (* Step 1: mov [rsp], rax *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_CLOSE_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_CLOSE_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r1. x64_current_bytes (x64_dmem d) (W64 (1498738 + bias)) 15 = APPEND x64_save_base r1`
    (X_CHOOSE_THEN `r1:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[x64_save_base; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_SAVE_BASE; x64_interp_all; x64_read_op_all; X64_READ_REG64;
                  x64_write_rm_all; x64_write_mem_all; x64_eval_addr; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `W64 (U64 (x64_regs d RSP) + U64 (W64 0) + 0) = x64_regs d RSP` SUBST1_TAC THENL
   [REWRITE_TAC[U64_W64; MOD_0; ADD_CLAUSES; W64_U64]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN REWRITE_TAC[GSYM x64_put_base] THEN
  (* Step 2: cmp rax, -1 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_CLOSE_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_CLOSE_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r2. x64_current_bytes (x64_dmem (x64_put_base d)) (W64 (1498742 + bias)) 15 = APPEND x64_cmp_failed r2`
    (X_CHOOSE_THEN `r2:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[x64_cmp_failed; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_CMP_FAILED; x64_interp_all; x64_read_op_all; X64_READ_REG64;
                  X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM x64_checked_map] THEN
  (* Step 3: je +942 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_CLOSE_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_CLOSE_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r3. x64_current_bytes (x64_dmem (x64_checked_map (x64_put_base d))) (W64 (1498746 + bias)) 15 = APPEND x64_jump_failure r3`
    (X_CHOOSE_THEN `r3:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [REWRITE_TAC[x64_checked_map; x64_set_flags; x64_dmem] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_jump_failure; x64_failure_disp; MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_JUMP_FAILURE; X64_JUMP_FAILURE_TARGET; x64_interp_all;
                  X64_W64_SITE_OFFSET; W64_ADD_W64] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `(1498752 + bias) + 942 = 1499694 + bias` SUBST1_TAC THENL
   [SUBGOAL_THEN `(1498752 + bias) + 942 = (1498752 + 942) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_test_cond CE (x64_stat (x64_checked_map (x64_put_base d))) <=>
                x64_regs d RAX = W64 (WORD64_MOD - 1)` SUBST1_TAC THENL
   [REWRITE_TAC[x64_checked_map; x64_put_base; x64_set_flags; x64_set_mem; x64_stat; x64_regs;
                x64_map_failed_word; X64_CMP_EQUAL_W64];
    ALL_TAC] THEN
  COND_CASES_TAC THEN MATCH_MP_TAC X64_TERMINATES_BASE THEN
  MP_TAC (REWRITE_RULE[x64_region_next_site]
    (ASSUME `(Q:x64_state->bool) (MK_x64_state (x64_checked_map (x64_put_base d)) (W64 (x64_region_next_site (x64_regs d RAX) + bias)))`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC);;

(* 4-step post-mmap RET + result dispatch (`X64MainRegionReturn.region_return`) *)
let X64_MAIN_REGION_RETURN = prove
 (`!bias sp jobs size ptr sent stop p.
     2642696 + bias <= sp /\
     sp + 48 < WORD64_MOD /\
     x64_result_at (x64_dmem sent) bias /\
     x64_region_request bias sp jobs size ptr sent /\
     x64_region_frame bias sp sent stop p ==>
     x64_terminates x64_close_step
       (\u. x64_pc u = W64 (x64_region_next_site (x64_regs stop RAX) + bias) /\
            x64_loop_input sp jobs size ptr (x64_regs stop RAX) (x64_machine u) /\
            x64_dmem (x64_machine u) = x64_store 8 (x64_dmem stop) (W64 (sp + 8)) (U64 (x64_regs stop RAX)))
       (MK_x64_state stop p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_region_request; x64_region_frame; x64_close_frame] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)
      (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)
        (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))))) THEN
  (* Step 1: RET from mmap@PLT -> 1498738 + bias *)
  MATCH_MP_TAC X64_TERMINATES_BIND THEN
  EXISTS_TAC `\u. u = MK_x64_state (x64_ret_data stop) (W64 (1498738 + bias)) /\
                  x64_call_sp (x64_ret_data stop) = W64 sp /\
                  x64_regs (x64_ret_data stop) RSP = W64 (sp + 8) /\
                  x64_load 8 (x64_dmem stop) (W64 sp) = SOME (U64 (W64 (1498738 + bias)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_CLOSE_TERMINATES_LIFT_MAP THEN MATCH_MP_TAC X64_MAP_TERMINATES_LIFT_ARGV THEN
    MATCH_MP_TAC X64_ARGV_TERMINATES_LIFT_TEST THEN
    MATCH_MP_TAC (SPECL [`bias:num`; `sent:x64_data`; `stop:x64_data`; `p:word64`;
                         `W64 (1498738 + bias)`] X64_POPPED_RET) THEN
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
  DISCH_THEN (fun h ->
    let heq = CONJUNCT1 h in
    SUBST1_TAC heq THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS (CONJUNCT2 h))) THEN
  ABBREV_TAC `d = x64_ret_data stop` THEN
  SUBGOAL_THEN `x64_dmem d = x64_dmem stop /\ x64_regs d RAX = x64_regs stop RAX /\
                x64_regs d R14 = size /\ x64_regs d R15 = ptr`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
   [EXPAND_TAC "d" THEN REWRITE_TAC[x64_ret_data; x64_set_reg; x64_dmem; x64_regs; put_reg; distinctness "reg16"] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_result_at (x64_dmem stop) bias` ASSUME_TAC THENL
   [REWRITE_TAC[x64_result_at] THEN
    MATCH_MP_TAC (SPECL [`bias:num`; `sent:x64_data`; `stop:x64_data`; `p:word64`;
                         `1498738`; `x64_result_text`] X64_RET_FRAME_PRESERVES_BELOW) THEN
    ASM_REWRITE_TAC[GSYM x64_result_at; X64_LEN_RESULT_TEXT] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `sp + 8 < WORD64_MOD /\ (sp + 8) + 8 < WORD64_MOD /\ (sp + 16) + 8 < WORD64_MOD /\ (sp + 40) + 8 < WORD64_MOD`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 48` THEN
    ASM_REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_dmem (x64_put_base d) = x64_store 8 (x64_dmem stop) (W64 (sp + 8)) (U64 (x64_regs stop RAX))`
    ASSUME_TAC THENL
   [REWRITE_TAC[x64_put_base; x64_set_mem; x64_dmem] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC X64_MAIN_REGION_RESULT_RUN THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[x64_result_at] THEN MATCH_MP_TAC X64_STORE_DISJOINT_BYTES_BELOW THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GSYM x64_result_at] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[X64_LEN_RESULT_TEXT] THEN CONV_TAC NUM_REDUCE_CONV;
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `sp:num` THEN ASM_REWRITE_TAC[LE_ADD];
      FIRST_ASSUM ACCEPT_TAC];
    ASM_REWRITE_TAC[];
    BETA_TAC THEN REWRITE_TAC[x64_pc; x64_machine; x64_loop_input; x64_input_ready; x64_slot] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `x64_dmem (x64_checked_map (x64_put_base d)) =
                  x64_store 8 (x64_dmem stop) (W64 (sp + 8)) (U64 (x64_regs stop RAX))` ASSUME_TAC THENL
     [REWRITE_TAC[x64_checked_map; x64_set_flags; x64_dmem] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `!r. x64_regs (x64_checked_map (x64_put_base d)) r = x64_regs d r` ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[x64_checked_map; x64_put_base; x64_set_flags; x64_set_mem; x64_regs];
      ALL_TAC] THEN
    SUBGOAL_THEN `x64_call_sp (x64_checked_map (x64_put_base d)) = W64 sp` ASSUME_TAC THENL
     [REWRITE_TAC[x64_call_sp] THEN ASM_REWRITE_TAC[X64_W64_SUB_8] THEN ASM_REWRITE_TAC[GSYM x64_call_sp]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REPEAT CONJ_TAC THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THENL
       [ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN
          `x64_load 8 (x64_store 8 (x64_dmem stop) (W64 (sp + 8)) (U64 (x64_regs stop RAX))) (W64 (sp + 40)) =
           x64_load 8 (x64_dmem stop) (W64 (sp + 40))` SUBST1_TAC THENL
         [MATCH_MP_TAC X64_STORE_PRESERVES_DISJOINT_WORD THEN
          MATCH_MP_TAC X64_APART_LOCALS THEN ASM_REWRITE_TAC[] THEN DISJ1_TAC THEN
          REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
          ASM_REWRITE_TAC[]];
        EXISTS_TAC `U64 (W64 (1498738 + bias))` THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN
          `x64_load 8 (x64_store 8 (x64_dmem stop) (W64 (sp + 8)) (U64 (x64_regs stop RAX))) (W64 sp) =
           x64_load 8 (x64_dmem stop) (W64 sp)` SUBST1_TAC THENL
         [MATCH_MP_TAC X64_STORE_PRESERVES_DISJOINT_WORD THEN
          MATCH_MP_TAC X64_APART_LOCALS THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
          REWRITE_TAC[LE_REFL];
          FIRST_ASSUM ACCEPT_TAC];
        ASM_REWRITE_TAC[W64_OFFSET_0; X64_LOAD_STORE_WORD];
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN
          `x64_load 8 (x64_store 8 (x64_dmem stop) (W64 (sp + 8)) (U64 (x64_regs stop RAX))) (W64 (sp + 16)) =
           x64_load 8 (x64_dmem stop) (W64 (sp + 16))` SUBST1_TAC THENL
         [MATCH_MP_TAC X64_STORE_PRESERVES_DISJOINT_WORD THEN
          MATCH_MP_TAC X64_APART_LOCALS THEN ASM_REWRITE_TAC[] THEN DISJ1_TAC THEN
          REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
          ASM_REWRITE_TAC[]]];
      FIRST_ASSUM ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Part 5: 64-bit Page Mask Algebra & `X64MainAdvise.v`                      *)
(* ------------------------------------------------------------------------- *)
let BIT_OP_AND_SHIFT_MASK = prove
 (`!k n a b. bit_op_n (k + n) (/\) a (2 EXP k * b) = 2 EXP k * bit_op_n n (/\) (a DIV 2 EXP k) b`,
  INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES; EXP; MULT_CLAUSES; DIV_1];
    REWRITE_TAC[ADD_CLAUSES; EXP; GSYM MULT_ASSOC; bit_op_n; ODD_MULT] THEN
    SUBGOAL_THEN `ODD 2 <=> F` (fun h -> REWRITE_TAC[h]) THENL
     [REWRITE_TAC[TWO; ONE; ODD]; ALL_TAC] THEN
    SUBGOAL_THEN `(2 * (2 EXP k * b)) DIV 2 = 2 EXP k * b` SUBST1_TAC THENL
     [MATCH_MP_TAC DIV_MULT THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[ADD_CLAUSES; GSYM MULT_ASSOC] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[DIV_DIV]]);;

let X64_BIT_OP_PAGE_MASK = prove
 (`!x. x < WORD64_MOD ==> bit_op_n 64 (/\) x (WORD64_MOD - 2097152) = 2097152 * (x DIV 2097152)`,
  X_GEN_TAC `x:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `64 = 21 + 43` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `WORD64_MOD - 2097152 = 2 EXP 21 * (2 EXP 43 - 1)` SUBST1_TAC THENL
   [REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[BIT_OP_AND_SHIFT_MASK] THEN
  SUBGOAL_THEN `2 EXP 21 = 2097152` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN `bit_op_n 43 (/\) (x DIV 2097152) (2 EXP 43 - 1) =
                bit_op_n (43 + 0) (/\) (x DIV 2097152) (2 EXP 43 - 1)` SUBST1_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES]; ALL_TAC] THEN
  REWRITE_TAC[BIT_OP_AND_MASK_MOD] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC (SPECL [`2097152`; `x:num`; `2 EXP 43`] RDIV_LT_EQ) THEN
  SUBGOAL_THEN `~(2097152 = 0)` (fun h -> REWRITE_TAC[h]) THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `2097152 * 2 EXP 43 = WORD64_MOD` SUBST1_TAC THENL
   [REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV; FIRST_ASSUM ACCEPT_TAC]);;

let x64_page_mask_w64 = new_definition `x64_page_mask_w64 : word64 = W64 (WORD64_MOD - 2097152)`;;
let x64_page = new_definition `x64_page (x:word64) : word64 = w64_and x x64_page_mask_w64`;;
let x64_advise_lo = new_definition `x64_advise_lo (d:x64_data) : word64 = x64_page (x64_regs d RBX)`;;
let x64_advise_hi = new_definition `x64_advise_hi (d:x64_data) : word64 = w64_add (x64_page (x64_regs d R13)) x64_page_mask_w64`;;
let x64_advise_span = new_definition `x64_advise_span (d:x64_data) : word64 = w64_sub (x64_advise_hi d) (x64_advise_lo d)`;;

let X64_PAGE_EXACT = prove
 (`!x. x < WORD64_MOD ==> x64_page (W64 x) = W64 (2097152 * (x DIV 2097152))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x64_page; x64_page_mask_w64; w64_and; U64_W64] THEN
  SUBGOAL_THEN `x MOD WORD64_MOD = x` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(WORD64_MOD - 2097152) MOD WORD64_MOD = WORD64_MOD - 2097152` SUBST1_TAC THENL
   [REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC X64_BIT_OP_PAGE_MASK THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_PAGE_SUB_MOD = prove
 (`!x. x < WORD64_MOD ==> x64_page (W64 x) = W64 (x - x MOD 2097152)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[X64_PAGE_EXACT] THEN AP_TERM_TAC THEN
  MP_TAC (SPECL [`x:num`; `2097152`] DIVISION) THEN
  SUBGOAL_THEN `~(2097152 = 0)` (fun h -> REWRITE_TAC[h]) THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (fun h ->
    GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [h] THEN
    REWRITE_TAC[ADD_SUB] THEN MATCH_ACCEPT_TAC MULT_SYM) (K ALL_TAC)));;

let X64_ALIGNED_MULTIPLE = prove
 (`!x. (2097152 * x) MOD 2097152 = 0`,
  GEN_TAC THEN REWRITE_TAC[MOD_MULT]);;

(* Inline `advise_huge` bytes (`X64MainAdvise.v`, 44 bytes at `1498827 + bias`) *)
let x64_move_lo     = new_definition `x64_move_lo     : byte8 list = MAP B8 [72; 137; 223]`;;
let x64_mask_lo     = new_definition `x64_mask_lo     : byte8 list = MAP B8 [72; 129; 231; 0; 0; 224; 255]`;;
let x64_move_hi     = new_definition `x64_move_hi     : byte8 list = MAP B8 [76; 137; 238]`;;
let x64_mask_hi     = new_definition `x64_mask_hi     : byte8 list = MAP B8 [72; 129; 230; 0; 0; 224; 255]`;;
let x64_end_back    = new_definition `x64_end_back    : byte8 list = MAP B8 [72; 129; 198; 0; 0; 224; 255]`;;
let x64_distance    = new_definition `x64_distance    : byte8 list = MAP B8 [72; 41; 254]`;;
let x64_empty_span  = new_definition `x64_empty_span  : byte8 list = MAP B8 [118; 213]`;;
let x64_advice      = new_definition `x64_advice      : byte8 list = MAP B8 [186; 14; 0; 0; 0]`;;
let x64_advise_disp = new_definition `x64_advise_disp : byte8 list = MAP B8 [235; 79; 17; 0]`;;
let x64_advise_call = new_definition `x64_advise_call : byte8 list = CONS (B8 232) x64_advise_disp`;;
let x64_advise_resume = new_definition `x64_advise_resume : byte8 list = MAP B8 [235; 201]`;;

let x64_hint_text = new_definition
 `x64_hint_text : byte8 list =
    APPEND x64_move_lo (APPEND x64_mask_lo (APPEND x64_move_hi (APPEND x64_mask_hi
      (APPEND x64_end_back (APPEND x64_distance (APPEND x64_empty_span
        (APPEND x64_advice (APPEND x64_advise_call x64_advise_resume))))))))`;;

let x64_hint_at = new_definition
 `x64_hint_at (m:word64->byte8 option) (bias:num) <=>
    x64_bytes_at m (W64 (1498827 + bias)) x64_hint_text`;;

let X64_LEN_HINT_TEXT = prove
 (`LENGTH x64_hint_text = 44`,
  REWRITE_TAC[x64_hint_text; x64_move_lo; x64_mask_lo; x64_move_hi; x64_mask_hi;
              x64_end_back; x64_distance; x64_empty_span; x64_advice; x64_advise_call;
              x64_advise_disp; x64_advise_resume; LENGTH_APPEND; LENGTH_MAP; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X64_ELF_EMBEDDED_HINT_TEXT = prove
 (`!f bias value old.
     elf_file_at f 1494731 x64_hint_text /\ 2642696 + bias < WORD64_MOD ==>
     x64_hint_at (elf_install_image f bias elf_checker_relocations value old) bias`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x64_hint_at] THEN
  SUBGOAL_THEN `W64 (1498827 + bias) = W64 ((1494731 + 4096) + bias)` SUBST1_TAC THENL
   [AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC X64_ELF_EMBEDDED_EXEC_SLICE THEN
    ASM_REWRITE_TAC[X64_LEN_HINT_TEXT] THEN CONV_TAC NUM_REDUCE_CONV]);;

let X64_HINT_SLICES = prove
 (`!m bias.
     x64_hint_at m bias ==>
     x64_bytes_at m (W64 (1498827 + bias)) x64_move_lo /\
     x64_bytes_at m (W64 (1498830 + bias)) x64_mask_lo /\
     x64_bytes_at m (W64 (1498837 + bias)) x64_move_hi /\
     x64_bytes_at m (W64 (1498840 + bias)) x64_mask_hi /\
     x64_bytes_at m (W64 (1498847 + bias)) x64_end_back /\
     x64_bytes_at m (W64 (1498854 + bias)) x64_distance /\
     x64_bytes_at m (W64 (1498857 + bias)) x64_empty_span /\
     x64_bytes_at m (W64 (1498859 + bias)) x64_advice /\
     x64_bytes_at m (W64 (1498864 + bias)) x64_advise_call /\
     x64_bytes_at m (W64 (1498869 + bias)) x64_advise_resume`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_hint_at; x64_hint_text; X64_BYTES_AT_APPEND; X64_W64_SITE_OFFSET] THEN
  REWRITE_TAC[x64_move_lo; x64_mask_lo; x64_move_hi; x64_mask_hi; x64_end_back;
              x64_distance; x64_empty_span; x64_advice; x64_advise_call;
              x64_advise_disp; x64_advise_resume; LENGTH_MAP; LENGTH] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  DISCH_THEN (fun h -> ACCEPT_TAC h));;

(* Exact deterministic post-SUB range state (SUB overwrites both AND undefined AFs) *)
let x64_advise_range_data = new_definition
 `x64_advise_range_data (d:x64_data) : x64_data =
    let a = x64_set_reg d RDI (x64_advise_lo d) in
    let b = x64_set_reg a RSI (x64_advise_span d) in
    x64_set_flags b (x64_sub_flags (x64_advise_hi d) (x64_advise_lo d) (x64_advise_span d))`;;

let x64_advise_hint_args = new_definition
 `x64_advise_hint_args (d:x64_data) : x64_data =
    x64_set_reg (x64_advise_range_data d) RDX (W64 14)`;;

let X64_RANGE_CONDITION = prove
 (`!d. x64_test_cond CBE (x64_stat (x64_advise_range_data d)) <=>
       U64 (x64_advise_hi d) <= U64 (x64_advise_lo d)`,
  GEN_TAC THEN
  REWRITE_TAC[x64_advise_range_data; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[x64_test_cond; x64_stat; x64_set_flags; x64_sub_flags; x64_flags_from_result;
              fl_cf; fl_zf; x64_advise_span; X64_SUB_CARRY_UNSIGNED; W64_SUB_ZERO_IFF] THEN
  REWRITE_TAC[W64_EQ_IFF; LE_LT]);;

(* Decode lemmas for all 10 instructions in `x64_hint_text` *)
let X64_DECODE_MOVE_LO = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_move_lo tail) =
            SOME (XMov64 (XReg RDI) (XRM (XReg RBX)), 3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_move_lo] THEN tail_decode_eval_rs);;

let X64_DECODE_MASK_LO = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_mask_lo tail) =
            SOME (XBin XAnd (XReg RDI) (XImm x64_page_mask_w64), 7)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_mask_lo; x64_page_mask_w64; WORD64_MOD] THEN tail_decode_eval_rs);;

let X64_DECODE_MOVE_HI = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_move_hi tail) =
            SOME (XMov64 (XReg RSI) (XRM (XReg R13)), 3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_move_hi] THEN tail_decode_eval_rs);;

let X64_DECODE_MASK_HI = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_mask_hi tail) =
            SOME (XBin XAnd (XReg RSI) (XImm x64_page_mask_w64), 7)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_mask_hi; x64_page_mask_w64; WORD64_MOD] THEN tail_decode_eval_rs);;

let X64_DECODE_END_BACK = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_end_back tail) =
            SOME (XBin XAdd (XReg RSI) (XImm x64_page_mask_w64), 7)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_end_back; x64_page_mask_w64; WORD64_MOD] THEN tail_decode_eval_rs);;

let X64_DECODE_DISTANCE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_distance tail) =
            SOME (XBin XSub (XReg RSI) (XRM (XReg RDI)), 3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_distance] THEN tail_decode_eval_rs);;

let X64_EMPTY_SPAN_TARGET = prove
 (`!p tail.
     x64_numeric_target p (APPEND x64_empty_span tail) =
     w64_add (w64_offset p 2) (W64 (WORD64_MOD - 43))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_numeric_target; x64_empty_span; MAP; APPEND] THEN
  step_eval_rs [x64_displacement_target; x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rs) THEN
  step_eval_rs []);;

let X64_DECODE_EMPTY_SPAN = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_empty_span tail) = SOME (XJumpIf CBE [], 2)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_numeric_decode; x64_empty_span; MAP; APPEND] THEN
  step_eval_rs [x64_decode_at; x64_relative_cond; x64_decode_cond; x64_relative;
                x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv_rs) THEN REWRITE_TAC[] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rs) THEN
  step_eval_rs [] THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 118) (CONS (B8 213) tail)) =
     w64_add (w64_offset p 2) (W64 (WORD64_MOD - 43))` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_empty_span; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_EMPTY_SPAN_TARGET));
    REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV]);;

let X64_DECODE_NUM_ADVICE_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_advice tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_advice] THEN tail_decode_eval_rs);;

let X64_DECODE_EXTRA_ADVICE = prove
 (`!tail. x64_decode_extra (APPEND x64_advice tail) = SOME (XImm32 RDX 14, 5)`,
  GEN_TAC THEN REWRITE_TAC[x64_advice] THEN extra_eval_rs);;

let X64_ADVISE_CALL_TARGET = prove
 (`!p tail.
     x64_numeric_target p (APPEND x64_advise_call tail) =
     w64_add (w64_offset p 5) (W64 1134571)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_numeric_target; x64_advise_call; x64_advise_disp; MAP; APPEND] THEN
  step_eval_rs [x64_displacement_target; x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rs) THEN
  step_eval_rs []);;

let X64_DECODE_ADVISE_CALL = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_advise_call tail) = SOME (XCall [], 5)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_numeric_decode; x64_advise_call; x64_advise_disp; MAP; APPEND] THEN
  step_eval_rs [x64_decode_at; x64_relative; x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rs) THEN
  step_eval_rs [] THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 232) (CONS (B8 235) (CONS (B8 79) (CONS (B8 17) (CONS (B8 0) tail))))) =
     w64_add (w64_offset p 5) (W64 1134571)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_advise_call; x64_advise_disp; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_ADVISE_CALL_TARGET));
    REWRITE_TAC[]]);;

let X64_ADVISE_RESUME_TARGET = prove
 (`!p tail.
     x64_numeric_target p (APPEND x64_advise_resume tail) =
     w64_add (w64_offset p 2) (W64 (WORD64_MOD - 55))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_numeric_target; x64_advise_resume; MAP; APPEND] THEN
  step_eval_rs [x64_displacement_target; x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rs) THEN
  step_eval_rs []);;

let X64_DECODE_ADVISE_RESUME = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_advise_resume tail) = SOME (XJump [], 2)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_numeric_decode; x64_advise_resume; MAP; APPEND] THEN
  step_eval_rs [x64_decode_at; x64_relative; x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rs) THEN
  step_eval_rs [] THEN
  SUBGOAL_THEN
    `x64_numeric_target p (CONS (B8 235) (CONS (B8 201) tail)) =
     w64_add (w64_offset p 2) (W64 (WORD64_MOD - 55))` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_advise_resume; MAP; APPEND]
      (SPECL [`p:word64`; `tail:byte8 list`] X64_ADVISE_RESUME_TARGET));
    REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV]);;

(* Helper: normalizing stacked `set_reg`/`set_flags` updates into `x64_advise_range_data` *)
let X64_SET_REG_SAME = prove
 (`!d r v1 v2. x64_set_reg (x64_set_reg d r v1) r v2 = x64_set_reg d r v2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_set_reg; x64_regs; x64_stat; x64_dmem] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; put_reg] THEN X_GEN_TAC `q:reg16` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let X64_SET_FLAGS_SET_REG_SWAP = prove
 (`!d r v fl. x64_set_reg (x64_set_flags d fl) r v = x64_set_flags (x64_set_reg d r v) fl`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_set_reg; x64_set_flags; x64_regs; x64_stat; x64_dmem]);;

let X64_SET_FLAGS_SAME = prove
 (`!d f1 f2. x64_set_flags (x64_set_flags d f1) f2 = x64_set_flags d f2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_set_flags; x64_regs; x64_stat; x64_dmem]);;

(* 7-step concrete range check (`X64MainAdvise.range_branch`) *)
let X64_ADVISE_RANGE_BRANCH = prove
 (`!bias d Q.
     x64_hint_at (x64_dmem d) bias /\
     Q (MK_x64_state (x64_advise_range_data d)
          (W64 ((if U64 (x64_advise_hi d) <= U64 (x64_advise_lo d) then 1498816 else 1498859) + bias))) ==>
     x64_terminates x64_output_step Q (MK_x64_state d (W64 (1498827 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC (MATCH_MP X64_HINT_SLICES (ASSUME `x64_hint_at (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* Step 1: mov rdi, rbx *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r1. x64_current_bytes (x64_dmem d) (W64 (1498827 + bias)) 15 = APPEND x64_move_lo r1`
    (X_CHOOSE_THEN `r1:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[x64_move_lo; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_MOVE_LO; x64_interp_all; x64_read_op_all; X64_READ_REG64;
                  X64_WRITE_REG64; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  ABBREV_TAC `d1 = x64_set_reg d RDI (x64_regs d RBX)` THEN
  (* Step 2: and rdi, -2097152 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r2. x64_current_bytes (x64_dmem d1) (W64 (1498830 + bias)) 15 = APPEND x64_mask_lo r2`
    (X_CHOOSE_THEN `r2:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "d1" THEN REWRITE_TAC[x64_set_reg; x64_dmem] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_mask_lo; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_MASK_LO; x64_interp_all; x64_read_op_all; X64_READ_REG64;
                  X64_WRITE_REG64; X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  X_GEN_TAC `af1:bool` THEN
  SUBGOAL_THEN `w64_and (x64_regs d1 RDI) x64_page_mask_w64 = x64_advise_lo d` SUBST1_TAC THENL
   [EXPAND_TAC "d1" THEN REWRITE_TAC[x64_advise_lo; x64_page; X64_REGS_SET_REG]; ALL_TAC] THEN
  ABBREV_TAC `d2 = x64_set_reg (x64_set_flags d1 (x64_flags_from_result (x64_advise_lo d) F af1 F)) RDI (x64_advise_lo d)` THEN
  (* Step 3: mov rsi, r13 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r3. x64_current_bytes (x64_dmem d2) (W64 (1498837 + bias)) 15 = APPEND x64_move_hi r3`
    (X_CHOOSE_THEN `r3:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "d2" THEN EXPAND_TAC "d1" THEN
      REWRITE_TAC[x64_set_reg; x64_set_flags; x64_dmem] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_move_hi; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_MOVE_HI; x64_interp_all; x64_read_op_all; X64_READ_REG64;
                  X64_WRITE_REG64; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `x64_regs d2 R13 = x64_regs d R13` SUBST1_TAC THENL
   [EXPAND_TAC "d2" THEN EXPAND_TAC "d1" THEN
    REWRITE_TAC[x64_set_reg; x64_set_flags; x64_regs; put_reg; distinctness "reg16"]; ALL_TAC] THEN
  ABBREV_TAC `d3 = x64_set_reg d2 RSI (x64_regs d R13)` THEN
  (* Step 4: and rsi, -2097152 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r4. x64_current_bytes (x64_dmem d3) (W64 (1498840 + bias)) 15 = APPEND x64_mask_hi r4`
    (X_CHOOSE_THEN `r4:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "d3" THEN EXPAND_TAC "d2" THEN EXPAND_TAC "d1" THEN
      REWRITE_TAC[x64_set_reg; x64_set_flags; x64_dmem] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_mask_hi; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_MASK_HI; x64_interp_all; x64_read_op_all; X64_READ_REG64;
                  X64_WRITE_REG64; X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  X_GEN_TAC `af2:bool` THEN
  SUBGOAL_THEN `w64_and (x64_regs d3 RSI) x64_page_mask_w64 = x64_page (x64_regs d R13)` SUBST1_TAC THENL
   [EXPAND_TAC "d3" THEN REWRITE_TAC[x64_page; X64_REGS_SET_REG]; ALL_TAC] THEN
  ABBREV_TAC `d4 = x64_set_reg (x64_set_flags d3 (x64_flags_from_result (x64_page (x64_regs d R13)) F af2 F)) RSI (x64_page (x64_regs d R13))` THEN
  (* Step 5: add rsi, -2097152 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r5. x64_current_bytes (x64_dmem d4) (W64 (1498847 + bias)) 15 = APPEND x64_end_back r5`
    (X_CHOOSE_THEN `r5:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "d4" THEN EXPAND_TAC "d3" THEN EXPAND_TAC "d2" THEN EXPAND_TAC "d1" THEN
      REWRITE_TAC[x64_set_reg; x64_set_flags; x64_dmem] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_end_back; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_END_BACK; x64_interp_all; x64_read_op_all; X64_READ_REG64;
                  X64_WRITE_REG64; X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `x64_regs d4 RSI = x64_page (x64_regs d R13)` SUBST1_TAC THENL
   [EXPAND_TAC "d4" THEN REWRITE_TAC[X64_REGS_SET_REG]; ALL_TAC] THEN
  REWRITE_TAC[GSYM x64_advise_hi] THEN
  ABBREV_TAC `d5 = x64_set_reg (x64_set_flags d4 (x64_add_flags x64_page_mask_w64 (x64_page (x64_regs d R13)) (x64_advise_hi d))) RSI (x64_advise_hi d)` THEN
  (* Step 6: sub rsi, rdi *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r6. x64_current_bytes (x64_dmem d5) (W64 (1498854 + bias)) 15 = APPEND x64_distance r6`
    (X_CHOOSE_THEN `r6:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "d5" THEN EXPAND_TAC "d4" THEN EXPAND_TAC "d3" THEN EXPAND_TAC "d2" THEN EXPAND_TAC "d1" THEN
      REWRITE_TAC[x64_set_reg; x64_set_flags; x64_dmem] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_distance; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_DISTANCE; x64_interp_all; x64_read_op_all; X64_READ_REG64;
                  X64_WRITE_REG64; X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `x64_regs d5 RSI = x64_advise_hi d /\ x64_regs d5 RDI = x64_advise_lo d`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
   [EXPAND_TAC "d5" THEN EXPAND_TAC "d4" THEN EXPAND_TAC "d3" THEN EXPAND_TAC "d2" THEN EXPAND_TAC "d1" THEN
    REWRITE_TAC[x64_set_reg; x64_set_flags; x64_regs; put_reg; distinctness "reg16"]; ALL_TAC] THEN
  REWRITE_TAC[GSYM x64_advise_span] THEN
  SUBGOAL_THEN
    `x64_set_reg (x64_set_flags d5 (x64_sub_flags (x64_advise_hi d) (x64_advise_lo d) (x64_advise_span d)))
       RSI (x64_advise_span d) = x64_advise_range_data d` SUBST1_TAC THENL
   [EXPAND_TAC "d5" THEN EXPAND_TAC "d4" THEN EXPAND_TAC "d3" THEN EXPAND_TAC "d2" THEN EXPAND_TAC "d1" THEN
    REWRITE_TAC[x64_advise_range_data; LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[X64_SET_FLAGS_SET_REG_SWAP; X64_SET_FLAGS_SAME; X64_SET_REG_SAME];
    ALL_TAC] THEN
  (* Step 7: jbe -43 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r7. x64_current_bytes (x64_dmem (x64_advise_range_data d)) (W64 (1498857 + bias)) 15 = APPEND x64_empty_span r7`
    (X_CHOOSE_THEN `r7:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [REWRITE_TAC[x64_advise_range_data; LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
      REWRITE_TAC[x64_set_flags; x64_set_reg; x64_dmem] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_empty_span; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_EMPTY_SPAN; X64_EMPTY_SPAN_TARGET; x64_interp_all;
                  X64_W64_SITE_OFFSET; X64_RANGE_CONDITION] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `w64_add (W64 (1498859 + bias)) (W64 (WORD64_MOD - 43)) = W64 (1498816 + bias)`
    SUBST1_TAC THENL
   [SUBGOAL_THEN `1498859 = 1498816 + 43` SUBST1_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV;
      SUBGOAL_THEN `(1498816 + 43) + bias = (1498816 + bias) + 43` SUBST1_TAC THENL
       [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
        REWRITE_TAC[W64_ADD_W64; GSYM ADD_ASSOC] THEN
        SUBGOAL_THEN `43 + (WORD64_MOD - 43) = WORD64_MOD` SUBST1_TAC THENL
         [REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
          REWRITE_TAC[W64_EQ_IFF; U64_W64; ADD_ASSOC] THEN GEN_REWRITE_TAC LAND_CONV [GSYM MOD_ADD_MOD] THEN REWRITE_TAC[MOD_REFL; ADD_CLAUSES; MOD_MOD_REFL]]]];
    ALL_TAC] THEN
  COND_CASES_TAC THEN MATCH_MP_TAC X64_TERMINATES_BASE THEN
  UNDISCH_TAC `(Q:x64_state->bool) (MK_x64_state (x64_advise_range_data d) (W64 ((if U64 (x64_advise_hi d) <= U64 (x64_advise_lo d) then 1498816 else 1498859) + bias)))` THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC);;

(* 9-step concrete positive madvise CALL (`X64MainAdvise.positive_request`) *)
let X64_ADVISE_POSITIVE_REQUEST = prove
 (`!bias d Q.
     x64_hint_at (x64_dmem d) bias /\
     U64 (x64_advise_lo d) < U64 (x64_advise_hi d) /\
     (?v. x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME v) /\
     (let out = x64_call_state (x64_advise_hint_args d) (W64 (1498869 + bias)) in
      x64_regs out RDI = x64_advise_lo d /\
      x64_regs out RSI = x64_advise_span d /\
      x64_regs out RDX = W64 14 /\
      x64_regs out RSP = x64_call_sp d /\
      x64_load 8 (x64_dmem out) (x64_regs out RSP) = SOME (U64 (W64 (1498869 + bias))) ==>
      Q (MK_x64_state out (W64 (2633440 + bias)))) ==>
     x64_terminates x64_caller_step Q (MK_x64_state d (W64 (1498827 + bias)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `old:num` ASSUME_TAC) ASSUME_TAC))) THEN
  MP_TAC (MATCH_MP X64_HINT_SLICES (ASSUME `x64_hint_at (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC X64_CALLER_TERMINATES_LIFT_OUTPUT THEN
  MATCH_MP_TAC X64_TERMINATES_IDEM THEN
  MATCH_MP_TAC X64_ADVISE_RANGE_BRANCH THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(U64 (x64_advise_hi d) <= U64 (x64_advise_lo d))` (fun h -> REWRITE_TAC[h]) THENL
   [REWRITE_TAC[NOT_LE] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  (* Step 8: mov edx, 14 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  SUBGOAL_THEN `?r8. x64_current_bytes (x64_dmem (x64_advise_range_data d)) (W64 (1498859 + bias)) 15 = APPEND x64_advice r8`
    (X_CHOOSE_THEN `r8:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [REWRITE_TAC[x64_advise_range_data; LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
      REWRITE_TAC[x64_set_flags; x64_set_reg; x64_dmem] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_advice; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_ADVICE_NONE; X64_DECODE_EXTRA_ADVICE;
                  x64_run_extra_all; x64_lo32; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM x64_advise_hint_args] THEN
  (* Step 9: call madvise@PLT (+1134571) *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r9. x64_current_bytes (x64_dmem (x64_advise_hint_args d)) (W64 (1498864 + bias)) 15 = APPEND x64_advise_call r9`
    (X_CHOOSE_THEN `r9:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [REWRITE_TAC[x64_advise_hint_args; x64_advise_range_data; LET_DEF; LET_END_DEF] THEN
      CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
      REWRITE_TAC[x64_set_flags; x64_set_reg; x64_dmem] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_advise_call; x64_advise_disp; MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_ADVISE_CALL; X64_ADVISE_CALL_TARGET; x64_interp_all;
                  X64_W64_SITE_OFFSET; W64_ADD_W64; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[x64_write_mem_all; X64_DMEM_SET_REG; GSYM x64_call_sp] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  SUBGOAL_THEN `x64_dmem (x64_advise_hint_args d) = x64_dmem d /\ x64_call_sp (x64_advise_hint_args d) = x64_call_sp d`
    (CONJUNCTS_THEN ASSUME_TAC) THENL
   [REWRITE_TAC[x64_advise_hint_args; x64_advise_range_data; x64_call_sp; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[x64_set_reg; x64_set_flags; x64_dmem; x64_regs; put_reg; distinctness "reg16"];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(1498869 + bias) + 1134571 = 2633440 + bias` SUBST1_TAC THENL
   [SUBGOAL_THEN `(1498869 + bias) + 1134571 = (1498869 + 1134571) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  MATCH_MP_TAC X64_TERMINATES_BASE THEN
  SUBGOAL_THEN
    `x64_set_mem (x64_set_reg (x64_advise_hint_args d) RSP (x64_call_sp d))
       (x64_store 8 (x64_dmem d) (x64_call_sp d) (U64 (W64 (1498869 + bias)))) =
     x64_call_state (x64_advise_hint_args d) (W64 (1498869 + bias))` SUBST1_TAC THENL
   [REWRITE_TAC[x64_call_state] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[X64_REGS_CALL_STATE; distinctness "reg16"; x64_advise_hint_args; x64_advise_range_data;
                LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[x64_set_reg; x64_set_flags; x64_regs; put_reg; distinctness "reg16"];
    REWRITE_TAC[X64_REGS_CALL_STATE; distinctness "reg16"; x64_advise_hint_args; x64_advise_range_data;
                LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[x64_set_reg; x64_set_flags; x64_regs; put_reg; distinctness "reg16"];
    REWRITE_TAC[X64_REGS_CALL_STATE; distinctness "reg16"; x64_advise_hint_args; x64_advise_range_data;
                LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[x64_set_reg; x64_set_flags; x64_regs; put_reg; distinctness "reg16"];
    REWRITE_TAC[X64_CALL_STACK] THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[X64_CALL_RETURN_WORD]]);;

(* 1-step concrete resume jump from return PC `1498869 + bias` -> `1498816 + bias` (`X64MainAdvise.resume_step`) *)
let X64_ADVISE_RESUME_STEP = prove
 (`!bias d Q.
     x64_hint_at (x64_dmem d) bias /\
     Q (MK_x64_state d (W64 (1498816 + bias))) ==>
     x64_terminates x64_caller_step Q (MK_x64_state d (W64 (1498869 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC (MATCH_MP X64_HINT_SLICES (ASSUME `x64_hint_at (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC X64_CALLER_TERMINATES_LIFT_OUTPUT THEN
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r. x64_current_bytes (x64_dmem d) (W64 (1498869 + bias)) 15 = APPEND x64_advise_resume r`
    (X_CHOOSE_THEN `r:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[x64_advise_resume; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_ADVISE_RESUME; X64_ADVISE_RESUME_TARGET; x64_interp_all;
                  X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `w64_add (W64 (1498871 + bias)) (W64 (WORD64_MOD - 55)) = W64 (1498816 + bias)`
    SUBST1_TAC THENL
   [SUBGOAL_THEN `1498871 = 1498816 + 55` SUBST1_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV;
      SUBGOAL_THEN `(1498816 + 55) + bias = (1498816 + bias) + 55` SUBST1_TAC THENL
       [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
        REWRITE_TAC[W64_ADD_W64; GSYM ADD_ASSOC] THEN
        SUBGOAL_THEN `55 + (WORD64_MOD - 55) = WORD64_MOD` SUBST1_TAC THENL
         [REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
          REWRITE_TAC[W64_EQ_IFF; U64_W64; ADD_ASSOC] THEN GEN_REWRITE_TAC LAND_CONV [GSYM MOD_ADD_MOD] THEN REWRITE_TAC[MOD_REFL; ADD_CLAUSES; MOD_MOD_REFL]]]];
    ALL_TAC] THEN
  MATCH_MP_TAC X64_TERMINATES_BASE THEN FIRST_ASSUM ACCEPT_TAC);;

(* ========================================================================= *)
(* Summary banner                                                            *)
(* ========================================================================= *)
let x64_numeric_main_region_setup_theorems = [
  "X64_CALLER_STEP_MONO", X64_CALLER_STEP_MONO;
  "X64_CALLER_STEP_LIFT_CLOSE", X64_CALLER_STEP_LIFT_CLOSE;
  "X64_CALLER_STEP_LIFT_OUTPUT", X64_CALLER_STEP_LIFT_OUTPUT;
  "X64_CALLER_TERMINATES_LIFT_CLOSE", X64_CALLER_TERMINATES_LIFT_CLOSE;
  "X64_CALLER_TERMINATES_LIFT_LOOP", X64_CALLER_TERMINATES_LIFT_LOOP;
  "X64_CALLER_TERMINATES_LIFT_OUTPUT", X64_CALLER_TERMINATES_LIFT_OUTPUT;
  "X64_SIGNED_CMP_TWO", X64_SIGNED_CMP_TWO;
  "X64_SIGNED_MODE", X64_SIGNED_MODE;
  "X64_LEN_SAVED_WORD", X64_LEN_SAVED_WORD;
  "X64_LOAD_SAVED_WORD", X64_LOAD_SAVED_WORD;
  "X64_ELF_EMBEDDED_RO_SLICE", X64_ELF_EMBEDDED_RO_SLICE;
  "X64_ELF_EMBEDDED_RO_WORD", X64_ELF_EMBEDDED_RO_WORD;
  "X64_APART_LOCALS", X64_APART_LOCALS;
  "X64_LEN_SETUP_TEXT", X64_LEN_SETUP_TEXT;
  "X64_ELF_EMBEDDED_SETUP_FILE", X64_ELF_EMBEDDED_SETUP_FILE;
  "X64_SETUP_SLICES", X64_SETUP_SLICES;
  "X64_DECODE_NUM_LEA_SIZE_NONE", X64_DECODE_NUM_LEA_SIZE_NONE;
  "X64_DECODE_EXTRA_LEA_SIZE", X64_DECODE_EXTRA_LEA_SIZE;
  "X64_DECODE_GET_SIZE", X64_DECODE_GET_SIZE;
  "X64_DECODE_NUM_NO_HINT_NONE", X64_DECODE_NUM_NO_HINT_NONE;
  "X64_DECODE_EXTRA_NO_HINT", X64_DECODE_EXTRA_NO_HINT;
  "X64_DECODE_SPILL_SIZE", X64_DECODE_SPILL_SIZE;
  "X64_DECODE_NUM_READ_WRITE_NONE", X64_DECODE_NUM_READ_WRITE_NONE;
  "X64_DECODE_EXTRA_READ_WRITE", X64_DECODE_EXTRA_READ_WRITE;
  "X64_DECODE_NUM_ANON_PRIVATE_NONE", X64_DECODE_NUM_ANON_PRIVATE_NONE;
  "X64_DECODE_EXTRA_ANON_PRIVATE", X64_DECODE_EXTRA_ANON_PRIVATE;
  "X64_CLOSE_FRESH_NO_FILE", X64_CLOSE_FRESH_NO_FILE;
  "X64_DECODE_CLOSE_NO_FILE", X64_DECODE_CLOSE_NO_FILE;
  "X64_MAP_FRESH_ZERO_OFFSET", X64_MAP_FRESH_ZERO_OFFSET;
  "X64_DECODE_SCALAR_ZERO_OFFSET", X64_DECODE_SCALAR_ZERO_OFFSET;
  "X64_REGION_CALL_TARGET", X64_REGION_CALL_TARGET;
  "X64_DECODE_REGION_CALL", X64_DECODE_REGION_CALL;
  "X64_MAIN_REGION_SETUP_RUN", X64_MAIN_REGION_SETUP_RUN;
  "X64_MAIN_REGION_REQUEST_RUN", X64_MAIN_REGION_REQUEST_RUN;
  "X64_MAIN_REGION_SEND", X64_MAIN_REGION_SEND;
  "X64_LEN_RESULT_TEXT", X64_LEN_RESULT_TEXT;
  "X64_ELF_EMBEDDED_RESULT_TEXT", X64_ELF_EMBEDDED_RESULT_TEXT;
  "X64_RESULT_SLICES", X64_RESULT_SLICES;
  "X64_DECODE_SAVE_BASE", X64_DECODE_SAVE_BASE;
  "X64_JUMP_FAILURE_TARGET", X64_JUMP_FAILURE_TARGET;
  "X64_DECODE_JUMP_FAILURE", X64_DECODE_JUMP_FAILURE;
  "X64_MAIN_REGION_RESULT_RUN", X64_MAIN_REGION_RESULT_RUN;
  "X64_MAIN_REGION_RETURN", X64_MAIN_REGION_RETURN;
  "BIT_OP_AND_SHIFT_MASK", BIT_OP_AND_SHIFT_MASK;
  "X64_BIT_OP_PAGE_MASK", X64_BIT_OP_PAGE_MASK;
  "X64_PAGE_EXACT", X64_PAGE_EXACT;
  "X64_PAGE_SUB_MOD", X64_PAGE_SUB_MOD;
  "X64_ALIGNED_MULTIPLE", X64_ALIGNED_MULTIPLE;
  "X64_LEN_HINT_TEXT", X64_LEN_HINT_TEXT;
  "X64_ELF_EMBEDDED_HINT_TEXT", X64_ELF_EMBEDDED_HINT_TEXT;
  "X64_HINT_SLICES", X64_HINT_SLICES;
  "X64_RANGE_CONDITION", X64_RANGE_CONDITION;
  "X64_DECODE_MOVE_LO", X64_DECODE_MOVE_LO;
  "X64_DECODE_MASK_LO", X64_DECODE_MASK_LO;
  "X64_DECODE_MOVE_HI", X64_DECODE_MOVE_HI;
  "X64_DECODE_MASK_HI", X64_DECODE_MASK_HI;
  "X64_DECODE_END_BACK", X64_DECODE_END_BACK;
  "X64_DECODE_DISTANCE", X64_DECODE_DISTANCE;
  "X64_EMPTY_SPAN_TARGET", X64_EMPTY_SPAN_TARGET;
  "X64_DECODE_EMPTY_SPAN", X64_DECODE_EMPTY_SPAN;
  "X64_DECODE_NUM_ADVICE_NONE", X64_DECODE_NUM_ADVICE_NONE;
  "X64_DECODE_EXTRA_ADVICE", X64_DECODE_EXTRA_ADVICE;
  "X64_ADVISE_CALL_TARGET", X64_ADVISE_CALL_TARGET;
  "X64_DECODE_ADVISE_CALL", X64_DECODE_ADVISE_CALL;
  "X64_ADVISE_RESUME_TARGET", X64_ADVISE_RESUME_TARGET;
  "X64_DECODE_ADVISE_RESUME", X64_DECODE_ADVISE_RESUME;
  "X64_SET_REG_SAME", X64_SET_REG_SAME;
  "X64_SET_FLAGS_SET_REG_SWAP", X64_SET_FLAGS_SET_REG_SWAP;
  "X64_SET_FLAGS_SAME", X64_SET_FLAGS_SAME;
  "X64_ADVISE_RANGE_BRANCH", X64_ADVISE_RANGE_BRANCH;
  "X64_ADVISE_POSITIVE_REQUEST", X64_ADVISE_POSITIVE_REQUEST;
  "X64_ADVISE_RESUME_STEP", X64_ADVISE_RESUME_STEP
];;

List.iter (fun (name, _) ->
  Printf.printf "[X64 NUMERIC MAIN REGION SETUP VERIFIED] %s\n%!" name)
  x64_numeric_main_region_setup_theorems;;
