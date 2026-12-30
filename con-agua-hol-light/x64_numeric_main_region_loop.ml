(* ========================================================================= *)
(* x64_numeric_main_region_loop.ml: Faithful HOL Light port of               *)
(* `X64MainLoop.v`, `X64MainLoopEntry.v`, `X64MainLoopChain.v`,              *)
(* `X64MainLoopRun.v`, `X64CallerBytes.v`, `X64CallerSelect.v`,              *)
(* `X64CallerArguments.v`, `X64MainRegionDispatch.v`, and                    *)
(* `X64MainRegionChain.v` over genuine fixed-width `word64`/`byte8` and the  *)
(* concrete label-free x86-64 byte machine (`x64_caller_step`).              *)
(*                                                                           *)
(* Proves the complete concrete `close` return -> region `mmap` -> region    *)
(* `mmap` return -> 180 `madvise` hint visits -> signed 32-bit mode test ->  *)
(* actual serial `CALL ca_start` (`x64_start_pc`) or Phase-A `CALL`          *)
(* (`1500476 + bias`) pipeline (`X64_MAIN_REGION_TO_CHECKER`).               *)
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

let step_eval_rl = X64_numeric_output_tagged.step_eval_t;;
let tail_decode_eval_rl = X64_numeric_output_tagged.tail_decode_eval_t;;
let extra_eval_rl = X64_numeric_output_tagged.extra_eval_t;;
let unsigned_le_conv_rl = X64_numeric_output_tagged.unsigned_le_conv_t;;
let el_num_conv_rl = X64_numeric_main_region_setup.el_num_conv_rs;;

let SUB_LE = prove
 (`!m n. m - n <= m`,
  REPEAT GEN_TAC THEN DISJ_CASES_TAC (SPECL [`m:num`; `n:num`] LE_CASES) THENL
   [SUBGOAL_THEN `m - n = 0` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[SUB_EQ_0]; REWRITE_TAC[LE_0]];
    MP_TAC (SPECL [`m:num`; `n:num`] SUB_ADD) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN (fun h -> CONV_TAC (RAND_CONV (REWR_CONV (GSYM h)))) THEN
    REWRITE_TAC[LE_ADD]]);;

let ADD_SUB_ASSOC = prove
 (`!a b c. c <= b ==> (a + b) - c = a + (b - c)`,
  REPEAT STRIP_TAC THEN MP_TAC (SPECL [`b:num`; `c:num`] SUB_ADD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN (fun h -> CONV_TAC (LAND_CONV (LAND_CONV (RAND_CONV (REWR_CONV (GSYM h)))))) THEN
  REWRITE_TAC[ADD_ASSOC; ADD_SUB]);;

let SUB_LT = prove
 (`!m n. 0 < m - n <=> n < m`,
  REWRITE_TAC[LT_NZ; SUB_EQ_0; NOT_LE]);;

let SUB_SUB = prove
 (`!m n p. (m - n) - p = m - (n + p)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; SUB_0; SUB]);;

(* ------------------------------------------------------------------------- *)
(* Part 1: `X64MainLoop.v` — 180-slot geometry, aligned spans, cursor steps  *)
(* ------------------------------------------------------------------------- *)
let x64_stride     = new_definition `x64_stride     : num = 34359738368`;;
let x64_word_start = new_definition `x64_word_start : num = 68719476736`;;
let x64_slot_count = new_definition `x64_slot_count : num = 180`;;
let x64_huge       = new_definition `x64_huge       : num = 2097152`;;

let x64_slot_start = new_definition
 `x64_slot_start (base:num) (i:num) : num = base + x64_word_start + x64_stride * i`;;

let x64_region_fits = new_definition
 `x64_region_fits (base:num) <=> base + x64_region_size <= WORD64_MOD`;;

let x64_loop_cursor = new_definition
 `x64_loop_cursor (base:num) (i:num) (d:x64_data) <=>
    x64_regs d R12 = W64 x64_stride /\
    x64_regs d RBX = W64 (x64_slot_start base i + 4194303) /\
    x64_regs d R13 = W64 (x64_slot_start base i + x64_stride) /\
    x64_regs d RBP = W64 (x64_slot_count - i)`;;

let x64_aligned_span = new_definition
 `x64_aligned_span (base:num) (i:num) (d:x64_data) <=>
    let a = x64_slot_start base i in
    a + x64_huge <= U64 (x64_advise_lo d) /\
    U64 (x64_advise_lo d) < a + 2 * x64_huge /\
    a + x64_stride - 2 * x64_huge < U64 (x64_advise_hi d) /\
    U64 (x64_advise_hi d) <= a + x64_stride - x64_huge /\
    U64 (x64_advise_lo d) MOD x64_huge = 0 /\
    U64 (x64_advise_hi d) MOD x64_huge = 0 /\
    U64 (x64_advise_lo d) < U64 (x64_advise_hi d) /\
    U64 (x64_advise_span d) = U64 (x64_advise_hi d) - U64 (x64_advise_lo d) /\
    base <= U64 (x64_advise_lo d) /\
    U64 (x64_advise_hi d) < base + x64_region_size`;;

let X64_SLOT_END_LT_REGION = prove
 (`!base i. i < x64_slot_count ==> x64_slot_start base i + x64_stride < base + x64_region_size`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_slot_count; x64_slot_start; x64_word_start; x64_stride; x64_region_size] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `i + 1 <= 180` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ADD1; LE_SUC_LT] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(base + 68719476736 + 34359738368 * i) + 34359738368 =
                base + (68719476736 + 34359738368 * (i + 1))` SUBST1_TAC THENL
   [REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_CLAUSES; ADD_ASSOC]; ALL_TAC] THEN
  REWRITE_TAC[LT_ADD_LCANCEL] THEN
  MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `68719476736 + 34359738368 * 180` THEN CONJ_TAC THENL
   [REWRITE_TAC[LE_ADD_LCANCEL; LE_MULT_LCANCEL] THEN DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    CONV_TAC NUM_REDUCE_CONV]);;

let X64_MAIN_LOOP_RANGES = prove
 (`!base i d.
     x64_region_fits base /\ i < x64_slot_count /\ x64_loop_cursor base i d ==>
     x64_aligned_span base i d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_region_fits; x64_loop_cursor] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
  ABBREV_TAC `a = x64_slot_start base i` THEN
  SUBGOAL_THEN `a + x64_stride < base + x64_region_size` ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN MATCH_MP_TAC X64_SLOT_END_LT_REGION THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `a + x64_stride < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `base + x64_region_size` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `base <= a` ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN REWRITE_TAC[x64_slot_start; GSYM ADD_ASSOC; LE_ADD]; ALL_TAC] THEN
  ABBREV_TAC `l = a + 4194303` THEN
  ABBREV_TAC `h = a + x64_stride` THEN
  SUBGOAL_THEN `l < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `h:num` THEN CONJ_TAC THENL
     [EXPAND_TAC "l" THEN EXPAND_TAC "h" THEN REWRITE_TAC[LT_ADD_LCANCEL; x64_stride] THEN
      CONV_TAC NUM_REDUCE_CONV;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(2097152 = 0)` ASSUME_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  MP_TAC (SPECL [`l:num`; `2097152`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC (SPECL [`h:num`; `2097152`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `2097152 * (l DIV 2097152) < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `l:num` THEN CONJ_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [ASSUME `l = l DIV 2097152 * 2097152 + l MOD 2097152`] THEN
      GEN_REWRITE_TAC LAND_CONV [MULT_SYM] THEN REWRITE_TAC[LE_ADD];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `U64 (x64_advise_lo d) = 2097152 * (l DIV 2097152)` ASSUME_TAC THENL
   [REWRITE_TAC[x64_advise_lo] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[X64_PAGE_EXACT; U64_W64; MOD_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `1 <= h DIV 2097152` ASSUME_TAC THENL
   [SUBGOAL_THEN `2097152 <= h` ASSUME_TAC THENL
     [EXPAND_TAC "h" THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `x64_stride` THEN CONJ_TAC THENL
       [REWRITE_TAC[x64_stride] THEN CONV_TAC NUM_REDUCE_CONV; REWRITE_TAC[LE_ADDR]];
      MP_TAC (SPECL [`2097152`; `h:num`; `1`] LE_RDIV_EQ) THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
      DISCH_THEN (fun h -> REWRITE_TAC[h] THEN FIRST_ASSUM ACCEPT_TAC)];
    ALL_TAC] THEN
  SUBGOAL_THEN `2097152 * (h DIV 2097152) = 2097152 * (h DIV 2097152 - 1) + 2097152` ASSUME_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM (MATCH_MP SUB_ADD (ASSUME `1 <= h DIV 2097152`))] THEN
    REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_CLAUSES] THEN REFL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `2097152 * (h DIV 2097152 - 1) < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `h:num` THEN CONJ_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2097152 * (h DIV 2097152)` THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[LE_ADD];
        GEN_REWRITE_TAC RAND_CONV [ASSUME `h = h DIV 2097152 * 2097152 + h MOD 2097152`] THEN
        GEN_REWRITE_TAC LAND_CONV [MULT_SYM] THEN REWRITE_TAC[LE_ADD]];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `U64 (x64_advise_hi d) = 2097152 * (h DIV 2097152 - 1)` ASSUME_TAC THENL
   [REWRITE_TAC[x64_advise_hi; x64_page_mask_w64] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[X64_PAGE_EXACT] THEN ASM_REWRITE_TAC[W64_ADD_W64; GSYM ADD_ASSOC] THEN
    SUBGOAL_THEN `2097152 + (WORD64_MOD - 2097152) = WORD64_MOD` SUBST1_TAC THENL
     [REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[U64_W64] THEN GEN_REWRITE_TAC LAND_CONV [GSYM MOD_ADD_MOD] THEN
      REWRITE_TAC[MOD_REFL; ADD_CLAUSES; MOD_MOD_REFL] THEN
      MATCH_MP_TAC MOD_LT THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  (* Derive the exact inequality bounds *)
  SUBGOAL_THEN `a + 2097152 <= 2097152 * (l DIV 2097152)` ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [GSYM (SPECL [`a + 2097152`; `2097152 * (l DIV 2097152)`; `l MOD 2097152`] LE_ADD_RCANCEL)] THEN
    SUBGOAL_THEN `2097152 * (l DIV 2097152) + l MOD 2097152 = a + 4194303` SUBST1_TAC THENL
     [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [MULT_SYM] THEN ASM_REWRITE_TAC[GSYM (ASSUME `l = l DIV 2097152 * 2097152 + l MOD 2097152`)];
      REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL] THEN
      SUBGOAL_THEN `4194303 = 2097152 + 2097151` SUBST1_TAC THENL
       [CONV_TAC NUM_REDUCE_CONV;
        REWRITE_TAC[LE_ADD_LCANCEL] THEN
        REWRITE_TAC[GSYM LT_SUC_LE] THEN
        SUBGOAL_THEN `SUC 2097151 = 2097152` SUBST1_TAC THENL
         [CONV_TAC NUM_REDUCE_CONV; FIRST_ASSUM ACCEPT_TAC]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `2097152 * (l DIV 2097152) < a + 4194304` ASSUME_TAC THENL
   [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `l:num` THEN CONJ_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [ASSUME `l = l DIV 2097152 * 2097152 + l MOD 2097152`] THEN
      GEN_REWRITE_TAC LAND_CONV [MULT_SYM] THEN REWRITE_TAC[LE_ADD];
      EXPAND_TAC "l" THEN REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN `a + (x64_stride - 4194304) < 2097152 * (h DIV 2097152 - 1)` ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [GSYM (SPECL [`a + (x64_stride - 4194304)`; `2097152 * (h DIV 2097152 - 1)`; `2097152 + h MOD 2097152`] LT_ADD_RCANCEL)] THEN
    SUBGOAL_THEN `2097152 * (h DIV 2097152 - 1) + 2097152 + h MOD 2097152 = a + x64_stride` SUBST1_TAC THENL
     [REWRITE_TAC[ADD_ASSOC] THEN
      SUBGOAL_THEN `2097152 * (h DIV 2097152 - 1) + 2097152 = 2097152 * (h DIV 2097152)` SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC;
        GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [MULT_SYM] THEN ASM_REWRITE_TAC[GSYM (ASSUME `h = h DIV 2097152 * 2097152 + h MOD 2097152`)]];
      REWRITE_TAC[GSYM ADD_ASSOC; LT_ADD_LCANCEL] THEN
      SUBGOAL_THEN `x64_stride = (x64_stride - 4194304) + (2097152 + 2097152)` (fun heq ->
        GEN_REWRITE_TAC RAND_CONV [heq]) THENL
       [REWRITE_TAC[x64_stride] THEN CONV_TAC NUM_REDUCE_CONV;
        REWRITE_TAC[LT_ADD_LCANCEL] THEN FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `2097152 * (h DIV 2097152 - 1) <= a + (x64_stride - 2097152)` ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [GSYM (SPECL [`2097152 * (h DIV 2097152 - 1)`; `a + (x64_stride - 2097152)`; `2097152`] LE_ADD_RCANCEL)] THEN
    SUBGOAL_THEN `2097152 * (h DIV 2097152 - 1) + 2097152 = 2097152 * (h DIV 2097152)` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(a + (x64_stride - 2097152)) + 2097152 = h` SUBST1_TAC THENL
     [EXPAND_TAC "h" THEN REWRITE_TAC[GSYM ADD_ASSOC; x64_stride] THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
      GEN_REWRITE_TAC RAND_CONV [ASSUME `h = h DIV 2097152 * 2097152 + h MOD 2097152`] THEN
      GEN_REWRITE_TAC LAND_CONV [MULT_SYM] THEN REWRITE_TAC[LE_ADD]];
    ALL_TAC] THEN
  SUBGOAL_THEN `U64 (x64_advise_lo d) < U64 (x64_advise_hi d)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `a + 4194304` THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `a + (x64_stride - 4194304)` THEN CONJ_TAC THENL
       [REWRITE_TAC[LE_ADD_LCANCEL; x64_stride] THEN CONV_TAC NUM_REDUCE_CONV;
        FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  REWRITE_TAC[x64_aligned_span; LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[x64_huge] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN SUBGOAL_THEN `2 * 2097152 = 4194304` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; FIRST_ASSUM ACCEPT_TAC];
    ASM_REWRITE_TAC[] THEN SUBGOAL_THEN `2 * 2097152 = 4194304` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    SUBGOAL_THEN `(a + x64_stride) - 4194304 = a + (x64_stride - 4194304)` SUBST1_TAC THENL
     [MATCH_MP_TAC ADD_SUB_ASSOC THEN REWRITE_TAC[x64_stride] THEN CONV_TAC NUM_REDUCE_CONV;
      FIRST_ASSUM ACCEPT_TAC];
    ASM_REWRITE_TAC[] THEN SUBGOAL_THEN `(a + x64_stride) - 2097152 = a + (x64_stride - 2097152)` SUBST1_TAC THENL
     [MATCH_MP_TAC ADD_SUB_ASSOC THEN REWRITE_TAC[x64_stride] THEN CONV_TAC NUM_REDUCE_CONV;
      FIRST_ASSUM ACCEPT_TAC];
    ASM_REWRITE_TAC[X64_ALIGNED_MULTIPLE];
    ASM_REWRITE_TAC[X64_ALIGNED_MULTIPLE];
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[x64_advise_span] THEN
    MP_TAC (SPECL [`x64_advise_hi d`; `x64_advise_lo d`] X64_SUB_CARRY_UNSIGNED) THEN
    SUBGOAL_THEN `~(U64 (x64_advise_hi d) < U64 (x64_advise_lo d))` ASSUME_TAC THENL
     [REWRITE_TAC[NOT_LT] THEN MATCH_MP_TAC LT_IMP_LE THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `a + 2097152` THEN CONJ_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `a:num` THEN ASM_REWRITE_TAC[LE_ADD];
      FIRST_ASSUM ACCEPT_TAC];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `a + x64_stride` THEN CONJ_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `a + (x64_stride - 2097152)` THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[LE_ADD_LCANCEL; SUB_LE]];
      ASM_REWRITE_TAC[]]]);;

let X64_LOOP_COUNTER = prove
 (`!base i d. i < x64_slot_count /\ x64_loop_cursor base i d ==>
              U64 (x64_regs d RBP) = x64_slot_count - i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_loop_cursor] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[U64_W64] THEN MATCH_MP_TAC MOD_LT THEN
  MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `x64_slot_count` THEN CONJ_TAC THENL
   [REWRITE_TAC[SUB_LE]; REWRITE_TAC[x64_slot_count; WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV]);;

let X64_LOOP_ADVANCE_CURSOR = prove
 (`!base i d. i < x64_slot_count /\ x64_loop_cursor base i d ==>
              x64_loop_cursor base (i + 1) (x64_loop_advanced d)`,
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC (MATCH_MP X64_LOOP_COUNTER (CONJ (ASSUME `i < x64_slot_count`) (ASSUME `x64_loop_cursor base i d`))) THEN
  DISCH_TAC THEN
  MP_TAC (REWRITE_RULE[x64_loop_cursor] (ASSUME `x64_loop_cursor base i d`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[x64_loop_cursor; x64_loop_advanced; x64_loop_pointers; x64_decremented;
              x64_advance_reg; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[x64_set_reg; x64_set_flags; x64_regs; put_reg; distinctness "reg16"] THEN
  ASM_REWRITE_TAC[W64_ADD_W64] THEN REPEAT CONJ_TAC THENL
   [AP_TERM_TAC THEN REWRITE_TAC[x64_slot_start; LEFT_ADD_DISTRIB; MULT_CLAUSES] THEN
    W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
    AP_TERM_TAC THEN REWRITE_TAC[x64_slot_start; LEFT_ADD_DISTRIB; MULT_CLAUSES] THEN
    W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
    REWRITE_TAC[w64_sub; W64_EQ_IFF; U64_W64] THEN ASM_REWRITE_TAC[U64_W64] THEN
    SUBGOAL_THEN `1 MOD WORD64_MOD = 1` SUBST1_TAC THENL
     [REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    REWRITE_TAC[MOD_ADD_MOD_L] THEN
    SUBGOAL_THEN `1 <= x64_slot_count - i` ASSUME_TAC THENL
     [REWRITE_TAC[ONE; LE_SUC_LT; SUB_LT] THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `x64_slot_count - i + (WORD64_MOD - 1) = (x64_slot_count - (i + 1)) + WORD64_MOD` SUBST1_TAC THENL
     [SUBGOAL_THEN `x64_slot_count - i = (x64_slot_count - (i + 1)) + 1` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM SUB_SUB] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUB_ADD THEN
        FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[GSYM ADD_ASSOC] THEN AP_TERM_TAC THEN
        REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV];
      GEN_REWRITE_TAC LAND_CONV [GSYM MOD_ADD_MOD] THEN REWRITE_TAC[MOD_REFL; ADD_CLAUSES; MOD_MOD_REFL]]]);;

let x64_loop_next_pc = new_definition
 `x64_loop_next_pc (i:num) : num = if i + 1 = x64_slot_count then 1498871 else 1498827`;;

let X64_MAIN_LOOP_STEP_COUNTER = prove
 (`!bias base i d Q.
     i < x64_slot_count /\
     x64_loop_cursor base i d /\
     x64_advance_at (x64_dmem d) bias /\
     (x64_loop_cursor base (i + 1) (x64_loop_advanced d) ==>
      Q (MK_x64_state (x64_loop_advanced d) (W64 (x64_loop_next_pc i + bias)))) ==>
     x64_terminates x64_caller_step Q (MK_x64_state d (W64 (1498816 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (MATCH_MP X64_LOOP_ADVANCE_CURSOR (CONJ (ASSUME `i < x64_slot_count`) (ASSUME `x64_loop_cursor base i d`))) THEN
  DISCH_TAC THEN
  MP_TAC (MATCH_MP X64_LOOP_COUNTER (CONJ (ASSUME `i < x64_slot_count`) (ASSUME `x64_loop_cursor base i d`))) THEN
  DISCH_TAC THEN
  MATCH_MP_TAC X64_CALLER_TERMINATES_LIFT_LOOP THEN
  MATCH_MP_TAC X64_MAIN_ADVANCE_UPDATE THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(U64 (x64_regs d RBP) = 1) <=> (i + 1 = x64_slot_count)` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN EQ_TAC THENL
     [DISCH_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM (MATCH_MP SUB_ADD (MATCH_MP LT_IMP_LE (ASSUME `i < x64_slot_count`)))] THEN
      ASM_REWRITE_TAC[ADD_SYM];
      DISCH_THEN (SUBST1_TAC o SYM) THEN ONCE_REWRITE_TAC[ADD_SYM] THEN REWRITE_TAC[ADD_SUB]];
    REWRITE_TAC[GSYM x64_loop_next_pc] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* Single-slot request (`X64MainLoop.request`, 9 steps: `1498827 + bias -> 2633440 + bias`) *)
let X64_MAIN_LOOP_REQUEST = prove
 (`!bias base i d Q.
     x64_region_fits base /\
     i < x64_slot_count /\
     x64_loop_cursor base i d /\
     x64_hint_at (x64_dmem d) bias /\
     (?v. x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME v) /\
     (let out = x64_call_state (x64_advise_hint_args d) (W64 (1498869 + bias)) in
      x64_aligned_span base i out /\
      x64_loop_cursor base i out /\
      x64_regs out RDI = x64_advise_lo out /\
      x64_regs out RSI = x64_advise_span out /\
      x64_regs out RDX = W64 14 /\
      x64_regs out RSP = x64_call_sp d /\
      x64_regs out R14 = x64_regs d R14 /\
      x64_regs out R15 = x64_regs d R15 /\
      x64_load 8 (x64_dmem out) (x64_regs out RSP) = SOME (U64 (W64 (1498869 + bias))) /\
      x64_dmem out = x64_store 8 (x64_dmem d) (x64_call_sp d) (U64 (W64 (1498869 + bias))) ==>
      Q (MK_x64_state out (W64 (2633440 + bias)))) ==>
     x64_terminates x64_caller_step Q (MK_x64_state d (W64 (1498827 + bias)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (MATCH_MP X64_MAIN_LOOP_RANGES
    (CONJ (ASSUME `x64_region_fits base`)
      (CONJ (ASSUME `i < x64_slot_count`) (ASSUME `x64_loop_cursor base i d`)))) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `U64 (x64_advise_lo d) < U64 (x64_advise_hi d)` ASSUME_TAC THENL
   [MP_TAC (REWRITE_RULE[x64_aligned_span; LET_DEF; LET_END_DEF] (ASSUME `x64_aligned_span base i d`)) THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC X64_ADVISE_POSITIVE_REQUEST THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    ABBREV_TAC `out = x64_call_state (x64_advise_hint_args d) (W64 (1498869 + bias))` THEN
    SUBGOAL_THEN `x64_regs out RBX = x64_regs d RBX /\ x64_regs out R12 = x64_regs d R12 /\
                  x64_regs out R13 = x64_regs d R13 /\ x64_regs out R14 = x64_regs d R14 /\
                  x64_regs out R15 = x64_regs d R15 /\ x64_regs out RBP = x64_regs d RBP`
      (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
     [EXPAND_TAC "out" THEN
      REWRITE_TAC[X64_REGS_CALL_STATE; distinctness "reg16"; x64_advise_hint_args;
                  x64_advise_range_data; LET_DEF; LET_END_DEF] THEN
      CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
      REWRITE_TAC[x64_set_reg; x64_set_flags; x64_regs; put_reg; distinctness "reg16"];
      ALL_TAC] THEN
    SUBGOAL_THEN `x64_advise_lo out = x64_advise_lo d /\ x64_advise_hi out = x64_advise_hi d /\
                  x64_advise_span out = x64_advise_span d`
      (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
     [ASM_REWRITE_TAC[x64_advise_lo; x64_advise_hi; x64_advise_span]; ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THENL
     [UNDISCH_TAC `x64_aligned_span base i d` THEN
      REWRITE_TAC[x64_aligned_span; LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC;
      UNDISCH_TAC `x64_loop_cursor base i d` THEN ASM_REWRITE_TAC[x64_loop_cursor] THEN DISCH_THEN ACCEPT_TAC;
      EXPAND_TAC "out" THEN
      REWRITE_TAC[x64_call_state; x64_advise_hint_args; x64_advise_range_data; x64_call_sp;
                  LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
      REWRITE_TAC[x64_set_mem; x64_set_reg; x64_set_flags; x64_dmem; x64_regs;
                  put_reg; distinctness "reg16"]]]);;

(* 5-step return PC -> loop increment -> nextPC (`X64MainLoop.resume_counter`) *)
let X64_MAIN_LOOP_RESUME_COUNTER = prove
 (`!bias base i d Q.
     i < x64_slot_count /\
     x64_loop_cursor base i d /\
     x64_hint_at (x64_dmem d) bias /\
     x64_advance_at (x64_dmem d) bias /\
     (x64_loop_cursor base (i + 1) (x64_loop_advanced d) ==>
      Q (MK_x64_state (x64_loop_advanced d) (W64 (x64_loop_next_pc i + bias)))) ==>
     x64_terminates x64_caller_step Q (MK_x64_state d (W64 (1498869 + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC X64_TERMINATES_IDEM THEN
  MATCH_MP_TAC X64_ADVISE_RESUME_STEP THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC X64_MAIN_LOOP_STEP_COUNTER THEN
  EXISTS_TAC `base:num` THEN EXISTS_TAC `i:num` THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Part 2: `X64MainLoopEntry.v` — 14-step entry `1498752 -> 1498827`         *)
(* ------------------------------------------------------------------------- *)
let x64_lea_count    = new_definition `x64_lea_count    : byte8 list = MAP B8 [72; 141; 5; 95; 235; 255; 255]`;;
let x64_load_count   = new_definition `x64_load_count   : byte8 list = MAP B8 [72; 139; 40]`;;
let x64_test_count   = new_definition `x64_test_count   : byte8 list = MAP B8 [72; 133; 237]`;;
let x64_skip_slots   = new_definition `x64_skip_slots   : byte8 list = MAP B8 [116; 104]`;;
let x64_lea_offset   = new_definition `x64_lea_offset   : byte8 list = MAP B8 [72; 141; 5; 56; 235; 255; 255]`;;
let x64_load_offset  = new_definition `x64_load_offset  : byte8 list = MAP B8 [72; 139; 0]`;;
let x64_lea_stride   = new_definition `x64_lea_stride   : byte8 list = MAP B8 [72; 141; 13; 38; 235; 255; 255]`;;
let x64_load_stride  = new_definition `x64_load_stride  : byte8 list = MAP B8 [76; 139; 33]`;;
let x64_combine_high = new_definition `x64_combine_high : byte8 list = MAP B8 [78; 141; 44; 32]`;;
let x64_read_region  = new_definition `x64_read_region  : byte8 list = MAP B8 [72; 139; 12; 36]`;;
let x64_add_region   = new_definition `x64_add_region   : byte8 list = MAP B8 [73; 1; 205]`;;
let x64_combine_low  = new_definition `x64_combine_low  : byte8 list = MAP B8 [72; 141; 28; 8]`;;
let x64_pad_low      = new_definition `x64_pad_low      : byte8 list = MAP B8 [72; 129; 195; 255; 255; 63; 0]`;;
let x64_enter_hint   = new_definition `x64_enter_hint   : byte8 list = MAP B8 [235; 16]`;;

let x64_entry_text = new_definition
 `x64_entry_text : byte8 list =
    APPEND x64_lea_count (APPEND x64_load_count (APPEND x64_test_count (APPEND x64_skip_slots
      (APPEND x64_lea_offset (APPEND x64_load_offset (APPEND x64_lea_stride (APPEND x64_load_stride
        (APPEND x64_combine_high (APPEND x64_read_region (APPEND x64_add_region
          (APPEND x64_combine_low (APPEND x64_pad_low x64_enter_hint))))))))))))`;;

let x64_entry_at = new_definition
 `x64_entry_at (m:word64->byte8 option) (bias:num) <=>
    x64_bytes_at m (W64 (1498752 + bias)) x64_entry_text`;;

let x64_entry_file = new_definition
 `x64_entry_file (f:elf_file) <=>
    elf_file_at f 1494656 x64_entry_text /\
    elf_file_at f 1493478 (x64_saved_word (W64 180)) /\
    elf_file_at f 1493454 (x64_saved_word (W64 68719476736)) /\
    elf_file_at f 1493446 (x64_saved_word (W64 34359738368))`;;

let x64_entry_loaded = new_definition
 `x64_entry_loaded (m:word64->byte8 option) (bias:num) <=>
    x64_entry_at m bias /\
    x64_load 8 m (W64 (1493478 + bias)) = SOME (U64 (W64 180)) /\
    x64_load 8 m (W64 (1493454 + bias)) = SOME (U64 (W64 68719476736)) /\
    x64_load 8 m (W64 (1493446 + bias)) = SOME (U64 (W64 34359738368))`;;

let X64_LEN_ENTRY_TEXT = prove
 (`LENGTH x64_entry_text = 59`,
  REWRITE_TAC[x64_entry_text; x64_lea_count; x64_load_count; x64_test_count; x64_skip_slots;
              x64_lea_offset; x64_load_offset; x64_lea_stride; x64_load_stride;
              x64_combine_high; x64_read_region; x64_add_region; x64_combine_low;
              x64_pad_low; x64_enter_hint; LENGTH_APPEND; LENGTH_MAP; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X64_ELF_EMBEDDED_ENTRY_FILE = prove
 (`!f bias value old.
     x64_entry_file f /\ 2642696 + bias < WORD64_MOD ==>
     x64_entry_loaded (elf_install_image f bias elf_checker_relocations value old) bias`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_entry_file; x64_entry_loaded; x64_entry_at] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `W64 (1498752 + bias) = W64 ((1494656 + 4096) + bias)` SUBST1_TAC THENL
     [AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
      MATCH_MP_TAC X64_ELF_EMBEDDED_EXEC_SLICE THEN
      ASM_REWRITE_TAC[X64_LEN_ENTRY_TEXT] THEN CONV_TAC NUM_REDUCE_CONV];
    MATCH_MP_TAC X64_ELF_EMBEDDED_RO_WORD THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC X64_ELF_EMBEDDED_RO_WORD THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC X64_ELF_EMBEDDED_RO_WORD THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV]);;

let X64_ENTRY_SLICES = prove
 (`!m bias.
     x64_entry_at m bias ==>
     x64_bytes_at m (W64 (1498752 + bias)) x64_lea_count /\
     x64_bytes_at m (W64 (1498759 + bias)) x64_load_count /\
     x64_bytes_at m (W64 (1498762 + bias)) x64_test_count /\
     x64_bytes_at m (W64 (1498765 + bias)) x64_skip_slots /\
     x64_bytes_at m (W64 (1498767 + bias)) x64_lea_offset /\
     x64_bytes_at m (W64 (1498774 + bias)) x64_load_offset /\
     x64_bytes_at m (W64 (1498777 + bias)) x64_lea_stride /\
     x64_bytes_at m (W64 (1498784 + bias)) x64_load_stride /\
     x64_bytes_at m (W64 (1498787 + bias)) x64_combine_high /\
     x64_bytes_at m (W64 (1498791 + bias)) x64_read_region /\
     x64_bytes_at m (W64 (1498795 + bias)) x64_add_region /\
     x64_bytes_at m (W64 (1498798 + bias)) x64_combine_low /\
     x64_bytes_at m (W64 (1498802 + bias)) x64_pad_low /\
     x64_bytes_at m (W64 (1498809 + bias)) x64_enter_hint`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_entry_at; x64_entry_text; X64_BYTES_AT_APPEND; X64_W64_SITE_OFFSET] THEN
  REWRITE_TAC[x64_lea_count; x64_load_count; x64_test_count; x64_skip_slots;
              x64_lea_offset; x64_load_offset; x64_lea_stride; x64_load_stride;
              x64_combine_high; x64_read_region; x64_add_region; x64_combine_low;
              x64_pad_low; x64_enter_hint; LENGTH_MAP; LENGTH] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  DISCH_THEN (fun h -> ACCEPT_TAC h));;

(* Decode lemmas for all 14 instructions in `x64_entry_text` *)
let X64_DECODE_NUM_LEA_COUNT_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_lea_count tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_lea_count] THEN tail_decode_eval_rl);;
let X64_DECODE_EXTRA_LEA_COUNT = prove
 (`!tail. x64_decode_extra (APPEND x64_lea_count tail) = SOME (XLeaRip RAX (W64 (WORD64_MOD - 5281)), 7)`,
  GEN_TAC THEN REWRITE_TAC[x64_lea_count; WORD64_MOD] THEN extra_eval_rl);;
let X64_DECODE_LOAD_COUNT = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_load_count tail) =
            SOME (XMov64 (XReg RBP) (XRM (XMem (MK_addr RAX NONE (W64 0)))), 3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_load_count] THEN tail_decode_eval_rl);;
let X64_DECODE_NUM_TEST_COUNT_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_test_count tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_test_count] THEN tail_decode_eval_rl);;
let X64_DECODE_EXTRA_TEST_COUNT = prove
 (`!tail. x64_decode_extra (APPEND x64_test_count tail) = SOME (XTestSelf RBP, 3)`,
  GEN_TAC THEN REWRITE_TAC[x64_test_count] THEN extra_eval_rl);;
let X64_SKIP_SLOTS_TARGET = prove
 (`!p tail. x64_numeric_target p (APPEND x64_skip_slots tail) = w64_add (w64_offset p 2) (W64 104)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_target; x64_skip_slots; MAP; APPEND] THEN
  step_eval_rl [x64_displacement_target; x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rl) THEN
  step_eval_rl []);;
let X64_DECODE_SKIP_SLOTS = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_skip_slots tail) = SOME (XJumpIf CE [], 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_skip_slots; MAP; APPEND] THEN
  step_eval_rl [x64_decode_at; x64_relative_cond; x64_decode_cond; x64_relative;
                x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv_rl) THEN REWRITE_TAC[] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rl) THEN
  step_eval_rl [] THEN
  SUBGOAL_THEN `x64_numeric_target p (CONS (B8 116) (CONS (B8 104) tail)) = w64_add (w64_offset p 2) (W64 104)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_skip_slots; MAP; APPEND] (SPECL [`p:word64`; `tail:byte8 list`] X64_SKIP_SLOTS_TARGET));
    REWRITE_TAC[]]);;
let X64_DECODE_NUM_LEA_OFFSET_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_lea_offset tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_lea_offset] THEN tail_decode_eval_rl);;
let X64_DECODE_EXTRA_LEA_OFFSET = prove
 (`!tail. x64_decode_extra (APPEND x64_lea_offset tail) = SOME (XLeaRip RAX (W64 (WORD64_MOD - 5320)), 7)`,
  GEN_TAC THEN REWRITE_TAC[x64_lea_offset; WORD64_MOD] THEN extra_eval_rl);;
let X64_DECODE_LOAD_OFFSET = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_load_offset tail) =
            SOME (XMov64 (XReg RAX) (XRM (XMem (MK_addr RAX NONE (W64 0)))), 3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_load_offset] THEN tail_decode_eval_rl);;
let X64_DECODE_NUM_LEA_STRIDE_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_lea_stride tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_lea_stride] THEN tail_decode_eval_rl);;
let X64_DECODE_EXTRA_LEA_STRIDE = prove
 (`!tail. x64_decode_extra (APPEND x64_lea_stride tail) = SOME (XLeaRip RCX (W64 (WORD64_MOD - 5338)), 7)`,
  GEN_TAC THEN REWRITE_TAC[x64_lea_stride; WORD64_MOD] THEN extra_eval_rl);;
let X64_DECODE_LOAD_STRIDE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_load_stride tail) =
            SOME (XMov64 (XReg R12) (XRM (XMem (MK_addr RCX NONE (W64 0)))), 3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_load_stride] THEN tail_decode_eval_rl);;
let X64_DECODE_COMBINE_HIGH = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_combine_high tail) =
            SOME (XLea R13 (MK_addr RAX (SOME (R12, Sc1)) (W64 0)), 4)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_combine_high] THEN tail_decode_eval_rl);;
let X64_DECODE_READ_REGION = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_read_region tail) =
            SOME (XMov64 (XReg RCX) (XRM (XMem (MK_addr RSP NONE (W64 0)))), 4)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_read_region] THEN tail_decode_eval_rl);;
let X64_DECODE_ADD_REGION = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_add_region tail) =
            SOME (XBin XAdd (XReg R13) (XRM (XReg RCX)), 3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_add_region] THEN tail_decode_eval_rl);;
let X64_DECODE_COMBINE_LOW = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_combine_low tail) =
            SOME (XLea RBX (MK_addr RAX (SOME (RCX, Sc1)) (W64 0)), 4)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_combine_low] THEN tail_decode_eval_rl);;
let X64_DECODE_PAD_LOW = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_pad_low tail) =
            SOME (XBin XAdd (XReg RBX) (XImm (W64 4194303)), 7)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_pad_low] THEN tail_decode_eval_rl);;
let X64_ENTER_HINT_TARGET = prove
 (`!p tail. x64_numeric_target p (APPEND x64_enter_hint tail) = w64_add (w64_offset p 2) (W64 16)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_target; x64_enter_hint; MAP; APPEND] THEN
  step_eval_rl [x64_displacement_target; x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rl) THEN
  step_eval_rl []);;
let X64_DECODE_ENTER_HINT = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_enter_hint tail) = SOME (XJump [], 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_enter_hint; MAP; APPEND] THEN
  step_eval_rl [x64_decode_at; x64_relative; x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rl) THEN
  step_eval_rl [] THEN
  SUBGOAL_THEN `x64_numeric_target p (CONS (B8 235) (CONS (B8 16) tail)) = w64_add (w64_offset p 2) (W64 16)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_enter_hint; MAP; APPEND] (SPECL [`p:word64`; `tail:byte8 list`] X64_ENTER_HINT_TARGET));
    REWRITE_TAC[]]);;

(* Deterministic 14-step entry state (`padLow` overwrites all earlier flags) *)
let x64_loop_first_data = new_definition
 `x64_loop_first_data (d:x64_data) (region:word64) : x64_data =
    let a = x64_set_reg (x64_set_reg (x64_set_reg d RBP (W64 x64_slot_count)) RAX (W64 x64_word_start)) R12 (W64 x64_stride) in
    let b = x64_set_reg (x64_set_reg a RCX region) R13 (w64_add (w64_add (W64 x64_word_start) (W64 x64_stride)) region) in
    let low0 = w64_add (W64 x64_word_start) region in
    let low1 = w64_add low0 (W64 4194303) in
    x64_set_flags (x64_set_reg b RBX low1) (x64_add_flags (W64 4194303) low0 low1)`;;

let X64_SET_REG_SWAP = prove
 (`!d r1 r2 v1 v2. ~(r1 = r2) ==>
     x64_set_reg (x64_set_reg d r1 v1) r2 v2 = x64_set_reg (x64_set_reg d r2 v2) r1 v1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x64_set_reg; x64_regs; x64_stat; x64_dmem] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; put_reg] THEN X_GEN_TAC `q:reg16` THEN
  DISJ_CASES_TAC (SPEC `q:reg16 = r2` EXCLUDED_MIDDLE) THEN
  DISJ_CASES_TAC (SPEC `q:reg16 = r1` EXCLUDED_MIDDLE) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(r1:reg16 = r2)` THEN
  ASM_REWRITE_TAC[]);;

let X64_LOOP_FIRST_CURSOR = prove
 (`!d base. x64_loop_cursor base 0 (x64_loop_first_data d (W64 base))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_loop_cursor; x64_loop_first_data; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[x64_set_flags; x64_set_reg; x64_regs; put_reg; distinctness "reg16";
              W64_ADD_W64; x64_slot_start; MULT_CLAUSES; ADD_CLAUSES; SUB_0] THEN
  REPEAT CONJ_TAC THEN AP_TERM_TAC THEN W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w)));;

(* Helper for `w64_add (W64 (a + bias)) (W64 (WORD64_MOD - disp)) = W64 (tgt + bias)` *)
let X64_REL_SUB_SITE = prove
 (`!a disp tgt bias.
     tgt + disp = a /\ disp <= WORD64_MOD ==>
     w64_add (W64 (a + bias)) (W64 (WORD64_MOD - disp)) = W64 (tgt + bias)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `a + bias = (tgt + bias) + disp` SUBST1_TAC THENL
   [SUBST1_TAC (SYM (ASSUME `tgt + disp = a`)) THEN W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
    REWRITE_TAC[W64_ADD_W64; GSYM ADD_ASSOC] THEN
    SUBGOAL_THEN `disp + (WORD64_MOD - disp) = WORD64_MOD` SUBST1_TAC THENL
     [ONCE_REWRITE_TAC[ADD_SYM] THEN MATCH_MP_TAC SUB_ADD THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[W64_EQ_IFF; U64_W64; ADD_ASSOC] THEN GEN_REWRITE_TAC LAND_CONV [GSYM MOD_ADD_MOD] THEN REWRITE_TAC[MOD_REFL; ADD_CLAUSES; MOD_MOD_REFL]]]);;

(* 14-step concrete loop entry (`X64MainLoopEntry.enter`: `1498752 + bias -> 1498827 + bias`) *)
let X64_MAIN_LOOP_ENTER = prove
 (`!bias d base Q.
     x64_entry_loaded (x64_dmem d) bias /\
     x64_slot d 0 (W64 base) /\
     (let out = x64_loop_first_data d (W64 base) in
      x64_loop_cursor base 0 out /\
      x64_dmem out = x64_dmem d /\
      x64_regs out RSP = x64_regs d RSP /\
      x64_regs out R14 = x64_regs d R14 /\
      x64_regs out R15 = x64_regs d R15 ==>
      Q (MK_x64_state out (W64 (1498827 + bias)))) ==>
     x64_terminates x64_caller_step Q (MK_x64_state d (W64 (1498752 + bias)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_entry_loaded; x64_slot; W64_OFFSET_0; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  DISCH_THEN (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MP_TAC (MATCH_MP X64_ENTRY_SLICES (ASSUME `x64_entry_at (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC X64_CALLER_TERMINATES_LIFT_OUTPUT THEN
  (* Step 1: lea rax, [rip - 5281] -> 1493478 + bias *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  SUBGOAL_THEN `?r1. x64_current_bytes (x64_dmem d) (W64 (1498752 + bias)) 15 = APPEND x64_lea_count r1`
    (X_CHOOSE_THEN `r1:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[x64_lea_count; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_LEA_COUNT_NONE; X64_DECODE_EXTRA_LEA_COUNT;
                  x64_run_extra_all; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `w64_add (W64 (1498759 + bias)) (W64 (WORD64_MOD - 5281)) = W64 (1493478 + bias)` SUBST1_TAC THENL
   [MATCH_MP_TAC X64_REL_SUB_SITE THEN REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  ABBREV_TAC `s1 = x64_set_reg d RAX (W64 (1493478 + bias))` THEN
  (* Step 2: mov rbp, [rax] -> W64 180 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r2. x64_current_bytes (x64_dmem s1) (W64 (1498759 + bias)) 15 = APPEND x64_load_count r2`
    (X_CHOOSE_THEN `r2:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "s1" THEN REWRITE_TAC[x64_set_reg; x64_dmem] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_load_count; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_LOAD_COUNT; x64_interp_all; x64_read_op_all; x64_read_rm_all;
                  x64_read_mem_all; x64_eval_addr; X64_WRITE_REG64; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `x64_dmem s1 = x64_dmem d /\ x64_regs s1 RAX = W64 (1493478 + bias)` (CONJUNCTS_THEN SUBST1_TAC) THENL
   [EXPAND_TAC "s1" THEN REWRITE_TAC[x64_set_reg; x64_dmem; X64_REGS_SET_REG]; ALL_TAC] THEN
  SUBGOAL_THEN `W64 (U64 (W64 (1493478 + bias)) + U64 (W64 0) + 0) = W64 (1493478 + bias)` SUBST1_TAC THENL
   [REWRITE_TAC[W64_EQ_IFF; U64_W64; MOD_0; ADD_CLAUSES; MOD_MOD_REFL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[W64_U64] THEN
  ABBREV_TAC `s2 = x64_set_reg s1 RBP (W64 180)` THEN
  (* Step 3: test rbp, rbp *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  SUBGOAL_THEN `?r3. x64_current_bytes (x64_dmem s2) (W64 (1498762 + bias)) 15 = APPEND x64_test_count r3`
    (X_CHOOSE_THEN `r3:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "s2" THEN EXPAND_TAC "s1" THEN REWRITE_TAC[x64_set_reg; x64_dmem] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_test_count; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_TEST_COUNT_NONE; X64_DECODE_EXTRA_TEST_COUNT;
                  x64_run_extra_all; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  X_GEN_TAC `af:bool` THEN
  ABBREV_TAC `s3 = x64_set_flags s2 (x64_flags_from_result (x64_regs s2 RBP) F af F)` THEN
  (* Step 4: je +104 (not taken since 180 <> 0) *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r4. x64_current_bytes (x64_dmem s3) (W64 (1498765 + bias)) 15 = APPEND x64_skip_slots r4`
    (X_CHOOSE_THEN `r4:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "s3" THEN EXPAND_TAC "s2" THEN EXPAND_TAC "s1" THEN
      REWRITE_TAC[x64_set_flags; x64_set_reg; x64_dmem] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_skip_slots; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_SKIP_SLOTS; X64_SKIP_SLOTS_TARGET; x64_interp_all; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `x64_test_cond CE (x64_stat s3) <=> F` (fun h -> REWRITE_TAC[h]) THENL
   [EXPAND_TAC "s3" THEN EXPAND_TAC "s2" THEN
    REWRITE_TAC[x64_test_cond; x64_stat; x64_set_flags; x64_flags_from_result; fl_zf;
                X64_REGS_SET_REG; U64_W64; WORD64_MOD] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  (* Step 5: lea rax, [rip - 5320] -> 1493454 + bias *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  SUBGOAL_THEN `?r5. x64_current_bytes (x64_dmem s3) (W64 (1498767 + bias)) 15 = APPEND x64_lea_offset r5`
    (X_CHOOSE_THEN `r5:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "s3" THEN EXPAND_TAC "s2" THEN EXPAND_TAC "s1" THEN
      REWRITE_TAC[x64_set_flags; x64_set_reg; x64_dmem] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_lea_offset; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_LEA_OFFSET_NONE; X64_DECODE_EXTRA_LEA_OFFSET;
                  x64_run_extra_all; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `w64_add (W64 (1498774 + bias)) (W64 (WORD64_MOD - 5320)) = W64 (1493454 + bias)` SUBST1_TAC THENL
   [MATCH_MP_TAC X64_REL_SUB_SITE THEN REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  ABBREV_TAC `s5 = x64_set_reg s3 RAX (W64 (1493454 + bias))` THEN
  (* Step 6: mov rax, [rax] -> W64 68719476736 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r6. x64_current_bytes (x64_dmem s5) (W64 (1498774 + bias)) 15 = APPEND x64_load_offset r6`
    (X_CHOOSE_THEN `r6:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "s5" THEN EXPAND_TAC "s3" THEN EXPAND_TAC "s2" THEN EXPAND_TAC "s1" THEN
      REWRITE_TAC[x64_set_flags; x64_set_reg; x64_dmem] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_load_offset; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_LOAD_OFFSET; x64_interp_all; x64_read_op_all; x64_read_rm_all;
                  x64_read_mem_all; x64_eval_addr; X64_WRITE_REG64; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `x64_dmem s5 = x64_dmem d /\ x64_regs s5 RAX = W64 (1493454 + bias)` (CONJUNCTS_THEN SUBST1_TAC) THENL
   [EXPAND_TAC "s5" THEN EXPAND_TAC "s3" THEN EXPAND_TAC "s2" THEN EXPAND_TAC "s1" THEN
    REWRITE_TAC[x64_set_flags; x64_set_reg; x64_dmem; X64_REGS_SET_REG]; ALL_TAC] THEN
  SUBGOAL_THEN `W64 (U64 (W64 (1493454 + bias)) + U64 (W64 0) + 0) = W64 (1493454 + bias)` SUBST1_TAC THENL
   [REWRITE_TAC[W64_EQ_IFF; U64_W64; MOD_0; ADD_CLAUSES; MOD_MOD_REFL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[W64_U64] THEN
  ABBREV_TAC `s6 = x64_set_reg s5 RAX (W64 68719476736)` THEN
  (* Step 7: lea rcx, [rip - 5338] -> 1493446 + bias *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  SUBGOAL_THEN `?r7. x64_current_bytes (x64_dmem s6) (W64 (1498777 + bias)) 15 = APPEND x64_lea_stride r7`
    (X_CHOOSE_THEN `r7:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "s6" THEN EXPAND_TAC "s5" THEN EXPAND_TAC "s3" THEN EXPAND_TAC "s2" THEN EXPAND_TAC "s1" THEN
      REWRITE_TAC[x64_set_flags; x64_set_reg; x64_dmem] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_lea_stride; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_LEA_STRIDE_NONE; X64_DECODE_EXTRA_LEA_STRIDE;
                  x64_run_extra_all; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `w64_add (W64 (1498784 + bias)) (W64 (WORD64_MOD - 5338)) = W64 (1493446 + bias)` SUBST1_TAC THENL
   [MATCH_MP_TAC X64_REL_SUB_SITE THEN REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  ABBREV_TAC `s7 = x64_set_reg s6 RCX (W64 (1493446 + bias))` THEN
  (* Step 8: mov r12, [rcx] -> W64 34359738368 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r8. x64_current_bytes (x64_dmem s7) (W64 (1498784 + bias)) 15 = APPEND x64_load_stride r8`
    (X_CHOOSE_THEN `r8:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "s7" THEN EXPAND_TAC "s6" THEN EXPAND_TAC "s5" THEN EXPAND_TAC "s3" THEN
      EXPAND_TAC "s2" THEN EXPAND_TAC "s1" THEN
      REWRITE_TAC[x64_set_flags; x64_set_reg; x64_dmem] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_load_stride; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_LOAD_STRIDE; x64_interp_all; x64_read_op_all; x64_read_rm_all;
                  x64_read_mem_all; x64_eval_addr; X64_WRITE_REG64; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `x64_dmem s7 = x64_dmem d /\ x64_regs s7 RCX = W64 (1493446 + bias)` (CONJUNCTS_THEN SUBST1_TAC) THENL
   [EXPAND_TAC "s7" THEN EXPAND_TAC "s6" THEN EXPAND_TAC "s5" THEN EXPAND_TAC "s3" THEN
    EXPAND_TAC "s2" THEN EXPAND_TAC "s1" THEN
    REWRITE_TAC[x64_set_flags; x64_set_reg; x64_dmem; X64_REGS_SET_REG]; ALL_TAC] THEN
  SUBGOAL_THEN `W64 (U64 (W64 (1493446 + bias)) + U64 (W64 0) + 0) = W64 (1493446 + bias)` SUBST1_TAC THENL
   [REWRITE_TAC[W64_EQ_IFF; U64_W64; MOD_0; ADD_CLAUSES; MOD_MOD_REFL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[W64_U64] THEN
  ABBREV_TAC `s8 = x64_set_reg s7 R12 (W64 34359738368)` THEN
  (* Step 9: lea r13, [rax + r12*1] *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r9. x64_current_bytes (x64_dmem s8) (W64 (1498787 + bias)) 15 = APPEND x64_combine_high r9`
    (X_CHOOSE_THEN `r9:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "s8" THEN EXPAND_TAC "s7" THEN EXPAND_TAC "s6" THEN EXPAND_TAC "s5" THEN
      EXPAND_TAC "s3" THEN EXPAND_TAC "s2" THEN EXPAND_TAC "s1" THEN
      REWRITE_TAC[x64_set_flags; x64_set_reg; x64_dmem] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_combine_high; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_COMBINE_HIGH; x64_interp_all; x64_eval_addr; x64_scale_val;
                  X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `W64 (U64 (x64_regs s8 RAX) + U64 (W64 0) + 1 * U64 (x64_regs s8 R12)) =
                w64_add (W64 x64_word_start) (W64 x64_stride)` SUBST1_TAC THENL
   [EXPAND_TAC "s8" THEN EXPAND_TAC "s7" THEN EXPAND_TAC "s6" THEN
    REWRITE_TAC[x64_set_reg; x64_regs; put_reg; distinctness "reg16"; U64_W64; MOD_0;
                ADD_CLAUSES; MULT_CLAUSES; w64_add; x64_word_start; x64_stride];
    ALL_TAC] THEN
  ABBREV_TAC `s9 = x64_set_reg s8 R13 (w64_add (W64 x64_word_start) (W64 x64_stride))` THEN
  (* Step 10: mov rcx, [rsp] -> W64 base *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r10. x64_current_bytes (x64_dmem s9) (W64 (1498791 + bias)) 15 = APPEND x64_read_region r10`
    (X_CHOOSE_THEN `r10:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "s9" THEN EXPAND_TAC "s8" THEN EXPAND_TAC "s7" THEN EXPAND_TAC "s6" THEN
      EXPAND_TAC "s5" THEN EXPAND_TAC "s3" THEN EXPAND_TAC "s2" THEN EXPAND_TAC "s1" THEN
      REWRITE_TAC[x64_set_flags; x64_set_reg; x64_dmem] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_read_region; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_READ_REGION; x64_interp_all; x64_read_op_all; x64_read_rm_all;
                  x64_read_mem_all; x64_eval_addr; X64_WRITE_REG64; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `x64_dmem s9 = x64_dmem d /\ x64_regs s9 RSP = x64_regs d RSP` (CONJUNCTS_THEN SUBST1_TAC) THENL
   [EXPAND_TAC "s9" THEN EXPAND_TAC "s8" THEN EXPAND_TAC "s7" THEN EXPAND_TAC "s6" THEN
    EXPAND_TAC "s5" THEN EXPAND_TAC "s3" THEN EXPAND_TAC "s2" THEN EXPAND_TAC "s1" THEN
    REWRITE_TAC[x64_set_flags; x64_set_reg; x64_dmem; x64_regs; put_reg; distinctness "reg16"];
    ALL_TAC] THEN
  SUBGOAL_THEN `W64 (U64 (x64_regs d RSP) + U64 (W64 0) + 0) = x64_regs d RSP` SUBST1_TAC THENL
   [REWRITE_TAC[U64_W64; MOD_0; ADD_CLAUSES; W64_U64]; ALL_TAC] THEN
  ASM_REWRITE_TAC[W64_U64] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ABBREV_TAC `s10 = x64_set_reg s9 RCX (W64 base)` THEN
  (* Step 11: add r13, rcx *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r11. x64_current_bytes (x64_dmem s10) (W64 (1498795 + bias)) 15 = APPEND x64_add_region r11`
    (X_CHOOSE_THEN `r11:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "s10" THEN EXPAND_TAC "s9" THEN EXPAND_TAC "s8" THEN EXPAND_TAC "s7" THEN
      EXPAND_TAC "s6" THEN EXPAND_TAC "s5" THEN EXPAND_TAC "s3" THEN EXPAND_TAC "s2" THEN EXPAND_TAC "s1" THEN
      REWRITE_TAC[x64_set_flags; x64_set_reg; x64_dmem] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_add_region; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_ADD_REGION; x64_interp_all; x64_read_op_all; X64_READ_REG64;
                  X64_WRITE_REG64; X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `x64_regs s10 RCX = W64 base /\ x64_regs s10 R13 = w64_add (W64 x64_word_start) (W64 x64_stride)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
   [EXPAND_TAC "s10" THEN EXPAND_TAC "s9" THEN
    REWRITE_TAC[x64_set_reg; x64_regs; put_reg; distinctness "reg16"]; ALL_TAC] THEN
  ABBREV_TAC `s11 = x64_set_reg (x64_set_flags s10 (x64_add_flags (W64 base) (w64_add (W64 x64_word_start) (W64 x64_stride)) (w64_add (w64_add (W64 x64_word_start) (W64 x64_stride)) (W64 base)))) R13 (w64_add (w64_add (W64 x64_word_start) (W64 x64_stride)) (W64 base))` THEN
  (* Step 12: lea rbx, [rax + rcx*1] *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r12. x64_current_bytes (x64_dmem s11) (W64 (1498798 + bias)) 15 = APPEND x64_combine_low r12`
    (X_CHOOSE_THEN `r12:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "s11" THEN EXPAND_TAC "s10" THEN EXPAND_TAC "s9" THEN EXPAND_TAC "s8" THEN
      EXPAND_TAC "s7" THEN EXPAND_TAC "s6" THEN EXPAND_TAC "s5" THEN EXPAND_TAC "s3" THEN
      EXPAND_TAC "s2" THEN EXPAND_TAC "s1" THEN
      REWRITE_TAC[x64_set_flags; x64_set_reg; x64_dmem] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_combine_low; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_COMBINE_LOW; x64_interp_all; x64_eval_addr; x64_scale_val;
                  X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `W64 (U64 (x64_regs s11 RAX) + U64 (W64 0) + 1 * U64 (x64_regs s11 RCX)) =
                w64_add (W64 x64_word_start) (W64 base)` SUBST1_TAC THENL
   [EXPAND_TAC "s11" THEN EXPAND_TAC "s10" THEN EXPAND_TAC "s9" THEN EXPAND_TAC "s8" THEN
    EXPAND_TAC "s7" THEN EXPAND_TAC "s6" THEN
    REWRITE_TAC[x64_set_flags; x64_set_reg; x64_regs; put_reg; distinctness "reg16";
                U64_W64; MOD_0; ADD_CLAUSES; MULT_CLAUSES; w64_add; x64_word_start];
    ALL_TAC] THEN
  ABBREV_TAC `s12 = x64_set_reg s11 RBX (w64_add (W64 x64_word_start) (W64 base))` THEN
  (* Step 13: add rbx, 4194303 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r13. x64_current_bytes (x64_dmem s12) (W64 (1498802 + bias)) 15 = APPEND x64_pad_low r13`
    (X_CHOOSE_THEN `r13:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "s12" THEN EXPAND_TAC "s11" THEN EXPAND_TAC "s10" THEN EXPAND_TAC "s9" THEN
      EXPAND_TAC "s8" THEN EXPAND_TAC "s7" THEN EXPAND_TAC "s6" THEN EXPAND_TAC "s5" THEN
      EXPAND_TAC "s3" THEN EXPAND_TAC "s2" THEN EXPAND_TAC "s1" THEN
      REWRITE_TAC[x64_set_flags; x64_set_reg; x64_dmem] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_pad_low; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_PAD_LOW; x64_interp_all; x64_read_op_all; X64_READ_REG64;
                  X64_WRITE_REG64; X64_W64_SITE_OFFSET; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `x64_regs s12 RBX = w64_add (W64 x64_word_start) (W64 base)` SUBST1_TAC THENL
   [EXPAND_TAC "s12" THEN REWRITE_TAC[X64_REGS_SET_REG]; ALL_TAC] THEN
  SUBGOAL_THEN
    `x64_set_reg (x64_set_flags s12 (x64_add_flags (W64 4194303) (w64_add (W64 x64_word_start) (W64 base)) (w64_add (w64_add (W64 x64_word_start) (W64 base)) (W64 4194303)))) RBX (w64_add (w64_add (W64 x64_word_start) (W64 base)) (W64 4194303)) =
     x64_loop_first_data d (W64 base)` SUBST1_TAC THENL
   [EXPAND_TAC "s12" THEN EXPAND_TAC "s11" THEN EXPAND_TAC "s10" THEN EXPAND_TAC "s9" THEN
    EXPAND_TAC "s8" THEN EXPAND_TAC "s7" THEN EXPAND_TAC "s6" THEN EXPAND_TAC "s5" THEN
    EXPAND_TAC "s3" THEN EXPAND_TAC "s2" THEN EXPAND_TAC "s1" THEN
    REWRITE_TAC[x64_loop_first_data; x64_slot_count; x64_word_start; x64_stride; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[X64_SET_FLAGS_SET_REG_SWAP; X64_SET_FLAGS_SAME; X64_SET_REG_SAME] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[x64_set_reg; x64_regs; x64_stat; x64_dmem] THEN
    AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; put_reg] THEN X_GEN_TAC `q:reg16` THEN
    STRUCT_CASES_TAC (SPEC `q:reg16` (cases "reg16")) THEN
    REWRITE_TAC[distinctness "reg16"];
    ALL_TAC] THEN
  (* Step 14: jmp +16 -> 1498827 + bias *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r14. x64_current_bytes (x64_dmem (x64_loop_first_data d (W64 base))) (W64 (1498809 + bias)) 15 = APPEND x64_enter_hint r14`
    (X_CHOOSE_THEN `r14:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [REWRITE_TAC[x64_loop_first_data; LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
      REWRITE_TAC[x64_set_flags; x64_set_reg; x64_dmem] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_enter_hint; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_ENTER_HINT; X64_ENTER_HINT_TARGET; x64_interp_all;
                  X64_W64_SITE_OFFSET; W64_ADD_W64] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `(1498811 + bias) + 16 = 1498827 + bias` SUBST1_TAC THENL
   [SUBGOAL_THEN `(1498811 + bias) + 16 = (1498811 + 16) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  MATCH_MP_TAC X64_TERMINATES_BASE THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[X64_LOOP_FIRST_CURSOR; x64_loop_first_data; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[x64_set_flags; x64_set_reg; x64_dmem; x64_regs; put_reg; distinctness "reg16"]);;

(* ------------------------------------------------------------------------- *)
(* Part 3: `X64MainLoopChain.v` & `X64MainLoopRun.v` — All 180 madvise loops *)
(* ------------------------------------------------------------------------- *)
let x64_loop_space = new_definition
 `x64_loop_space (d:x64_data) <=> ?v. x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME v`;;

let x64_loop_request = new_definition
 `x64_loop_request (bias:num) (base:num) (i:num) (prior:x64_data) (out:x64_data) <=>
    x64_aligned_span base i out /\
    x64_loop_cursor base i out /\
    x64_regs out RDI = x64_advise_lo out /\
    x64_regs out RSI = x64_advise_span out /\
    x64_regs out RDX = W64 14 /\
    x64_regs out RSP = x64_call_sp prior /\
    x64_regs out R14 = x64_regs prior R14 /\
    x64_regs out R15 = x64_regs prior R15 /\
    x64_load 8 (x64_dmem out) (x64_regs out RSP) = SOME (U64 (W64 (1498869 + bias))) /\
    x64_dmem out = x64_store 8 (x64_dmem prior) (x64_call_sp prior) (U64 (W64 (1498869 + bias)))`;;

let x64_nonvolatile = new_definition
 `x64_nonvolatile (rs:reg16->word64) (d:x64_data) <=>
    x64_regs d RBX = rs RBX /\
    x64_regs d R12 = rs R12 /\
    x64_regs d R13 = rs R13 /\
    x64_regs d R14 = rs R14 /\
    x64_regs d R15 = rs R15 /\
    x64_regs d RBP = rs RBP`;;

let x64_loop_body_at = new_definition
 `x64_loop_body_at (m:word64->byte8 option) (bias:num) <=>
    x64_advance_at m bias /\ x64_hint_at m bias /\
    x64_bytes_at m (W64 (1499878 + bias)) x64_out_return_accept`;;

let x64_loop_kept = new_definition
 `x64_loop_kept (prior:x64_data) (d:x64_data) <=>
    x64_regs d RSP = x64_regs prior RSP /\
    x64_regs d R14 = x64_regs prior R14 /\
    x64_regs d R15 = x64_regs prior R15 /\
    (!q. (!j. j < 8 ==> ~(q = w64_offset (x64_call_sp prior) j)) ==> x64_dmem d q = x64_dmem prior q)`;;

let x64_loop_live = new_definition
 `x64_loop_live (bias:num) (sp:num) (d:x64_data) <=>
    x64_loop_body_at (x64_dmem d) bias /\
    x64_call_sp d = W64 sp /\
    x64_loop_space d`;;

let x64_loop_returns = new_definition
 `x64_loop_returns (act:x64_state->x64_state->bool) (bias:num) (base:num) <=>
    !i prior out.
      i < 180 /\ x64_loop_body_at (x64_dmem out) bias /\ x64_loop_request bias base i prior out ==>
      ?d p. act (MK_x64_state out (W64 (2633440 + bias))) (MK_x64_state d p) /\
            x64_bytes_at (x64_dmem d) p x64_out_return_accept /\
            x64_regs d RSP = x64_regs out RSP /\
            x64_nonvolatile (x64_regs out) d /\
            x64_dmem d = x64_dmem out`;;

let x64_loop_popped = new_definition
 `x64_loop_popped (act:x64_state->x64_state->bool) (bias:num) (out:x64_data) (d:x64_data) <=>
    ?stop. act (MK_x64_state out (W64 (2633440 + bias))) stop /\
           x64_bytes_at (x64_dmem (x64_machine stop)) (x64_pc stop) x64_out_return_accept /\
           x64_terminates x64_caller_step
             (\u. u = MK_x64_state d (W64 (1498869 + bias))) stop`;;

(* Inductive / recursive 180-visit madvise trace (`X64MainLoopRun.Visits`) *)
let x64_loop_visits = new_recursive_definition num_RECURSION
 `(!act bias base i prior out final.
     x64_loop_visits act bias base 0 i prior out final <=> F) /\
  (!act bias base n i prior out final.
     x64_loop_visits act bias base (SUC n) i prior out final <=>
       if n = 0 then
         i = 179 /\
         x64_loop_request bias base 179 prior out /\
         (?d. x64_loop_popped act bias out d /\
              x64_terminates x64_caller_step
                (\u. u = MK_x64_state final (W64 (1498871 + bias)))
                (MK_x64_state d (W64 (1498869 + bias))))
       else
         x64_loop_request bias base i prior out /\
         (?d next.
            x64_loop_popped act bias out d /\
            x64_terminates x64_caller_step
              (\u. u = MK_x64_state next (W64 (2633440 + bias)))
              (MK_x64_state d (W64 (1498869 + bias))) /\
            U64 (x64_advise_hi out) < U64 (x64_advise_lo next) /\
            x64_loop_visits act bias base n (i + 1) d next final))`;;

let X64_LOOP_KEPT_CHAIN = prove
 (`!before middle after.
     x64_loop_kept before middle /\ x64_loop_kept middle after ==> x64_loop_kept before after`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_loop_kept] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  REPEAT CONJ_TAC THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  X_GEN_TAC `q:word64` THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS `x64_dmem middle q` THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[x64_call_sp] THEN
    REWRITE_TAC[GSYM x64_call_sp] THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* 23-step first slot: `1498752 + bias -> 2633440 + bias` (`X64MainLoopChain.first`) *)
let X64_MAIN_LOOP_CHAIN_FIRST = prove
 (`!bias base d.
     x64_region_fits base /\
     x64_entry_loaded (x64_dmem d) bias /\
     x64_hint_at (x64_dmem d) bias /\
     x64_slot d 0 (W64 base) /\
     x64_loop_space d ==>
     ?out. x64_terminates x64_caller_step
             (\u. u = MK_x64_state out (W64 (2633440 + bias)))
             (MK_x64_state d (W64 (1498752 + bias))) /\
           x64_loop_request bias base 0 d out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_loop_space] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ABBREV_TAC `mid = x64_loop_first_data d (W64 base)` THEN
  EXISTS_TAC `x64_call_state (x64_advise_hint_args mid) (W64 (1498869 + bias))` THEN
  SUBGOAL_THEN
    `x64_dmem mid = x64_dmem d /\ x64_regs mid RSP = x64_regs d RSP /\
     x64_regs mid R14 = x64_regs d R14 /\ x64_regs mid R15 = x64_regs d R15 /\
     x64_call_sp mid = x64_call_sp d /\ x64_loop_cursor base 0 mid`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
   [EXPAND_TAC "mid" THEN REWRITE_TAC[X64_LOOP_FIRST_CURSOR; x64_call_sp; x64_loop_first_data;
                                      LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[x64_set_flags; x64_set_reg; x64_dmem; x64_regs; put_reg; distinctness "reg16"];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `x64_terminates x64_caller_step
       (\u. u = MK_x64_state (x64_call_state (x64_advise_hint_args mid) (W64 (1498869 + bias))) (W64 (2633440 + bias)) /\
            x64_loop_request bias base 0 d (x64_call_state (x64_advise_hint_args mid) (W64 (1498869 + bias))))
       (MK_x64_state d (W64 (1498752 + bias)))` ASSUME_TAC THENL
   [MATCH_MP_TAC X64_TERMINATES_IDEM THEN
    MATCH_MP_TAC X64_MAIN_LOOP_ENTER THEN EXISTS_TAC `base:num` THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
      DISCH_THEN (K ALL_TAC) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC X64_MAIN_LOOP_REQUEST THEN EXISTS_TAC `base:num` THEN EXISTS_TAC `0` THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[x64_slot_count] THEN CONV_TAC NUM_REDUCE_CONV;
        FIRST_ASSUM ACCEPT_TAC;
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
        DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
        BETA_TAC THEN
        REWRITE_TAC[x64_loop_request] THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_TERMINATES_BIND THEN
    EXISTS_TAC `\u. u = MK_x64_state (x64_call_state (x64_advise_hint_args mid) (W64 (1498869 + bias))) (W64 (2633440 + bias)) /\
                    x64_loop_request bias base 0 d (x64_call_state (x64_advise_hint_args mid) (W64 (1498869 + bias)))` THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `u:x64_state` THEN BETA_TAC THEN
      DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
      MATCH_MP_TAC X64_TERMINATES_BASE THEN BETA_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    (* Extract x64_loop_request directly from X64_MAIN_LOOP_RANGES *)
    MP_TAC (MATCH_MP X64_MAIN_LOOP_RANGES
      (CONJ (ASSUME `x64_region_fits base`)
        (CONJ (prove (`0 < x64_slot_count`, REWRITE_TAC[x64_slot_count] THEN CONV_TAC NUM_REDUCE_CONV))
              (ASSUME `x64_loop_cursor base 0 mid`)))) THEN
    DISCH_TAC THEN
    ABBREV_TAC `out = x64_call_state (x64_advise_hint_args mid) (W64 (1498869 + bias))` THEN
    SUBGOAL_THEN `x64_regs out RBX = x64_regs mid RBX /\ x64_regs out R12 = x64_regs mid R12 /\
                  x64_regs out R13 = x64_regs mid R13 /\ x64_regs out R14 = x64_regs d R14 /\
                  x64_regs out R15 = x64_regs d R15 /\ x64_regs out RBP = x64_regs mid RBP /\
                  x64_regs out RDI = x64_advise_lo mid /\ x64_regs out RSI = x64_advise_span mid /\
                  x64_regs out RDX = W64 14 /\ x64_regs out RSP = x64_call_sp d /\
                  x64_dmem out = x64_store 8 (x64_dmem d) (x64_call_sp d) (U64 (W64 (1498869 + bias)))`
      (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
     [EXPAND_TAC "out" THEN
      REWRITE_TAC[X64_REGS_CALL_STATE; X64_CALL_STACK; distinctness "reg16"; x64_call_state;
                  x64_advise_hint_args; x64_advise_range_data; x64_call_sp; LET_DEF; LET_END_DEF] THEN
      CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
      REWRITE_TAC[x64_set_mem; x64_set_reg; x64_set_flags; x64_dmem; x64_regs;
                  put_reg; distinctness "reg16"] THEN
      REWRITE_TAC[GSYM x64_call_sp] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `x64_advise_lo out = x64_advise_lo mid /\ x64_advise_hi out = x64_advise_hi mid /\
                  x64_advise_span out = x64_advise_span mid` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
     [ASM_REWRITE_TAC[x64_advise_lo; x64_advise_hi; x64_advise_span]; ALL_TAC] THEN
    REWRITE_TAC[x64_loop_request] THEN REPEAT CONJ_TAC THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THENL
     [UNDISCH_TAC `x64_aligned_span base 0 mid` THEN REWRITE_TAC[x64_aligned_span; LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC;
      UNDISCH_TAC `x64_loop_cursor base 0 mid` THEN ASM_REWRITE_TAC[x64_loop_cursor] THEN DISCH_THEN ACCEPT_TAC;
      EXPAND_TAC "out" THEN REWRITE_TAC[X64_CALL_RETURN_WORD]]]);;

(* 14-step later slot: `1498869 + bias -> 2633440 + bias` with strictly increasing `lo > hi` (`X64MainLoopChain.later`) *)
let X64_MAIN_LOOP_CHAIN_LATER = prove
 (`!bias base i d.
     x64_region_fits base /\
     x64_loop_body_at (x64_dmem d) bias /\
     i < 179 /\
     x64_loop_cursor base i d /\
     x64_loop_space d ==>
     ?out. x64_terminates x64_caller_step
             (\u. u = MK_x64_state out (W64 (2633440 + bias)))
             (MK_x64_state d (W64 (1498869 + bias))) /\
           x64_loop_request bias base (i + 1) d out /\
           U64 (x64_advise_hi d) < U64 (x64_advise_lo out)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_loop_body_at; x64_loop_space] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
  SUBGOAL_THEN `i < x64_slot_count /\ i + 1 < x64_slot_count` (CONJUNCTS_THEN ASSUME_TAC) THENL
   [REWRITE_TAC[x64_slot_count] THEN CONJ_TAC THENL
     [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `179` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      SUBGOAL_THEN `180 = 179 + 1` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ASM_REWRITE_TAC[LT_ADD_RCANCEL]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_loop_next_pc i = 1498827` ASSUME_TAC THENL
   [REWRITE_TAC[x64_loop_next_pc] THEN
    SUBGOAL_THEN `~(i + 1 = x64_slot_count)` (fun h -> REWRITE_TAC[h]) THEN
    MATCH_MP_TAC LT_IMP_NE THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `adv = x64_loop_advanced d` THEN
  SUBGOAL_THEN `x64_dmem adv = x64_dmem d /\ x64_regs adv RSP = x64_regs d RSP /\
                x64_regs adv R14 = x64_regs d R14 /\ x64_regs adv R15 = x64_regs d R15 /\
                x64_call_sp adv = x64_call_sp d /\ x64_loop_cursor base (i + 1) adv`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
   [EXPAND_TAC "adv" THEN CONJ_TAC THENL
     [REWRITE_TAC[x64_loop_advanced; x64_loop_pointers; x64_decremented; x64_advance_reg; LET_DEF; LET_END_DEF] THEN
      CONV_TAC (REDEPTH_CONV BETA_CONV) THEN REWRITE_TAC[x64_set_reg; x64_set_flags; x64_dmem];
      REPEAT CONJ_TAC THEN TRY (
        REWRITE_TAC[x64_loop_advanced; x64_loop_pointers; x64_decremented; x64_advance_reg;
                    x64_call_sp; LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
        REWRITE_TAC[x64_set_reg; x64_set_flags; x64_regs; put_reg; distinctness "reg16"] THEN NO_TAC) THEN
      MATCH_MP_TAC X64_LOOP_ADVANCE_CURSOR THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `out = x64_call_state (x64_advise_hint_args adv) (W64 (1498869 + bias))` THEN
  EXISTS_TAC `out:x64_data` THEN
  MP_TAC (MATCH_MP X64_MAIN_LOOP_RANGES
    (CONJ (ASSUME `x64_region_fits base`) (CONJ (ASSUME `i < x64_slot_count`) (ASSUME `x64_loop_cursor base i d`)))) THEN
  DISCH_TAC THEN
  MP_TAC (MATCH_MP X64_MAIN_LOOP_RANGES
    (CONJ (ASSUME `x64_region_fits base`) (CONJ (ASSUME `i + 1 < x64_slot_count`) (ASSUME `x64_loop_cursor base (i + 1) adv`)))) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `x64_regs out RBX = x64_regs adv RBX /\ x64_regs out R12 = x64_regs adv R12 /\
                x64_regs out R13 = x64_regs adv R13 /\ x64_regs out R14 = x64_regs d R14 /\
                x64_regs out R15 = x64_regs d R15 /\ x64_regs out RBP = x64_regs adv RBP /\
                x64_regs out RDI = x64_advise_lo adv /\ x64_regs out RSI = x64_advise_span adv /\
                x64_regs out RDX = W64 14 /\ x64_regs out RSP = x64_call_sp d /\
                x64_dmem out = x64_store 8 (x64_dmem d) (x64_call_sp d) (U64 (W64 (1498869 + bias)))`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
   [EXPAND_TAC "out" THEN
    REWRITE_TAC[X64_REGS_CALL_STATE; X64_CALL_STACK; distinctness "reg16"; x64_call_state;
                x64_advise_hint_args; x64_advise_range_data; x64_call_sp; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[x64_set_mem; x64_set_reg; x64_set_flags; x64_dmem; x64_regs;
                put_reg; distinctness "reg16"] THEN
    REWRITE_TAC[GSYM x64_call_sp] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_advise_lo out = x64_advise_lo adv /\ x64_advise_hi out = x64_advise_hi adv /\
                x64_advise_span out = x64_advise_span adv` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
   [ASM_REWRITE_TAC[x64_advise_lo; x64_advise_hi; x64_advise_span]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC X64_TERMINATES_IDEM THEN
    MATCH_MP_TAC X64_MAIN_LOOP_RESUME_COUNTER THEN EXISTS_TAC `base:num` THEN EXISTS_TAC `i:num` THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    DISCH_THEN (K ALL_TAC) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC X64_MAIN_LOOP_REQUEST THEN EXISTS_TAC `base:num` THEN EXISTS_TAC `i + 1` THEN
    REPEAT CONJ_TAC THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    DISCH_THEN (K ALL_TAC) THEN BETA_TAC THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[x64_loop_request] THEN REPEAT CONJ_TAC THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THENL
     [UNDISCH_TAC `x64_aligned_span base (i + 1) adv` THEN REWRITE_TAC[x64_aligned_span; LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC;
      UNDISCH_TAC `x64_loop_cursor base (i + 1) adv` THEN ASM_REWRITE_TAC[x64_loop_cursor] THEN DISCH_THEN ACCEPT_TAC;
      EXPAND_TAC "out" THEN REWRITE_TAC[X64_CALL_RETURN_WORD]];
    (* Strict monotonicity: U64 (hi d) < U64 (lo out) *)
    MP_TAC (REWRITE_RULE[x64_aligned_span; LET_DEF; LET_END_DEF] (ASSUME `x64_aligned_span base i d`)) THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    MP_TAC (REWRITE_RULE[x64_aligned_span; LET_DEF; LET_END_DEF] (ASSUME `x64_aligned_span base (i + 1) adv`)) THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `x64_slot_start base i + x64_stride - x64_huge` THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `x64_slot_start base (i + 1) + x64_huge` THEN CONJ_TAC THENL
       [SUBGOAL_THEN `x64_slot_start base (i + 1) = x64_slot_start base i + x64_stride` SUBST1_TAC THENL
         [REWRITE_TAC[x64_slot_start; LEFT_ADD_DISTRIB; MULT_CLAUSES; ADD_ASSOC];
          MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `x64_slot_start base i + x64_stride` THEN CONJ_TAC THENL
           [REWRITE_TAC[LE_ADD_LCANCEL; SUB_LE];
            GEN_REWRITE_TAC LAND_CONV [GSYM ADD_0] THEN REWRITE_TAC[LT_ADD_LCANCEL; x64_huge] THEN
            CONV_TAC NUM_REDUCE_CONV]];
        FIRST_ASSUM ACCEPT_TAC]]]);;

(* 5-step last slot (`i = 179`): `1498869 + bias -> 1498871 + bias`, `RBP = W64 0` (`X64MainLoopChain.last`) *)
let X64_MAIN_LOOP_CHAIN_LAST = prove
 (`!bias base d.
     x64_loop_body_at (x64_dmem d) bias /\
     x64_loop_cursor base 179 d ==>
     x64_terminates x64_caller_step
       (\u. u = MK_x64_state (x64_loop_advanced d) (W64 (1498871 + bias)))
       (MK_x64_state d (W64 (1498869 + bias))) /\
     x64_regs (x64_loop_advanced d) RBP = W64 0 /\
     x64_regs (x64_loop_advanced d) RSP = x64_regs d RSP /\
     x64_regs (x64_loop_advanced d) R14 = x64_regs d R14 /\
     x64_regs (x64_loop_advanced d) R15 = x64_regs d R15 /\
     x64_dmem (x64_loop_advanced d) = x64_dmem d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_loop_body_at] THEN
  DISCH_THEN (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) ASSUME_TAC) THEN
  SUBGOAL_THEN `179 < x64_slot_count` ASSUME_TAC THENL
   [REWRITE_TAC[x64_slot_count] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `x64_loop_next_pc 179 = 1498871` ASSUME_TAC THENL
   [REWRITE_TAC[x64_loop_next_pc; x64_slot_count] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  MP_TAC (MATCH_MP X64_LOOP_ADVANCE_CURSOR (CONJ (ASSUME `179 < x64_slot_count`) (ASSUME `x64_loop_cursor base 179 d`))) THEN
  REWRITE_TAC[x64_loop_cursor; x64_slot_count] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC X64_MAIN_LOOP_RESUME_COUNTER THEN EXISTS_TAC `base:num` THEN EXISTS_TAC `179` THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    DISCH_THEN (K ALL_TAC) THEN ASM_REWRITE_TAC[] THEN
    BETA_TAC THEN REFL_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[x64_loop_advanced; x64_loop_pointers; x64_decremented; x64_advance_reg; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN REWRITE_TAC[x64_set_reg; x64_set_flags; x64_regs; put_reg; distinctness "reg16"];
    REWRITE_TAC[x64_loop_advanced; x64_loop_pointers; x64_decremented; x64_advance_reg; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN REWRITE_TAC[x64_set_reg; x64_set_flags; x64_regs; put_reg; distinctness "reg16"];
    REWRITE_TAC[x64_loop_advanced; x64_loop_pointers; x64_decremented; x64_advance_reg; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN REWRITE_TAC[x64_set_reg; x64_set_flags; x64_regs; put_reg; distinctness "reg16"];
    REWRITE_TAC[x64_loop_advanced; x64_loop_pointers; x64_decremented; x64_advance_reg; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN REWRITE_TAC[x64_set_reg; x64_set_flags; x64_dmem]]);;

(* Single madvise return pop (`X64MainLoopRun.pop_request`) *)
let X64_LOOP_POP_REQUEST = prove
 (`!act bias sp base i prior out.
     2642696 + bias <= sp /\
     sp + 8 < WORD64_MOD /\
     x64_loop_returns act bias base /\
     x64_loop_live bias sp prior /\
     i < 180 /\
     x64_loop_request bias base i prior out ==>
     ?d. x64_loop_popped act bias out d /\
         x64_loop_cursor base i d /\
         x64_loop_live bias sp d /\
         x64_loop_kept prior d /\
         x64_advise_hi d = x64_advise_hi out`,
  REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (fun h -> MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[x64_loop_live] h)))
      (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))) THEN
  MP_TAC (REWRITE_RULE[x64_loop_request] (ASSUME `x64_loop_request bias base i prior out`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `x64_loop_body_at (x64_dmem out) bias` ASSUME_TAC THENL
   [MP_TAC (REWRITE_RULE[x64_loop_body_at] (ASSUME `x64_loop_body_at (x64_dmem prior) bias`)) THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[x64_loop_body_at; x64_advance_at; x64_hint_at] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC X64_STORE_DISJOINT_BYTES_BELOW THEN
      ASM_REWRITE_TAC[GSYM x64_advance_at; X64_LEN_UPDATE_TEXT] THEN CONV_TAC NUM_REDUCE_CONV;
      MATCH_MP_TAC X64_STORE_DISJOINT_BYTES_BELOW THEN
      ASM_REWRITE_TAC[GSYM x64_hint_at; X64_LEN_HINT_TEXT] THEN CONV_TAC NUM_REDUCE_CONV;
      MATCH_MP_TAC X64_STORE_DISJOINT_BYTES_BELOW THEN
      ASM_REWRITE_TAC[x64_out_return_accept; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  MP_TAC (SPECL [`i:num`; `prior:x64_data`; `out:x64_data`]
    (REWRITE_RULE[x64_loop_returns] (ASSUME `x64_loop_returns act bias base`))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN (X_CHOOSE_THEN `stop:x64_data` (X_CHOOSE_THEN `p:word64`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (fun hnv -> MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[x64_nonvolatile] hnv))) ASSUME_TAC)))))) THEN
  EXISTS_TAC `x64_ret_data stop` THEN
  SUBGOAL_THEN `x64_regs (x64_ret_data stop) RSP = x64_regs prior RSP` ASSUME_TAC THENL
   [REWRITE_TAC[x64_ret_data; X64_REGS_SET_REG] THEN
    SUBST1_TAC (ASSUME `x64_regs stop RSP = W64 sp`) THEN
    SUBST1_TAC (SYM (ASSUME `x64_call_sp prior = W64 sp`)) THEN
    REWRITE_TAC[x64_call_sp; X64_W64_SUB_ADD_8];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_call_sp (x64_ret_data stop) = W64 sp` ASSUME_TAC THENL
   [REWRITE_TAC[x64_call_sp] THEN
    SUBST1_TAC (ASSUME `x64_regs (x64_ret_data stop) RSP = x64_regs prior RSP`) THEN
    REWRITE_TAC[GSYM x64_call_sp] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x64_dmem (x64_ret_data stop) = x64_store 8 (x64_dmem prior) (W64 sp) (U64 (W64 (1498869 + bias)))` ASSUME_TAC THENL
   [REWRITE_TAC[x64_ret_data; x64_set_reg; x64_dmem] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(* x64_loop_popped *)
    REWRITE_TAC[x64_loop_popped] THEN EXISTS_TAC `MK_x64_state stop p` THEN
    REWRITE_TAC[x64_machine; x64_pc] THEN REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC X64_CALLER_TERMINATES_LIFT_OUTPUT THEN
    MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_OUTPUT_STEP_MONO; ALL_TAC] THEN
    MATCH_MP_TAC (SPECL [`p:word64`; `stop:x64_data`; `W64 (1498869 + bias)`;
                         `x64_terminates x64_output_step (\u. u = MK_x64_state (x64_ret_data stop) (W64 (1498869 + bias)))`]
                    X64_OUTPUT_RET_STEP) THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC `x64_load 8 (x64_dmem out) (x64_regs out RSP) = SOME (U64 (W64 (1498869 + bias)))` THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC;
      MATCH_MP_TAC X64_TERMINATES_BASE THEN BETA_TAC THEN REFL_TAC];
    (* x64_loop_cursor *)
    MP_TAC (REWRITE_RULE[x64_loop_cursor] (ASSUME `x64_loop_cursor base i out`)) THEN
    REWRITE_TAC[x64_loop_cursor; x64_ret_data; x64_set_reg; x64_regs; put_reg; distinctness "reg16"] THEN
    ASM_REWRITE_TAC[];
    (* x64_loop_live *)
    REWRITE_TAC[x64_loop_live; x64_loop_space] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[x64_ret_data; x64_set_reg; x64_dmem] THEN
      UNDISCH_TAC `x64_loop_body_at (x64_dmem out) bias` THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      EXISTS_TAC `U64 (W64 (1498869 + bias))` THEN
      UNDISCH_TAC `x64_load 8 (x64_dmem out) (x64_regs out RSP) = SOME (U64 (W64 (1498869 + bias)))` THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC];
    (* x64_loop_kept *)
    REWRITE_TAC[x64_loop_kept] THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_ret_data; x64_set_reg; x64_regs; put_reg; distinctness "reg16"] THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[x64_ret_data; x64_set_reg; x64_regs; put_reg; distinctness "reg16"] THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `q:word64` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC X64_STORE_OUTSIDE THEN
      UNDISCH_TAC `!j. j < 8 ==> ~(q = w64_offset (x64_call_sp prior) j)` THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC];
    (* hi preserved *)
    REWRITE_TAC[x64_advise_hi; x64_ret_data; x64_set_reg; x64_regs; put_reg; distinctness "reg16"] THEN
    ASM_REWRITE_TAC[]]);;

(* Inductive 180-slot loop invariant (`X64MainLoopRun.visit`) *)
let X64_LOOP_VISIT_INDUCTION = prove
 (`!act bias sp base.
     2642696 + bias <= sp /\
     sp + 8 < WORD64_MOD /\
     x64_region_fits base /\
     x64_loop_returns act bias base ==>
     !n i prior out.
       i + n = 179 /\
       x64_loop_live bias sp prior /\
       x64_loop_request bias base i prior out ==>
       ?final. x64_loop_visits act bias base (SUC n) i prior out final /\
               x64_regs final RBP = W64 0 /\
               x64_loop_live bias sp final /\
               x64_loop_kept prior final`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
   [(* Base case: n = 0, so i = 179 *)
    SUBGOAL_THEN `i = 179` SUBST_ALL_TAC THENL
     [MP_TAC (ASSUME `i + 0 = 179`) THEN REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC (SPECL [`act:x64_state->x64_state->bool`; `bias:num`; `sp:num`; `base:num`;
                   `179`; `prior:x64_data`; `out:x64_data`] X64_LOOP_POP_REQUEST) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `179 < 180` (fun h -> REWRITE_TAC[h]) THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    DISCH_THEN (X_CHOOSE_THEN `d:x64_data` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
    MP_TAC (REWRITE_RULE[x64_loop_live] (ASSUME `x64_loop_live bias sp d`)) THEN
    DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    MP_TAC (SPECL [`bias:num`; `base:num`; `d:x64_data`] X64_MAIN_LOOP_CHAIN_LAST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    EXISTS_TAC `x64_loop_advanced d` THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[x64_loop_visits] THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `d:x64_data` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_loop_live; x64_loop_space; x64_call_sp] THEN ASM_REWRITE_TAC[X64_W64_SUB_8] THEN ASM_REWRITE_TAC[GSYM x64_call_sp] THEN
      UNDISCH_TAC `x64_loop_space d` THEN REWRITE_TAC[x64_loop_space] THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC;
      UNDISCH_TAC `x64_loop_kept prior d` THEN REWRITE_TAC[x64_loop_kept] THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC];
    (* Inductive step: SUC n, so i < 179 *)
    SUBGOAL_THEN `i < 179` ASSUME_TAC THENL
     [SUBGOAL_THEN `179 = i + SUC n` SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC;
        GEN_REWRITE_TAC LAND_CONV [GSYM ADD_0] THEN
        REWRITE_TAC[LT_ADD_LCANCEL; LT_0]];
      ALL_TAC] THEN
    SUBGOAL_THEN `i < 180` ASSUME_TAC THENL
     [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `179` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    MP_TAC (SPECL [`act:x64_state->x64_state->bool`; `bias:num`; `sp:num`; `base:num`;
                   `i:num`; `prior:x64_data`; `out:x64_data`] X64_LOOP_POP_REQUEST) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN (X_CHOOSE_THEN `d:x64_data` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
    MP_TAC (REWRITE_RULE[x64_loop_live] (ASSUME `x64_loop_live bias sp d`)) THEN
    DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    MP_TAC (SPECL [`bias:num`; `base:num`; `i:num`; `d:x64_data`] X64_MAIN_LOOP_CHAIN_LATER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN (X_CHOOSE_THEN `next:x64_data` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
    SUBGOAL_THEN `(i + 1) + n = 179` ASSUME_TAC THENL
     [MP_TAC (ASSUME `i + SUC n = 179`) THEN REWRITE_TAC[ADD_CLAUSES; GSYM ADD1] THEN
      DISCH_THEN ACCEPT_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM (MP_TAC o SPECL [`i + 1`; `d:x64_data`; `next:x64_data`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN (X_CHOOSE_THEN `final:x64_data` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
    EXISTS_TAC `final:x64_data` THEN REPEAT CONJ_TAC THENL
     [ONCE_REWRITE_TAC[x64_loop_visits] THEN REWRITE_TAC[NOT_SUC] THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        EXISTS_TAC `d:x64_data` THEN EXISTS_TAC `next:x64_data` THEN
        REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
        UNDISCH_TAC `U64 (x64_advise_hi d) < U64 (x64_advise_lo next)` THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC];
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC X64_LOOP_KEPT_CHAIN THEN EXISTS_TAC `d:x64_data` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

(* Full 180-slot loop capstone (`X64MainLoopRun.all_slots`) *)
let X64_MAIN_LOOP_ALL_SLOTS = prove
 (`!act bias sp base d.
     2642696 + bias <= sp /\
     sp + 8 < WORD64_MOD /\
     x64_region_fits base /\
     x64_entry_loaded (x64_dmem d) bias /\
     x64_loop_returns act bias base /\
     x64_loop_live bias sp d /\
     x64_slot d 0 (W64 base) ==>
     ?out final.
       x64_terminates x64_caller_step
         (\u. u = MK_x64_state out (W64 (2633440 + bias)))
         (MK_x64_state d (W64 (1498752 + bias))) /\
       x64_loop_visits act bias base 180 0 d out final /\
       x64_regs final RBP = W64 0 /\
       x64_loop_live bias sp final /\
       x64_loop_kept d final`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (REWRITE_RULE[x64_loop_live; x64_loop_body_at] (ASSUME `x64_loop_live bias sp d`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (SPECL [`bias:num`; `base:num`; `d:x64_data`] X64_MAIN_LOOP_CHAIN_FIRST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN (X_CHOOSE_THEN `out:x64_data` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MP_TAC (SPECL [`179`; `0`; `d:x64_data`; `out:x64_data`]
    (MATCH_MP X64_LOOP_VISIT_INDUCTION
      (CONJ (ASSUME `2642696 + bias <= sp`)
        (CONJ (ASSUME `sp + 8 < WORD64_MOD`)
          (CONJ (ASSUME `x64_region_fits base`) (ASSUME `x64_loop_returns act bias base`)))))) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN
  DISCH_THEN (X_CHOOSE_THEN `final:x64_data` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  EXISTS_TAC `out:x64_data` THEN EXISTS_TAC `final:x64_data` THEN
  REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
  SUBGOAL_THEN `180 = SUC 179` SUBST1_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV; FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Part 4: `X64CallerBytes.v`, `X64CallerSelect.v`, `X64CallerArguments.v`   *)
(* ------------------------------------------------------------------------- *)
let x64_read_mode       = new_definition `x64_read_mode       : byte8 list = MAP B8 [76; 139; 108; 36; 32]`;;
let x64_lea_pins        = new_definition `x64_lea_pins        : byte8 list = MAP B8 [72; 141; 21; 109; 81; 233; 255]`;;
let x64_pins_length     = new_definition `x64_pins_length     : byte8 list = MAP B8 [185; 116; 0; 22; 0]`;;
let x64_cmp_mode        = new_definition `x64_cmp_mode        : byte8 list = MAP B8 [65; 131; 253; 2]`;;
let x64_jl_single       = new_definition `x64_jl_single       : byte8 list = MAP B8 [15; 140; 131; 0; 0; 0]`;;
let x64_copy_input      = new_definition `x64_copy_input      : byte8 list = MAP B8 [76; 137; 255]`;;
let x64_copy_length     = new_definition `x64_copy_length     : byte8 list = MAP B8 [76; 137; 246]`;;
let x64_read_base       = new_definition `x64_read_base       : byte8 list = MAP B8 [76; 139; 4; 36]`;;
let x64_read_length     = new_definition `x64_read_length     : byte8 list = MAP B8 [76; 139; 76; 36; 8]`;;
let x64_read_base12     = new_definition `x64_read_base12     : byte8 list = MAP B8 [76; 139; 36; 36]`;;
let x64_copy_base12     = new_definition `x64_copy_base12     : byte8 list = MAP B8 [77; 137; 224]`;;
let x64_read_length_bx  = new_definition `x64_read_length_bx  : byte8 list = MAP B8 [72; 139; 92; 36; 8]`;;
let x64_copy_length_bx  = new_definition `x64_copy_length_bx  : byte8 list = MAP B8 [73; 137; 217]`;;
let x64_phase_a_disp    = new_definition `x64_phase_a_disp    : byte8 list = MAP B8 [16; 6; 0; 0]`;;
let x64_phase_a_call    = new_definition `x64_phase_a_call    : byte8 list = CONS (B8 232) x64_phase_a_disp`;;

let x64_select_text = new_definition
 `x64_select_text : byte8 list =
    APPEND x64_read_mode (APPEND x64_lea_pins (APPEND x64_pins_length
      (APPEND x64_cmp_mode x64_jl_single)))`;;

let x64_serial_text = new_definition
 `x64_serial_text : byte8 list =
    APPEND x64_copy_input (APPEND x64_copy_length (APPEND x64_read_base x64_read_length))`;;

let x64_phase_a_text = new_definition
 `x64_phase_a_text : byte8 list =
    APPEND x64_copy_input (APPEND x64_copy_length (APPEND x64_read_base12
      (APPEND x64_copy_base12 (APPEND x64_read_length_bx
        (APPEND x64_copy_length_bx x64_phase_a_call)))))`;;

let x64_select_at  = new_definition `x64_select_at  m bias <=> x64_bytes_at m (W64 (1498871 + bias)) x64_select_text`;;
let x64_serial_at  = new_definition `x64_serial_at  m bias <=> x64_bytes_at m (W64 (1499029 + bias)) x64_serial_text`;;
let x64_phase_a_at = new_definition `x64_phase_a_at m bias <=> x64_bytes_at m (W64 (1498898 + bias)) x64_phase_a_text`;;

let x64_caller_loaded = new_definition
 `x64_caller_loaded (m:word64->byte8 option) (bias:num) <=>
    x64_select_at m bias /\ x64_serial_at m bias /\
    x64_bytes_at m (x64_call_pc bias) x64_main_call /\
    x64_phase_a_at m bias`;;

let X64_LEN_SELECT_TEXT = prove
 (`LENGTH x64_select_text = 27`,
  REWRITE_TAC[x64_select_text; x64_read_mode; x64_lea_pins; x64_pins_length;
              x64_cmp_mode; x64_jl_single; LENGTH_APPEND; LENGTH_MAP; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;
let X64_LEN_SERIAL_TEXT = prove
 (`LENGTH x64_serial_text = 15`,
  REWRITE_TAC[x64_serial_text; x64_copy_input; x64_copy_length; x64_read_base;
              x64_read_length; LENGTH_APPEND; LENGTH_MAP; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;
let X64_LEN_PHASE_A_TEXT = prove
 (`LENGTH x64_phase_a_text = 26`,
  REWRITE_TAC[x64_phase_a_text; x64_copy_input; x64_copy_length; x64_read_base12;
              x64_copy_base12; x64_read_length_bx; x64_copy_length_bx;
              x64_phase_a_call; x64_phase_a_disp; LENGTH_APPEND; LENGTH_MAP; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X64_ELF_EMBEDDED_CALLER_LOADED = prove
 (`!f bias value old.
     elf_file_at f 1494775 x64_select_text /\
     elf_file_at f 1494933 x64_serial_text /\
     elf_file_at f 1494948 x64_main_call /\
     elf_file_at f 1494802 x64_phase_a_text /\
     2642696 + bias < WORD64_MOD ==>
     x64_caller_loaded (elf_install_image f bias elf_checker_relocations value old) bias`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x64_caller_loaded; x64_select_at; x64_serial_at; x64_phase_a_at; x64_call_pc] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `W64 (1498871 + bias) = W64 ((1494775 + 4096) + bias)` SUBST1_TAC THENL
     [AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
      MATCH_MP_TAC X64_ELF_EMBEDDED_EXEC_SLICE THEN ASM_REWRITE_TAC[X64_LEN_SELECT_TEXT] THEN CONV_TAC NUM_REDUCE_CONV];
    SUBGOAL_THEN `W64 (1499029 + bias) = W64 ((1494933 + 4096) + bias)` SUBST1_TAC THENL
     [AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
      MATCH_MP_TAC X64_ELF_EMBEDDED_EXEC_SLICE THEN ASM_REWRITE_TAC[X64_LEN_SERIAL_TEXT] THEN CONV_TAC NUM_REDUCE_CONV];
    SUBGOAL_THEN `W64 (1499044 + bias) = W64 ((1494948 + 4096) + bias)` SUBST1_TAC THENL
     [AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
      MATCH_MP_TAC X64_ELF_EMBEDDED_EXEC_SLICE THEN
      ASM_REWRITE_TAC[x64_main_call; x64_main_disp; MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    SUBGOAL_THEN `W64 (1498898 + bias) = W64 ((1494802 + 4096) + bias)` SUBST1_TAC THENL
     [AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV;
      MATCH_MP_TAC X64_ELF_EMBEDDED_EXEC_SLICE THEN ASM_REWRITE_TAC[X64_LEN_PHASE_A_TEXT] THEN CONV_TAC NUM_REDUCE_CONV]]);;

let X64_SELECT_SLICES = prove
 (`!m bias.
     x64_select_at m bias ==>
     x64_bytes_at m (W64 (1498871 + bias)) x64_read_mode /\
     x64_bytes_at m (W64 (1498876 + bias)) x64_lea_pins /\
     x64_bytes_at m (W64 (1498883 + bias)) x64_pins_length /\
     x64_bytes_at m (W64 (1498888 + bias)) x64_cmp_mode /\
     x64_bytes_at m (W64 (1498892 + bias)) x64_jl_single`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_select_at; x64_select_text; X64_BYTES_AT_APPEND; X64_W64_SITE_OFFSET] THEN
  REWRITE_TAC[x64_read_mode; x64_lea_pins; x64_pins_length; x64_cmp_mode; x64_jl_single; LENGTH_MAP; LENGTH] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN DISCH_THEN (fun h -> ACCEPT_TAC h));;

let X64_SERIAL_SLICES = prove
 (`!m bias.
     x64_serial_at m bias ==>
     x64_bytes_at m (W64 (1499029 + bias)) x64_copy_input /\
     x64_bytes_at m (W64 (1499032 + bias)) x64_copy_length /\
     x64_bytes_at m (W64 (1499035 + bias)) x64_read_base /\
     x64_bytes_at m (W64 (1499039 + bias)) x64_read_length`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_serial_at; x64_serial_text; X64_BYTES_AT_APPEND; X64_W64_SITE_OFFSET] THEN
  REWRITE_TAC[x64_copy_input; x64_copy_length; x64_read_base; x64_read_length; LENGTH_MAP; LENGTH] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN DISCH_THEN (fun h -> ACCEPT_TAC h));;

let X64_PHASE_A_SLICES = prove
 (`!m bias.
     x64_phase_a_at m bias ==>
     x64_bytes_at m (W64 (1498898 + bias)) x64_copy_input /\
     x64_bytes_at m (W64 (1498901 + bias)) x64_copy_length /\
     x64_bytes_at m (W64 (1498904 + bias)) x64_read_base12 /\
     x64_bytes_at m (W64 (1498908 + bias)) x64_copy_base12 /\
     x64_bytes_at m (W64 (1498911 + bias)) x64_read_length_bx /\
     x64_bytes_at m (W64 (1498916 + bias)) x64_copy_length_bx /\
     x64_bytes_at m (W64 (1498919 + bias)) x64_phase_a_call`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_phase_a_at; x64_phase_a_text; X64_BYTES_AT_APPEND; X64_W64_SITE_OFFSET] THEN
  REWRITE_TAC[x64_copy_input; x64_copy_length; x64_read_base12; x64_copy_base12;
              x64_read_length_bx; x64_copy_length_bx; x64_phase_a_call; x64_phase_a_disp; LENGTH_MAP; LENGTH] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN DISCH_THEN (fun h -> ACCEPT_TAC h));;

(* Decode lemmas for selectText, serialText, phaseAText *)
let X64_DECODE_READ_MODE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_read_mode tail) =
            SOME (XMov64 (XReg R13) (XRM (XMem (MK_addr RSP NONE (W64 32)))), 5)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_read_mode] THEN tail_decode_eval_rl);;
let X64_DECODE_NUM_LEA_PINS_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_lea_pins tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_lea_pins] THEN tail_decode_eval_rl);;
let X64_DECODE_EXTRA_LEA_PINS = prove
 (`!tail. x64_decode_extra (APPEND x64_lea_pins tail) = SOME (XLeaRip RDX (W64 (WORD64_MOD - 1486483)), 7)`,
  GEN_TAC THEN REWRITE_TAC[x64_lea_pins; WORD64_MOD] THEN extra_eval_rl);;
let X64_DECODE_NUM_PINS_LENGTH_NONE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_pins_length tail) = NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_pins_length] THEN tail_decode_eval_rl);;
let X64_DECODE_EXTRA_PINS_LENGTH = prove
 (`!tail. x64_decode_extra (APPEND x64_pins_length tail) = SOME (XImm32 RCX 1441908, 5)`,
  GEN_TAC THEN REWRITE_TAC[x64_pins_length] THEN extra_eval_rl);;
let X64_CALLER_FRESH_CMP_MODE = prove
 (`!p tail. x64_caller_fresh p (APPEND x64_cmp_mode tail)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_caller_fresh; x64_close_fresh; x64_map_fresh; x64_cmp_mode] THEN
  REPEAT CONJ_TAC THENL
   [tail_decode_eval_rl;
    extra_eval_rl;
    REWRITE_TAC[x64_decode_dec64; MAP; APPEND] THEN step_eval_rl [];
    REWRITE_TAC[x64_decode_test32; MAP; APPEND] THEN step_eval_rl [];
    REWRITE_TAC[x64_decode_dec32; MAP; APPEND] THEN step_eval_rl [];
    REWRITE_TAC[x64_decode_scalar; MAP; APPEND] THEN step_eval_rl [];
    REWRITE_TAC[x64_decode_close; MAP; APPEND] THEN step_eval_rl []]);;
let X64_DECODE_COMPARE_CMP_MODE = prove
 (`!tail. x64_decode_compare (APPEND x64_cmp_mode tail) = SOME (XCmp32 R13 (W64 2), 4)`,
  GEN_TAC THEN REWRITE_TAC[x64_decode_compare; x64_cmp_mode; MAP; APPEND] THEN
  step_eval_rl [x64_decode_rm; x64_rex_field; x64_middle_field] THEN
  step_eval_rl [x64_reg_of; ONE; x64_drop] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv_rl) THEN
  step_eval_rl [x64_reg_of; x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv_rl) THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rl) THEN
  step_eval_rl []);;
let X64_JL_SINGLE_TARGET = prove
 (`!p tail. x64_numeric_target p (APPEND x64_jl_single tail) = w64_add (w64_offset p 6) (W64 131)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_target; x64_jl_single; MAP; APPEND] THEN
  step_eval_rl [x64_displacement_target; x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rl) THEN
  step_eval_rl []);;
let X64_DECODE_JL_SINGLE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_jl_single tail) = SOME (XJumpIf CL [], 6)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_jl_single; MAP; APPEND] THEN
  step_eval_rl [x64_decode_at; x64_relative_cond; x64_decode_cond; x64_relative;
                x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV el_num_conv_rl) THEN REWRITE_TAC[] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rl) THEN
  step_eval_rl [] THEN
  SUBGOAL_THEN `x64_numeric_target p (CONS (B8 15) (CONS (B8 140) (CONS (B8 131) (CONS (B8 0) (CONS (B8 0) (CONS (B8 0) tail)))))) = w64_add (w64_offset p 6) (W64 131)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_jl_single; MAP; APPEND] (SPECL [`p:word64`; `tail:byte8 list`] X64_JL_SINGLE_TARGET));
    REWRITE_TAC[]]);;

let X64_DECODE_COPY_INPUT = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_copy_input tail) = SOME (XMov64 (XReg RDI) (XRM (XReg R15)), 3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_copy_input] THEN tail_decode_eval_rl);;
let X64_DECODE_COPY_LENGTH = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_copy_length tail) = SOME (XMov64 (XReg RSI) (XRM (XReg R14)), 3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_copy_length] THEN tail_decode_eval_rl);;
let X64_DECODE_READ_BASE = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_read_base tail) =
            SOME (XMov64 (XReg R8) (XRM (XMem (MK_addr RSP NONE (W64 0)))), 4)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_read_base] THEN tail_decode_eval_rl);;
let X64_DECODE_READ_LENGTH = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_read_length tail) =
            SOME (XMov64 (XReg R9) (XRM (XMem (MK_addr RSP NONE (W64 8)))), 5)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_read_length] THEN tail_decode_eval_rl);;
let X64_DECODE_READ_BASE12 = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_read_base12 tail) =
            SOME (XMov64 (XReg R12) (XRM (XMem (MK_addr RSP NONE (W64 0)))), 4)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_read_base12] THEN tail_decode_eval_rl);;
let X64_DECODE_COPY_BASE12 = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_copy_base12 tail) = SOME (XMov64 (XReg R8) (XRM (XReg R12)), 3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_copy_base12] THEN tail_decode_eval_rl);;
let X64_DECODE_READ_LENGTH_BX = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_read_length_bx tail) =
            SOME (XMov64 (XReg RBX) (XRM (XMem (MK_addr RSP NONE (W64 8)))), 5)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_read_length_bx] THEN tail_decode_eval_rl);;
let X64_DECODE_COPY_LENGTH_BX = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_copy_length_bx tail) = SOME (XMov64 (XReg R9) (XRM (XReg RBX)), 3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_copy_length_bx] THEN tail_decode_eval_rl);;
let X64_PHASE_A_CALL_TARGET = prove
 (`!p tail. x64_numeric_target p (APPEND x64_phase_a_call tail) = w64_add (w64_offset p 5) (W64 1552)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_target; x64_phase_a_call; x64_phase_a_disp; MAP; APPEND] THEN
  step_eval_rl [x64_displacement_target; x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rl) THEN
  step_eval_rl []);;
let X64_DECODE_PHASE_A_CALL = prove
 (`!p tail. x64_numeric_decode p (APPEND x64_phase_a_call tail) = SOME (XCall [], 5)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_numeric_decode; x64_phase_a_call; x64_phase_a_disp; MAP; APPEND] THEN
  step_eval_rl [x64_decode_at; x64_relative; x64_signed_le_w64; WORD64_MOD] THEN
  CONV_TAC (ONCE_DEPTH_CONV unsigned_le_conv_rl) THEN
  step_eval_rl [] THEN
  SUBGOAL_THEN `x64_numeric_target p (CONS (B8 232) (CONS (B8 16) (CONS (B8 6) (CONS (B8 0) (CONS (B8 0) tail))))) = w64_add (w64_offset p 5) (W64 1552)` SUBST1_TAC THENL
   [ACCEPT_TAC (REWRITE_RULE[x64_phase_a_call; x64_phase_a_disp; MAP; APPEND] (SPECL [`p:word64`; `tail:byte8 list`] X64_PHASE_A_CALL_TARGET));
    REWRITE_TAC[]]);;

(* Caller mode-select and argument-staging states (`X64CallerSelect` & `X64CallerArguments`) *)
let x64_with_pins = new_definition
 `x64_with_pins (bias:num) (d:x64_data) (mode:word64) : x64_data =
    x64_set_reg (x64_set_reg (x64_set_reg d R13 mode) RDX (W64 (12400 + bias))) RCX (W64 1441908)`;;

let x64_selected_mode = new_definition
 `x64_selected_mode (bias:num) (d:x64_data) (mode:word64) : x64_data =
    x64_set_flags (x64_with_pins bias d mode) (x64_cmp_flags32 (x64_lo32 (U64 mode)) (x64_lo32 2))`;;

let x64_copied_input = new_definition
 `x64_copied_input (d:x64_data) : x64_data =
    x64_set_reg (x64_set_reg d RDI (x64_regs d R15)) RSI (x64_regs d R14)`;;

let x64_serial_args = new_definition
 `x64_serial_args (d:x64_data) (region:word64) (len:word64) : x64_data =
    x64_set_reg (x64_set_reg (x64_copied_input d) R8 region) R9 len`;;

let x64_phase_a_args = new_definition
 `x64_phase_a_args (d:x64_data) (region:word64) (len:word64) : x64_data =
    x64_set_reg (x64_set_reg (x64_set_reg (x64_set_reg (x64_copied_input d) R12 region) R8 region) RBX len) R9 len`;;

let x64_before_serial  = new_definition `x64_before_serial  bias d mode region len = x64_serial_args  (x64_selected_mode bias d mode) region len`;;
let x64_before_phase_a = new_definition `x64_before_phase_a bias d mode region len = x64_phase_a_args (x64_selected_mode bias d mode) region len`;;

let x64_caller_args = new_definition
 `x64_caller_args (bias:num) (d:x64_data) (mode:word64) (region:word64) (len:word64) (next:x64_data) <=>
    x64_regs next RDI = x64_regs d R15 /\
    x64_regs next RSI = x64_regs d R14 /\
    x64_regs next RDX = W64 (12400 + bias) /\
    x64_regs next RCX = W64 1441908 /\
    x64_regs next R8 = region /\
    x64_regs next R9 = len /\
    x64_regs next R13 = mode /\
    x64_regs next RSP = x64_regs d RSP /\
    x64_dmem next = x64_dmem d`;;

let x64_call_args = new_definition
 `x64_call_args (bias:num) (sp:num) (mode:word64) (size:word64) (ptr:word64) (base:word64) (target:word64) (d:x64_data) <=>
    x64_regs d RDI = ptr /\
    x64_regs d RSI = size /\
    x64_regs d RDX = W64 (12400 + bias) /\
    x64_regs d RCX = W64 1441908 /\
    x64_regs d R8 = base /\
    x64_regs d R9 = W64 x64_region_size /\
    x64_regs d R13 = mode /\
    x64_regs d RSP = W64 sp /\
    x64_load 8 (x64_dmem d) (x64_regs d RSP) = SOME (U64 target)`;;

(* 5-step concrete mode select (`X64CallerSelect.choose_checker`: `1498871 -> 1499029` or `1498898`) *)
let X64_CALLER_CHOOSE_CHECKER = prove
 (`!bias d mode Q.
     x64_select_at (x64_dmem d) bias /\
     x64_slot d 32 mode /\
     Q (MK_x64_state (x64_selected_mode bias d mode)
          (W64 ((if x64_sequential_mode mode then 1499029 else 1498898) + bias))) ==>
     x64_terminates x64_caller_step Q (MK_x64_state d (W64 (1498871 + bias)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_slot] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (MATCH_MP X64_SELECT_SLICES (ASSUME `x64_select_at (x64_dmem d) bias`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* Step 1: mov r13, [rsp+32] *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_CALLER_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_CALLER_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r1. x64_current_bytes (x64_dmem d) (W64 (1498871 + bias)) 15 = APPEND x64_read_mode r1`
    (X_CHOOSE_THEN `r1:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[x64_read_mode; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_READ_MODE; x64_interp_all; x64_read_op_all; x64_read_rm_all;
                  x64_read_mem_all; x64_eval_addr; X64_WRITE_REG64; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `W64 (U64 (x64_regs d RSP) + U64 (W64 32) + 0) = w64_offset (x64_regs d RSP) 32` SUBST1_TAC THENL
   [REWRITE_TAC[w64_offset; w64_add; ADD_CLAUSES; U64_W64; WORD64_MOD] THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN REWRITE_TAC[ADD_CLAUSES]; ALL_TAC] THEN
  ASM_REWRITE_TAC[W64_U64] THEN
  ABBREV_TAC `m1 = x64_set_reg d R13 mode` THEN
  (* Step 2: lea rdx, [rip - 1486483] -> 12400 + bias *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_CALLER_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_CALLER_STEP_LIFT_OUTPUT THEN
  SUBGOAL_THEN `?r2. x64_current_bytes (x64_dmem m1) (W64 (1498876 + bias)) 15 = APPEND x64_lea_pins r2`
    (X_CHOOSE_THEN `r2:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "m1" THEN REWRITE_TAC[x64_set_reg; x64_dmem] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_lea_pins; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_LEA_PINS_NONE; X64_DECODE_EXTRA_LEA_PINS;
                  x64_run_extra_all; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `w64_add (W64 (1498883 + bias)) (W64 (WORD64_MOD - 1486483)) = W64 (12400 + bias)` SUBST1_TAC THENL
   [MATCH_MP_TAC X64_REL_SUB_SITE THEN REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  ABBREV_TAC `m2 = x64_set_reg m1 RDX (W64 (12400 + bias))` THEN
  (* Step 3: mov ecx, 1441908 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_CALLER_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_CALLER_STEP_LIFT_OUTPUT THEN
  SUBGOAL_THEN `?r3. x64_current_bytes (x64_dmem m2) (W64 (1498883 + bias)) 15 = APPEND x64_pins_length r3`
    (X_CHOOSE_THEN `r3:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "m2" THEN EXPAND_TAC "m1" THEN REWRITE_TAC[x64_set_reg; x64_dmem] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_pins_length; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_output_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_NUM_PINS_LENGTH_NONE; X64_DECODE_EXTRA_PINS_LENGTH;
                  x64_run_extra_all; x64_lo32; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `x64_set_reg m2 RCX (W64 1441908) = x64_with_pins bias d mode` SUBST1_TAC THENL
   [EXPAND_TAC "m2" THEN EXPAND_TAC "m1" THEN REWRITE_TAC[x64_with_pins]; ALL_TAC] THEN
  (* Step 4: cmp r13d, 2 (caller_step!) *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_CALLER_STEP_MONO; ALL_TAC] THEN
  REWRITE_TAC[x64_caller_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN DISJ2_TAC THEN
  SUBGOAL_THEN `?r4. x64_current_bytes (x64_dmem (x64_with_pins bias d mode)) (W64 (1498888 + bias)) 15 = APPEND x64_cmp_mode r4`
    (X_CHOOSE_THEN `r4:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [REWRITE_TAC[x64_with_pins; x64_set_reg; x64_dmem] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_cmp_mode; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[X64_CALLER_FRESH_CMP_MODE; X64_DECODE_COMPARE_CMP_MODE;
                  x64_run_extra_all; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `x64_regs (x64_with_pins bias d mode) R13 = mode /\ U64 (W64 2) = 2` (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[x64_with_pins; x64_set_reg; x64_regs; put_reg; distinctness "reg16"; U64_W64; WORD64_MOD] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM x64_selected_mode] THEN
  (* Step 5: jl +131 -> 1499029 + bias if sequential else 1498898 + bias *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_CALLER_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_CALLER_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r5. x64_current_bytes (x64_dmem (x64_selected_mode bias d mode)) (W64 (1498892 + bias)) 15 = APPEND x64_jl_single r5`
    (X_CHOOSE_THEN `r5:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [REWRITE_TAC[x64_selected_mode; x64_with_pins; x64_set_flags; x64_set_reg; x64_dmem] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_jl_single; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_JL_SINGLE; X64_JL_SINGLE_TARGET; x64_interp_all;
                  X64_W64_SITE_OFFSET; W64_ADD_W64] THEN
  CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN `(1498898 + bias) + 131 = 1499029 + bias` SUBST1_TAC THENL
   [SUBGOAL_THEN `(1498898 + bias) + 131 = (1498898 + 131) + bias` SUBST1_TAC THENL
     [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_test_cond CL (x64_stat (x64_selected_mode bias d mode)) <=> x64_sequential_mode mode` SUBST1_TAC THENL
   [REWRITE_TAC[x64_selected_mode; x64_set_flags; x64_stat; X64_SIGNED_MODE]; ALL_TAC] THEN
  COND_CASES_TAC THEN MATCH_MP_TAC X64_TERMINATES_BASE THEN
  UNDISCH_TAC `(Q:x64_state->bool) (MK_x64_state (x64_selected_mode bias d mode) (W64 ((if x64_sequential_mode mode then 1499029 else 1498898) + bias)))` THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC);;

(* 2-step shared input-argument copy helper (`X64CallerArguments.input_args`) *)
let X64_CALLER_INPUT_ARGS = prove
 (`!bias p q k d Q.
     p + 3 = q /\ q + 3 = k /\
     x64_bytes_at (x64_dmem d) (W64 (p + bias)) x64_copy_input /\
     x64_bytes_at (x64_dmem d) (W64 (q + bias)) x64_copy_length /\
     Q (MK_x64_state (x64_copied_input d) (W64 (k + bias))) ==>
     x64_terminates x64_caller_step Q (MK_x64_state d (W64 (p + bias)))`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* Step 1: mov rdi, r15 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_CALLER_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_CALLER_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r1. x64_current_bytes (x64_dmem d) (W64 (p + bias)) 15 = APPEND x64_copy_input r1`
    (X_CHOOSE_THEN `r1:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[x64_copy_input; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_COPY_INPUT; x64_interp_all; x64_read_op_all; X64_READ_REG64;
                  X64_WRITE_REG64; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ABBREV_TAC `a = x64_set_reg d RDI (x64_regs d R15)` THEN
  (* Step 2: mov rsi, r14 *)
  MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_CALLER_STEP_MONO; ALL_TAC] THEN
  MATCH_MP_TAC X64_CALLER_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
  SUBGOAL_THEN `?r2. x64_current_bytes (x64_dmem a) (W64 (q + bias)) 15 = APPEND x64_copy_length r2`
    (X_CHOOSE_THEN `r2:byte8 list` ASSUME_TAC) THENL
   [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
     [EXPAND_TAC "a" THEN REWRITE_TAC[x64_set_reg; x64_dmem] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_copy_length; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[X64_DECODE_COPY_LENGTH; x64_interp_all; x64_read_op_all; X64_READ_REG64;
                  X64_WRITE_REG64; X64_W64_SITE_OFFSET] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  SUBGOAL_THEN `x64_set_reg a RSI (x64_regs a R14) = x64_copied_input d` SUBST1_TAC THENL
   [EXPAND_TAC "a" THEN REWRITE_TAC[x64_copied_input; x64_set_reg; x64_regs; put_reg; distinctness "reg16"];
    ALL_TAC] THEN
  MATCH_MP_TAC X64_TERMINATES_BASE THEN FIRST_ASSUM ACCEPT_TAC);;

(* 9-step serial arm: `1498871 + bias -> x64_call_pc bias` (`X64CallerArguments.to_serial`) *)
let X64_CALLER_TO_SERIAL = prove
 (`!bias d mode region len.
     x64_select_at (x64_dmem d) bias /\
     x64_serial_at (x64_dmem d) bias /\
     x64_slot d 32 mode /\
     x64_slot d 0 region /\
     x64_slot d 8 len /\
     x64_sequential_mode mode ==>
     let next = x64_before_serial bias d mode region len in
     x64_terminates x64_caller_step
       (\u. u = MK_x64_state next (x64_call_pc bias))
       (MK_x64_state d (W64 (1498871 + bias))) /\
     x64_caller_args bias d mode region len next`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC X64_TERMINATES_IDEM THEN MATCH_MP_TAC X64_CALLER_CHOOSE_CHECKER THEN EXISTS_TAC `mode:word64` THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `sel = x64_selected_mode bias d mode` THEN
    SUBGOAL_THEN `x64_dmem sel = x64_dmem d /\ x64_regs sel RSP = x64_regs d RSP` (CONJUNCTS_THEN ASSUME_TAC) THENL
     [EXPAND_TAC "sel" THEN REWRITE_TAC[x64_selected_mode; x64_with_pins; x64_set_flags; x64_set_reg;
                                        x64_dmem; x64_regs; put_reg; distinctness "reg16"];
      ALL_TAC] THEN
    MP_TAC (MATCH_MP X64_SERIAL_SLICES (ASSUME `x64_serial_at (x64_dmem d) bias`)) THEN
    DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    MATCH_MP_TAC X64_TERMINATES_IDEM THEN MATCH_MP_TAC X64_CALLER_INPUT_ARGS THEN EXISTS_TAC `1499032` THEN EXISTS_TAC `1499035` THEN
    REPEAT CONJ_TAC THEN TRY (CONV_TAC NUM_REDUCE_CONV THEN NO_TAC) THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    ABBREV_TAC `cp = x64_copied_input sel` THEN
    (* Step 3: mov r8, [rsp] *)
    MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_CALLER_STEP_MONO; ALL_TAC] THEN
    MATCH_MP_TAC X64_CALLER_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
    SUBGOAL_THEN `?r3. x64_current_bytes (x64_dmem cp) (W64 (1499035 + bias)) 15 = APPEND x64_read_base r3`
      (X_CHOOSE_THEN `r3:byte8 list` ASSUME_TAC) THENL
     [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
       [EXPAND_TAC "cp" THEN REWRITE_TAC[x64_copied_input; x64_set_reg; x64_dmem] THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[x64_read_base; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    ASM_REWRITE_TAC[X64_DECODE_READ_BASE; x64_interp_all; x64_read_op_all; x64_read_rm_all;
                    x64_read_mem_all; x64_eval_addr; X64_WRITE_REG64; X64_W64_SITE_OFFSET] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
    SUBGOAL_THEN `x64_dmem cp = x64_dmem d /\ x64_regs cp RSP = x64_regs d RSP` (CONJUNCTS_THEN SUBST1_TAC) THENL
     [EXPAND_TAC "cp" THEN REWRITE_TAC[x64_copied_input; x64_set_reg; x64_dmem; x64_regs;
                                       put_reg; distinctness "reg16"] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `W64 (U64 (x64_regs d RSP) + U64 (W64 0) + 0) = w64_offset (x64_regs d RSP) 0` SUBST1_TAC THENL
     [REWRITE_TAC[w64_offset; w64_add; ADD_CLAUSES; U64_W64; WORD64_MOD] THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN REWRITE_TAC[ADD_CLAUSES]; ALL_TAC] THEN
    MP_TAC (REWRITE_RULE[x64_slot] (ASSUME `x64_slot d 0 region`)) THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[W64_U64] THEN
    ABBREV_TAC `rg = x64_set_reg cp R8 region` THEN
    (* Step 4: mov r9, [rsp+8] *)
    MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_CALLER_STEP_MONO; ALL_TAC] THEN
    MATCH_MP_TAC X64_CALLER_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
    SUBGOAL_THEN `?r4. x64_current_bytes (x64_dmem rg) (W64 (1499039 + bias)) 15 = APPEND x64_read_length r4`
      (X_CHOOSE_THEN `r4:byte8 list` ASSUME_TAC) THENL
     [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
       [EXPAND_TAC "rg" THEN EXPAND_TAC "cp" THEN REWRITE_TAC[x64_copied_input; x64_set_reg; x64_dmem] THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[x64_read_length; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    ASM_REWRITE_TAC[X64_DECODE_READ_LENGTH; x64_interp_all; x64_read_op_all; x64_read_rm_all;
                    x64_read_mem_all; x64_eval_addr; X64_WRITE_REG64; X64_W64_SITE_OFFSET] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
    SUBGOAL_THEN `x64_dmem rg = x64_dmem d /\ x64_regs rg RSP = x64_regs d RSP` (CONJUNCTS_THEN SUBST1_TAC) THENL
     [EXPAND_TAC "rg" THEN EXPAND_TAC "cp" THEN
      REWRITE_TAC[x64_copied_input; x64_set_reg; x64_dmem; x64_regs; put_reg; distinctness "reg16"] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `W64 (U64 (x64_regs d RSP) + U64 (W64 8) + 0) = w64_offset (x64_regs d RSP) 8` SUBST1_TAC THENL
     [REWRITE_TAC[w64_offset; w64_add; ADD_CLAUSES; U64_W64; WORD64_MOD] THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN REWRITE_TAC[ADD_CLAUSES]; ALL_TAC] THEN
    MP_TAC (REWRITE_RULE[x64_slot] (ASSUME `x64_slot d 8 len`)) THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[W64_U64] THEN
    MATCH_MP_TAC X64_TERMINATES_BASE THEN BETA_TAC THEN
    EXPAND_TAC "rg" THEN EXPAND_TAC "cp" THEN EXPAND_TAC "sel" THEN
    REWRITE_TAC[x64_before_serial; x64_serial_args; x64_call_pc];
    (* x64_caller_args *)
    REWRITE_TAC[x64_caller_args; x64_before_serial; x64_serial_args; x64_copied_input;
                x64_selected_mode; x64_with_pins; x64_set_flags; x64_set_reg;
                x64_dmem; x64_regs; put_reg; distinctness "reg16"]]);;

(* 12-step Phase-A arm: `1498871 + bias -> 1500476 + bias` (`X64CallerArguments.to_phase_a`) *)
let X64_CALLER_TO_PHASE_A = prove
 (`!bias d mode region len.
     x64_select_at (x64_dmem d) bias /\
     x64_phase_a_at (x64_dmem d) bias /\
     x64_slot d 32 mode /\
     x64_slot d 0 region /\
     x64_slot d 8 len /\
     ~(x64_sequential_mode mode) /\
     (?old. x64_load 8 (x64_dmem d) (x64_call_sp d) = SOME old) ==>
     let next = x64_before_phase_a bias d mode region len in
     let entry = x64_call_state next (W64 (1498924 + bias)) in
     x64_terminates x64_caller_step
       (\u. u = MK_x64_state entry (W64 (1500476 + bias)))
       (MK_x64_state d (W64 (1498871 + bias))) /\
     x64_caller_args bias d mode region len next /\
     x64_regs entry R12 = region /\
     x64_regs entry RBX = len /\
     x64_load 8 (x64_dmem entry) (x64_regs entry RSP) = SOME (U64 (W64 (1498924 + bias)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `old:num` ASSUME_TAC))))))) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC X64_TERMINATES_IDEM THEN MATCH_MP_TAC X64_CALLER_CHOOSE_CHECKER THEN EXISTS_TAC `mode:word64` THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `sel = x64_selected_mode bias d mode` THEN
    SUBGOAL_THEN `x64_dmem sel = x64_dmem d /\ x64_regs sel RSP = x64_regs d RSP` (CONJUNCTS_THEN ASSUME_TAC) THENL
     [EXPAND_TAC "sel" THEN REWRITE_TAC[x64_selected_mode; x64_with_pins; x64_set_flags; x64_set_reg;
                                        x64_dmem; x64_regs; put_reg; distinctness "reg16"];
      ALL_TAC] THEN
    MP_TAC (MATCH_MP X64_PHASE_A_SLICES (ASSUME `x64_phase_a_at (x64_dmem d) bias`)) THEN
    DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    MATCH_MP_TAC X64_TERMINATES_IDEM THEN MATCH_MP_TAC X64_CALLER_INPUT_ARGS THEN EXISTS_TAC `1498901` THEN EXISTS_TAC `1498904` THEN
    REPEAT CONJ_TAC THEN TRY (CONV_TAC NUM_REDUCE_CONV THEN NO_TAC) THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    ABBREV_TAC `cp = x64_copied_input sel` THEN
    (* Step 3: mov r12, [rsp] *)
    MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_CALLER_STEP_MONO; ALL_TAC] THEN
    MATCH_MP_TAC X64_CALLER_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
    SUBGOAL_THEN `?r3. x64_current_bytes (x64_dmem cp) (W64 (1498904 + bias)) 15 = APPEND x64_read_base12 r3`
      (X_CHOOSE_THEN `r3:byte8 list` ASSUME_TAC) THENL
     [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
       [EXPAND_TAC "cp" THEN REWRITE_TAC[x64_copied_input; x64_set_reg; x64_dmem] THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[x64_read_base12; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    ASM_REWRITE_TAC[X64_DECODE_READ_BASE12; x64_interp_all; x64_read_op_all; x64_read_rm_all;
                    x64_read_mem_all; x64_eval_addr; X64_WRITE_REG64; X64_W64_SITE_OFFSET] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
    SUBGOAL_THEN `x64_dmem cp = x64_dmem d /\ x64_regs cp RSP = x64_regs d RSP` (CONJUNCTS_THEN SUBST1_TAC) THENL
     [EXPAND_TAC "cp" THEN REWRITE_TAC[x64_copied_input; x64_set_reg; x64_dmem; x64_regs; put_reg; distinctness "reg16"] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `W64 (U64 (x64_regs d RSP) + U64 (W64 0) + 0) = w64_offset (x64_regs d RSP) 0` SUBST1_TAC THENL
     [REWRITE_TAC[w64_offset; w64_add; ADD_CLAUSES; U64_W64; WORD64_MOD] THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN REWRITE_TAC[ADD_CLAUSES]; ALL_TAC] THEN
    MP_TAC (REWRITE_RULE[x64_slot] (ASSUME `x64_slot d 0 region`)) THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[W64_U64] THEN
    ABBREV_TAC `p1 = x64_set_reg cp R12 region` THEN
    (* Step 4: mov r8, r12 *)
    MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_CALLER_STEP_MONO; ALL_TAC] THEN
    MATCH_MP_TAC X64_CALLER_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
    SUBGOAL_THEN `?r4. x64_current_bytes (x64_dmem p1) (W64 (1498908 + bias)) 15 = APPEND x64_copy_base12 r4`
      (X_CHOOSE_THEN `r4:byte8 list` ASSUME_TAC) THENL
     [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
       [EXPAND_TAC "p1" THEN EXPAND_TAC "cp" THEN REWRITE_TAC[x64_copied_input; x64_set_reg; x64_dmem] THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[x64_copy_base12; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    ASM_REWRITE_TAC[X64_DECODE_COPY_BASE12; x64_interp_all; x64_read_op_all; X64_READ_REG64;
                    X64_WRITE_REG64; X64_W64_SITE_OFFSET] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
    SUBGOAL_THEN `x64_regs p1 R12 = region` SUBST1_TAC THENL [EXPAND_TAC "p1" THEN REWRITE_TAC[X64_REGS_SET_REG]; ALL_TAC] THEN
    ABBREV_TAC `p2 = x64_set_reg p1 R8 region` THEN
    (* Step 5: mov rbx, [rsp+8] *)
    MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_CALLER_STEP_MONO; ALL_TAC] THEN
    MATCH_MP_TAC X64_CALLER_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
    SUBGOAL_THEN `?r5. x64_current_bytes (x64_dmem p2) (W64 (1498911 + bias)) 15 = APPEND x64_read_length_bx r5`
      (X_CHOOSE_THEN `r5:byte8 list` ASSUME_TAC) THENL
     [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
       [EXPAND_TAC "p2" THEN EXPAND_TAC "p1" THEN EXPAND_TAC "cp" THEN
        REWRITE_TAC[x64_copied_input; x64_set_reg; x64_dmem] THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[x64_read_length_bx; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    ASM_REWRITE_TAC[X64_DECODE_READ_LENGTH_BX; x64_interp_all; x64_read_op_all; x64_read_rm_all;
                    x64_read_mem_all; x64_eval_addr; X64_WRITE_REG64; X64_W64_SITE_OFFSET] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
    SUBGOAL_THEN `x64_dmem p2 = x64_dmem d /\ x64_regs p2 RSP = x64_regs d RSP` (CONJUNCTS_THEN SUBST1_TAC) THENL
     [EXPAND_TAC "p2" THEN EXPAND_TAC "p1" THEN EXPAND_TAC "cp" THEN
      REWRITE_TAC[x64_copied_input; x64_set_reg; x64_dmem; x64_regs; put_reg; distinctness "reg16"] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `W64 (U64 (x64_regs d RSP) + U64 (W64 8) + 0) = w64_offset (x64_regs d RSP) 8` SUBST1_TAC THENL
     [REWRITE_TAC[w64_offset; w64_add; ADD_CLAUSES; U64_W64; WORD64_MOD] THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN REWRITE_TAC[ADD_CLAUSES]; ALL_TAC] THEN
    MP_TAC (REWRITE_RULE[x64_slot] (ASSUME `x64_slot d 8 len`)) THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[W64_U64] THEN
    ABBREV_TAC `p3 = x64_set_reg p2 RBX len` THEN
    (* Step 6: mov r9, rbx *)
    MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_CALLER_STEP_MONO; ALL_TAC] THEN
    MATCH_MP_TAC X64_CALLER_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
    SUBGOAL_THEN `?r6. x64_current_bytes (x64_dmem p3) (W64 (1498916 + bias)) 15 = APPEND x64_copy_length_bx r6`
      (X_CHOOSE_THEN `r6:byte8 list` ASSUME_TAC) THENL
     [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
       [EXPAND_TAC "p3" THEN EXPAND_TAC "p2" THEN EXPAND_TAC "p1" THEN EXPAND_TAC "cp" THEN
        REWRITE_TAC[x64_copied_input; x64_set_reg; x64_dmem] THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[x64_copy_length_bx; LENGTH_MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    ASM_REWRITE_TAC[X64_DECODE_COPY_LENGTH_BX; x64_interp_all; x64_read_op_all; X64_READ_REG64;
                    X64_WRITE_REG64; X64_W64_SITE_OFFSET] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
    SUBGOAL_THEN `x64_set_reg p3 R9 (x64_regs p3 RBX) = x64_before_phase_a bias d mode region len` SUBST1_TAC THENL
     [EXPAND_TAC "p3" THEN EXPAND_TAC "p2" THEN EXPAND_TAC "p1" THEN EXPAND_TAC "cp" THEN EXPAND_TAC "sel" THEN
      REWRITE_TAC[x64_before_phase_a; x64_phase_a_args; X64_REGS_SET_REG]; ALL_TAC] THEN
    (* Step 7: call +1552 -> 1500476 + bias *)
    MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_CALLER_STEP_MONO; ALL_TAC] THEN
    MATCH_MP_TAC X64_CALLER_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
    SUBGOAL_THEN `?r7. x64_current_bytes (x64_dmem (x64_before_phase_a bias d mode region len)) (W64 (1498919 + bias)) 15 = APPEND x64_phase_a_call r7`
      (X_CHOOSE_THEN `r7:byte8 list` ASSUME_TAC) THENL
     [MATCH_MP_TAC X64_CURRENT_BYTES_PREFIX THEN CONJ_TAC THENL
       [REWRITE_TAC[x64_before_phase_a; x64_phase_a_args; x64_copied_input; x64_selected_mode;
                    x64_with_pins; x64_set_flags; x64_set_reg; x64_dmem] THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[x64_phase_a_call; x64_phase_a_disp; MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    REWRITE_TAC[x64_numeric_step; x64_machine; x64_pc; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    ASM_REWRITE_TAC[X64_DECODE_PHASE_A_CALL; X64_PHASE_A_CALL_TARGET; x64_interp_all;
                    X64_W64_SITE_OFFSET; W64_ADD_W64; LET_DEF; LET_END_DEF] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
    REWRITE_TAC[x64_write_mem_all; X64_DMEM_SET_REG; GSYM x64_call_sp] THEN
    CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    SUBGOAL_THEN `x64_dmem (x64_before_phase_a bias d mode region len) = x64_dmem d /\
                  x64_call_sp (x64_before_phase_a bias d mode region len) = x64_call_sp d`
      (CONJUNCTS_THEN ASSUME_TAC) THENL
     [REWRITE_TAC[x64_before_phase_a; x64_phase_a_args; x64_copied_input; x64_selected_mode;
                  x64_with_pins; x64_call_sp; x64_set_flags; x64_set_reg; x64_dmem; x64_regs;
                  put_reg; distinctness "reg16"];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(1498924 + bias) + 1552 = 1500476 + bias` SUBST1_TAC THENL
     [SUBGOAL_THEN `(1498924 + bias) + 1552 = (1498924 + 1552) + bias` SUBST1_TAC THENL
       [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
        AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    MATCH_MP_TAC X64_TERMINATES_BASE THEN BETA_TAC THEN
    REWRITE_TAC[x64_call_state] THEN ASM_REWRITE_TAC[];
    (* x64_caller_args *)
    REWRITE_TAC[x64_caller_args; x64_before_phase_a; x64_phase_a_args; x64_copied_input;
                x64_selected_mode; x64_with_pins; x64_set_flags; x64_set_reg;
                x64_dmem; x64_regs; put_reg; distinctness "reg16"];
    (* R12 = region *)
    REWRITE_TAC[X64_REGS_CALL_STATE; distinctness "reg16"; x64_before_phase_a; x64_phase_a_args;
                x64_copied_input; x64_selected_mode; x64_with_pins; x64_set_flags; x64_set_reg;
                x64_regs; put_reg; distinctness "reg16"];
    (* RBX = len *)
    REWRITE_TAC[X64_REGS_CALL_STATE; distinctness "reg16"; x64_before_phase_a; x64_phase_a_args;
                x64_copied_input; x64_selected_mode; x64_with_pins; x64_set_flags; x64_set_reg;
                x64_regs; put_reg; distinctness "reg16"];
    (* return word *)
    REWRITE_TAC[X64_CALL_RETURN_WORD]]);;

(* ------------------------------------------------------------------------- *)
(* Part 5: `X64MainRegionDispatch.v` & `X64MainRegionChain.v` Capstone       *)
(* ------------------------------------------------------------------------- *)
let X64_LOOP_KEPT_LOCAL = prove
 (`!sp d final i.
     sp + 48 < WORD64_MOD /\
     x64_call_sp d = W64 sp /\
     x64_loop_kept d final /\
     8 <= i /\ i <= 40 ==>
     x64_load 8 (x64_dmem final) (W64 (sp + i)) = x64_load 8 (x64_dmem d) (W64 (sp + i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_loop_kept] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
  MATCH_MP_TAC X64_LOAD_EXT THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN REWRITE_TAC[X64_W64_OFFSET_W64] THEN
  DISCH_THEN (fun heq ->
    MP_TAC (AP_TERM `U64` heq) THEN REWRITE_TAC[U64_W64] THEN
    SUBGOAL_THEN `(sp + i) + j < WORD64_MOD` ASSUME_TAC THENL
     [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 48` THEN CONJ_TAC THENL
       [REWRITE_TAC[GSYM ADD_ASSOC; LT_ADD_LCANCEL] THEN
        MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `40 + j` THEN CONJ_TAC THENL
         [ASM_REWRITE_TAC[LE_ADD_RCANCEL];
          SUBGOAL_THEN `48 = 40 + 8` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ASM_REWRITE_TAC[LT_ADD_LCANCEL]]];
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `sp + k < WORD64_MOD` ASSUME_TAC THENL
     [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 48` THEN CONJ_TAC THENL
       [REWRITE_TAC[LT_ADD_LCANCEL] THEN MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `8` THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MOD_LT] THEN DISCH_TAC THEN
    SUBGOAL_THEN `sp + k < (sp + i) + j` MP_TAC THENL
     [REWRITE_TAC[GSYM ADD_ASSOC; LT_ADD_LCANCEL] THEN
      MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `8` THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[LE_ADD]];
      ASM_REWRITE_TAC[LT_REFL]]));;

let X64_MAIN_REGION_DISPATCH = prove
 (`!bias sp mode size ptr base d final.
     sp + 48 < WORD64_MOD /\
     x64_caller_loaded (x64_dmem final) bias /\
     x64_loop_input sp mode size ptr base d /\
     x64_loop_live bias sp final /\
     x64_loop_kept d final ==>
     (x64_sequential_mode mode ==>
      ?out. x64_terminates x64_caller_step
              (\u. u = MK_x64_state out (x64_start_pc bias))
              (MK_x64_state final (W64 (1498871 + bias))) /\
            x64_call_args bias sp mode size ptr base (x64_return_pc bias) out /\
            x64_dmem out = x64_store 8 (x64_dmem final) (W64 sp) (U64 (x64_return_pc bias))) /\
     (~(x64_sequential_mode mode) ==>
      ?out. x64_terminates x64_caller_step
              (\u. u = MK_x64_state out (W64 (1500476 + bias)))
              (MK_x64_state final (W64 (1498871 + bias))) /\
            x64_call_args bias sp mode size ptr base (W64 (1498924 + bias)) out /\
            x64_dmem out = x64_store 8 (x64_dmem final) (W64 sp) (U64 (W64 (1498924 + bias))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_caller_loaded; x64_loop_input; x64_input_ready; x64_loop_live; x64_loop_space] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)
    (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))
      (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) ASSUME_TAC)))) THEN
  (* Recover all three local words + R14/R15/RSP in `final` *)
  MP_TAC (REWRITE_RULE[x64_loop_kept] (ASSUME `x64_loop_kept d final`)) THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `x64_slot final 32 mode /\ x64_slot final 0 base /\ x64_slot final 8 (W64 x64_region_size)`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
   [REWRITE_TAC[x64_slot] THEN ASM_REWRITE_TAC[X64_W64_OFFSET_W64; GSYM ADD_ASSOC] THEN
    CONV_TAC (ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN REWRITE_TAC[ADD_CLAUSES] THEN
    REPEAT CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS `x64_load 8 (x64_dmem d) (W64 (sp + 40))` THEN CONJ_TAC THENL
       [MATCH_MP_TAC X64_LOOP_KEPT_LOCAL THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
        FIRST_ASSUM ACCEPT_TAC];
      TRANS_TAC EQ_TRANS `x64_load 8 (x64_dmem d) (W64 (sp + 8))` THEN CONJ_TAC THENL
       [MATCH_MP_TAC X64_LOOP_KEPT_LOCAL THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
        UNDISCH_TAC `x64_slot d 0 base` THEN REWRITE_TAC[x64_slot; W64_OFFSET_0] THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC];
      TRANS_TAC EQ_TRANS `x64_load 8 (x64_dmem d) (W64 (sp + 16))` THEN CONJ_TAC THENL
       [MATCH_MP_TAC X64_LOOP_KEPT_LOCAL THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
        FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [(* Serial arm -> CALL ca_start (`X64_MAIN_CALL_STEP`) *)
    DISCH_TAC THEN
    MP_TAC (SPECL [`bias:num`; `final:x64_data`; `mode:word64`; `base:word64`; `W64 x64_region_size`]
      X64_CALLER_TO_SERIAL) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    ABBREV_TAC `next = x64_before_serial bias final mode base (W64 x64_region_size)` THEN
    MP_TAC (REWRITE_RULE[x64_caller_args] (ASSUME `x64_caller_args bias final mode base (W64 x64_region_size) next`)) THEN
    DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN `x64_call_sp next = W64 sp` ASSUME_TAC THENL
     [REWRITE_TAC[x64_call_sp] THEN ASM_REWRITE_TAC[X64_W64_SUB_8] THEN ASM_REWRITE_TAC[GSYM x64_call_sp]; ALL_TAC] THEN
    EXISTS_TAC `x64_call_state next (x64_return_pc bias)` THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC X64_TERMINATES_BIND THEN
      EXISTS_TAC `\u. u = MK_x64_state next (x64_call_pc bias)` THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `u:x64_state` THEN BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN
        MATCH_MP_TAC X64_TERMINATES_STEP THEN CONJ_TAC THENL
         [REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC X64_CALLER_STEP_MONO; ALL_TAC] THEN
        MATCH_MP_TAC X64_CALLER_STEP_LIFT_OUTPUT THEN MATCH_MP_TAC X64_OUTPUT_STEP_LIFT THEN
        MP_TAC (ASSUME `?v. x64_load 8 (x64_dmem final) (x64_call_sp final) = SOME v`) THEN
        DISCH_THEN (X_CHOOSE_THEN `old:num` ASSUME_TAC) THEN
        MATCH_MP_TAC (SPECL [`bias:num`; `next:x64_data`; `old:num`;
                             `x64_terminates x64_caller_step (\u. u = MK_x64_state (x64_call_state next (x64_return_pc bias)) (x64_start_pc bias))`]
                        X64_MAIN_CALL_STEP) THEN
        REPEAT CONJ_TAC THENL
         [ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[] THEN UNDISCH_TAC `x64_load 8 (x64_dmem final) (x64_call_sp final) = SOME old` THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC;
          MATCH_MP_TAC X64_TERMINATES_BASE THEN BETA_TAC THEN REFL_TAC]];
      REWRITE_TAC[x64_call_args; X64_REGS_CALL_STATE; X64_CALL_STACK; X64_CALL_RETURN_WORD; distinctness "reg16"] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[x64_call_state; x64_set_mem; x64_dmem] THEN ASM_REWRITE_TAC[]];
    (* Phase-A arm -> CALL 1500476 + bias *)
    DISCH_TAC THEN
    MP_TAC (SPECL [`bias:num`; `final:x64_data`; `mode:word64`; `base:word64`; `W64 x64_region_size`]
      X64_CALLER_TO_PHASE_A) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    ABBREV_TAC `next = x64_before_phase_a bias final mode base (W64 x64_region_size)` THEN
    MP_TAC (REWRITE_RULE[x64_caller_args] (ASSUME `x64_caller_args bias final mode base (W64 x64_region_size) next`)) THEN
    DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN `x64_call_sp next = W64 sp` ASSUME_TAC THENL
     [REWRITE_TAC[x64_call_sp] THEN ASM_REWRITE_TAC[X64_W64_SUB_8] THEN ASM_REWRITE_TAC[GSYM x64_call_sp]; ALL_TAC] THEN
    EXISTS_TAC `x64_call_state next (W64 (1498924 + bias))` THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[x64_call_args; X64_REGS_CALL_STATE; X64_CALL_STACK; X64_CALL_RETURN_WORD; distinctness "reg16"] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[x64_call_state; x64_set_mem; x64_dmem] THEN ASM_REWRITE_TAC[]]]);;

(* `X64MainRegionChain.from_close`: close return -> region mmap request *)
let X64_MAIN_REGION_FROM_CLOSE = prove
 (`!mapped bias sp mode desc size ptr sent stop p.
     2642696 + bias <= sp /\
     sp + 48 < WORD64_MOD /\
     x64_setup_at (x64_dmem sent) bias /\
     x64_bytes_at (x64_dmem sent) (W64 (1493438 + bias)) (x64_saved_word (W64 x64_region_size)) /\
     x64_close_at_call mapped bias sp mode desc size ptr sent /\
     x64_close_frame bias sp sent stop p /\
     (mapped ==> x64_exit_at (x64_dmem sent) bias /\ (?x. x64_dmem stop (x64_mapped_indicator bias) = SOME x)) /\
     (?x. x64_load 8 (x64_dmem stop) (W64 (sp + 16)) = SOME x) ==>
     x64_terminates x64_caller_step
       (\u. x64_pc u = W64 (2633344 + bias) /\
            x64_region_request bias sp mode size ptr (x64_machine u) /\
            x64_dmem (x64_machine u) = x64_region_stores bias sp (x64_close_result_mem mapped bias (x64_dmem stop)))
       (MK_x64_state stop p)`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC (REWRITE_RULE[x64_close_frame] (ASSUME `x64_close_frame bias sp sent stop p`)) THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
  MATCH_MP_TAC X64_CALLER_TERMINATES_LIFT_CLOSE THEN
  MATCH_MP_TAC X64_TERMINATES_BIND THEN
  EXISTS_TAC `\u. x64_pc u = W64 (1498697 + bias) /\
                  x64_input_ready sp mode size ptr (x64_machine u) /\
                  x64_dmem (x64_machine u) = x64_close_result_mem mapped bias (x64_dmem stop) /\
                  (mapped ==> x64_dmem (x64_machine u) (x64_mapped_indicator bias) = SOME (B8 1))` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC (SPECL [`mapped:bool`; `bias:num`; `sp:num`; `mode:word64`; `desc:word64`;
                         `size:word64`; `ptr:word64`; `sent:x64_data`; `stop:x64_data`; `p:word64`]
                    X64_MAIN_CLOSE_RETURN) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `u0:x64_state` THEN BETA_TAC THEN
    DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN `u0 = MK_x64_state (x64_machine u0) (W64 (1498697 + bias))` SUBST1_TAC THENL
     [MP_TAC (ISPEC `u0:x64_state` (cases "x64_state")) THEN
      DISCH_THEN (X_CHOOSE_THEN `md:x64_data` (X_CHOOSE_THEN `mp:word64` SUBST_ALL_TAC)) THEN
      MP_TAC (ASSUME `x64_pc (MK_x64_state md mp) = W64 (1498697 + bias)`) THEN
      REWRITE_TAC[x64_machine; x64_pc] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `x64_setup_at (x64_dmem stop) bias` ASSUME_TAC THENL
     [REWRITE_TAC[x64_setup_at] THEN
      MATCH_MP_TAC (SPECL [`bias:num`; `sent:x64_data`; `stop:x64_data`; `p:word64`;
                           `1498697`; `x64_setup_text`] X64_RET_FRAME_PRESERVES_BELOW) THEN
      ASM_REWRITE_TAC[GSYM x64_setup_at; X64_LEN_SETUP_TEXT] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    SUBGOAL_THEN `x64_bytes_at (x64_dmem stop) (W64 (1493438 + bias)) (x64_saved_word (W64 x64_region_size))` ASSUME_TAC THENL
     [MATCH_MP_TAC (SPECL [`bias:num`; `sent:x64_data`; `stop:x64_data`; `p:word64`;
                           `1493438`; `x64_saved_word (W64 x64_region_size)`] X64_RET_FRAME_PRESERVES_BELOW) THEN
      ASM_REWRITE_TAC[X64_LEN_SAVED_WORD] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    SUBGOAL_THEN `2642696 + bias < WORD64_MOD` ASSUME_TAC THENL
     [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp:num` THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 48` THEN ASM_REWRITE_TAC[LE_ADD]];
      ALL_TAC] THEN
    SUBGOAL_THEN `x64_setup_at (x64_dmem (x64_machine u0)) bias` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[x64_close_result_mem] THEN COND_CASES_TAC THENL
       [REWRITE_TAC[x64_setup_at] THEN MATCH_MP_TAC X64_MARK_PRESERVES_BYTES_BELOW THEN
        ASM_REWRITE_TAC[GSYM x64_setup_at; X64_LEN_SETUP_TEXT] THEN CONV_TAC NUM_REDUCE_CONV;
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `x64_load 8 (x64_dmem (x64_machine u0)) (W64 (1493438 + bias)) = SOME (U64 (W64 x64_region_size))` ASSUME_TAC THENL
     [MATCH_MP_TAC X64_LOAD_SAVED_WORD THEN ASM_REWRITE_TAC[x64_close_result_mem] THEN COND_CASES_TAC THENL
       [MATCH_MP_TAC X64_MARK_PRESERVES_BYTES_BELOW THEN
        ASM_REWRITE_TAC[X64_LEN_SAVED_WORD] THEN CONV_TAC NUM_REDUCE_CONV;
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `?x. x64_load 8 (x64_dmem (x64_machine u0)) (W64 (sp + 16)) = SOME x` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[x64_close_result_mem] THEN COND_CASES_TAC THENL
       [SUBGOAL_THEN `x64_load 8 (x64_marked_mem bias (x64_dmem stop)) (W64 (sp + 16)) =
                      x64_load 8 (x64_dmem stop) (W64 (sp + 16))` SUBST1_TAC THENL
         [MATCH_MP_TAC X64_MARK_PRESERVES_STACK THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
          FIRST_ASSUM ACCEPT_TAC];
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBST1_TAC (SYM (ASSUME `x64_dmem (x64_machine u0) = x64_close_result_mem mapped bias (x64_dmem stop)`)) THEN
    MATCH_MP_TAC X64_MAIN_REGION_SEND THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* Full region-to-checker capstone (`X64MainRegionChain.to_checker`):
   region `mmap` return -> 180 `madvise` visits -> signed mode test -> checker `CALL`! *)
let x64_issued_checker = new_definition
 `x64_issued_checker (bias:num) (sp:num) (mode:word64) (size:word64) (ptr:word64) (base:num) (final:x64_data) <=>
    (x64_sequential_mode mode /\
     ?entry. x64_terminates x64_caller_step
               (\u. u = MK_x64_state entry (x64_start_pc bias))
               (MK_x64_state final (W64 (1498871 + bias))) /\
             x64_call_args bias sp mode size ptr (W64 base) (x64_return_pc bias) entry /\
             x64_dmem entry = x64_store 8 (x64_dmem final) (W64 sp) (U64 (x64_return_pc bias))) \/
    (~(x64_sequential_mode mode) /\
     ?entry. x64_terminates x64_caller_step
               (\u. u = MK_x64_state entry (W64 (1500476 + bias)))
               (MK_x64_state final (W64 (1498871 + bias))) /\
             x64_call_args bias sp mode size ptr (W64 base) (W64 (1498924 + bias)) entry /\
             x64_dmem entry = x64_store 8 (x64_dmem final) (W64 sp) (U64 (W64 (1498924 + bias))))`;;

let x64_region_code_loaded = new_definition
 `x64_region_code_loaded (m:word64->byte8 option) (bias:num) <=>
    x64_result_at m bias /\
    x64_entry_at m bias /\
    x64_bytes_at m (W64 (1493478 + bias)) (x64_saved_word (W64 180)) /\
    x64_bytes_at m (W64 (1493454 + bias)) (x64_saved_word (W64 68719476736)) /\
    x64_bytes_at m (W64 (1493446 + bias)) (x64_saved_word (W64 34359738368)) /\
    x64_loop_body_at m bias /\
    x64_caller_loaded m bias`;;

let X64_MAIN_REGION_TO_CHECKER = prove
 (`!act bias sp mode size ptr req reply q base.
     2642696 + bias <= sp /\
     sp + 48 < WORD64_MOD /\
     x64_region_code_loaded (x64_dmem req) bias /\
     x64_region_request bias sp mode size ptr req /\
     x64_region_frame bias sp req reply q /\
     x64_regs reply RAX = W64 base /\
     x64_region_fits base /\
     x64_loop_returns act bias base ==>
     x64_terminates x64_caller_step
       (\u. x64_pc u = W64 (1498752 + bias) /\
            x64_loop_input sp mode size ptr (W64 base) (x64_machine u) /\
            x64_dmem (x64_machine u) = x64_store 8 (x64_dmem reply) (W64 (sp + 8)) (U64 (W64 base)) /\
            (?first final.
               x64_terminates x64_caller_step
                 (\v. v = MK_x64_state first (W64 (2633440 + bias)))
                 (MK_x64_state (x64_machine u) (W64 (1498752 + bias))) /\
               x64_loop_visits act bias base 180 0 (x64_machine u) first final /\
               x64_loop_kept (x64_machine u) final /\
               x64_issued_checker bias sp mode size ptr base final))
       (MK_x64_state reply q)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x64_region_code_loaded; x64_loop_body_at; x64_caller_loaded] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))))) THEN
  MP_TAC (REWRITE_RULE[x64_region_frame; x64_close_frame] (ASSUME `x64_region_frame bias sp req reply q`)) THEN
  DISCH_THEN (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) (K ALL_TAC)) THEN
  SUBGOAL_THEN `~(W64 base = W64 (WORD64_MOD - 1))` ASSUME_TAC THENL
   [DISCH_THEN (fun heq ->
      MP_TAC (AP_TERM `U64` heq) THEN REWRITE_TAC[U64_W64] THEN
      MP_TAC (REWRITE_RULE[x64_region_fits; x64_region_size] (ASSUME `x64_region_fits base`)) THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `base < WORD64_MOD` ASSUME_TAC THENL
       [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `base + 6253472382992` THEN CONJ_TAC THENL
         [GEN_REWRITE_TAC LAND_CONV [GSYM ADD_0] THEN REWRITE_TAC[LT_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
          FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      SUBGOAL_THEN `WORD64_MOD - 1 < WORD64_MOD` ASSUME_TAC THENL
       [REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
      ASM_SIMP_TAC[MOD_LT] THEN DISCH_TAC THEN
      UNDISCH_TAC `base + 6253472382992 <= WORD64_MOD` THEN
      ASM_REWRITE_TAC[WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV);
    ALL_TAC] THEN
  SUBGOAL_THEN `x64_region_next_site (W64 base) = 1498752` ASSUME_TAC THENL
   [REWRITE_TAC[x64_region_next_site] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `sp + 8 < WORD64_MOD /\ (sp + 8) + 8 < WORD64_MOD` (CONJUNCTS_THEN ASSUME_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `sp + 48` THEN
    ASM_REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `2642696 + bias <= sp + 8` ASSUME_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `sp:num` THEN ASM_REWRITE_TAC[LE_ADD]; ALL_TAC] THEN
  (* Helper to transport any slice below 2642696 across ret_frame and store at sp+8 *)
  let keep_slice va len_th h_at =
    MATCH_MP_TAC X64_STORE_DISJOINT_BYTES_BELOW THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC (SPECL [`bias:num`; `req:x64_data`; `reply:x64_data`; `q:word64`; va;
                           rand (concl h_at)] X64_RET_FRAME_PRESERVES_BELOW) THEN
      ASM_REWRITE_TAC[h_at; len_th] THEN CONV_TAC NUM_REDUCE_CONV;
      REWRITE_TAC[len_th] THEN CONV_TAC NUM_REDUCE_CONV;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC] in
  MATCH_MP_TAC X64_CALLER_TERMINATES_LIFT_CLOSE THEN
  MATCH_MP_TAC X64_TERMINATES_BIND THEN
  EXISTS_TAC `\u. x64_pc u = W64 (x64_region_next_site (x64_regs reply RAX) + bias) /\
                  x64_loop_input sp mode size ptr (x64_regs reply RAX) (x64_machine u) /\
                  x64_dmem (x64_machine u) = x64_store 8 (x64_dmem reply) (W64 (sp + 8)) (U64 (x64_regs reply RAX))` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC (SPECL [`bias:num`; `sp:num`; `mode:word64`; `size:word64`; `ptr:word64`;
                         `req:x64_data`; `reply:x64_data`; `q:word64`] X64_MAIN_REGION_RETURN) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `u:x64_state` THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    MATCH_MP_TAC X64_TERMINATES_BASE THEN BETA_TAC THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    ABBREV_TAC `d = x64_machine u` THEN
    (* Transport all slices into `d` *)
    SUBGOAL_THEN `x64_entry_loaded (x64_dmem d) bias` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[x64_entry_loaded; x64_entry_at] THEN REPEAT CONJ_TAC THENL
       [keep_slice `1498752` X64_LEN_ENTRY_TEXT (REWRITE_RULE[x64_entry_at] (ASSUME `x64_entry_at (x64_dmem req) bias`));
        MATCH_MP_TAC X64_LOAD_SAVED_WORD THEN keep_slice `1493478` X64_LEN_SAVED_WORD (ASSUME `x64_bytes_at (x64_dmem req) (W64 (1493478 + bias)) (x64_saved_word (W64 180))`);
        MATCH_MP_TAC X64_LOAD_SAVED_WORD THEN keep_slice `1493454` X64_LEN_SAVED_WORD (ASSUME `x64_bytes_at (x64_dmem req) (W64 (1493454 + bias)) (x64_saved_word (W64 68719476736))`);
        MATCH_MP_TAC X64_LOAD_SAVED_WORD THEN keep_slice `1493446` X64_LEN_SAVED_WORD (ASSUME `x64_bytes_at (x64_dmem req) (W64 (1493446 + bias)) (x64_saved_word (W64 34359738368))`)];
      ALL_TAC] THEN
    SUBGOAL_THEN `x64_loop_body_at (x64_dmem d) bias` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[x64_loop_body_at; x64_advance_at; x64_hint_at] THEN REPEAT CONJ_TAC THENL
       [keep_slice `1498816` X64_LEN_UPDATE_TEXT (REWRITE_RULE[x64_advance_at] (ASSUME `x64_advance_at (x64_dmem req) bias`));
        keep_slice `1498827` X64_LEN_HINT_TEXT (REWRITE_RULE[x64_hint_at] (ASSUME `x64_hint_at (x64_dmem req) bias`));
        keep_slice `1499878` (prove (`LENGTH x64_out_return_accept = 1`, REWRITE_TAC[x64_out_return_accept; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV))
          (ASSUME `x64_bytes_at (x64_dmem req) (W64 (1499878 + bias)) x64_out_return_accept`)];
      ALL_TAC] THEN
    SUBGOAL_THEN `x64_loop_live bias sp d /\ x64_slot d 0 (W64 base)` (CONJUNCTS_THEN ASSUME_TAC) THENL
     [MP_TAC (REWRITE_RULE[x64_loop_input; x64_input_ready] (ASSUME `x64_loop_input sp mode size ptr (W64 base) d`)) THEN
      DISCH_THEN (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[x64_loop_live; x64_loop_space];
      ALL_TAC] THEN
    MP_TAC (SPECL [`act:x64_state->x64_state->bool`; `bias:num`; `sp:num`; `base:num`; `d:x64_data`]
      X64_MAIN_LOOP_ALL_SLOTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN (X_CHOOSE_THEN `first:x64_data` (X_CHOOSE_THEN `final:x64_data` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
    (* Transport caller_loaded from d to final via x64_loop_kept *)
    SUBGOAL_THEN `!va xs. x64_bytes_at (x64_dmem d) (W64 (va + bias)) xs /\ va + LENGTH xs <= 2642696 ==>
                          x64_bytes_at (x64_dmem final) (W64 (va + bias)) xs` ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN REWRITE_TAC[X64_BYTES_AT_INDEX] THEN
      DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC (REWRITE_RULE[x64_loop_kept] (ASSUME `x64_loop_kept d final`)) THEN
      DISCH_THEN (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC) (fun hsame ->
        SUBGOAL_THEN `x64_dmem final (w64_offset (W64 (va + bias)) i) = x64_dmem d (w64_offset (W64 (va + bias)) i)` SUBST1_TAC THENL
         [MATCH_MP_TAC hsame THEN
          MP_TAC (REWRITE_RULE[x64_loop_live] (ASSUME `x64_loop_live bias sp d`)) THEN
          DISCH_THEN (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 SUBST1_TAC (K ALL_TAC))) THEN
          X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[X64_W64_OFFSET_W64] THEN
          DISCH_THEN (fun heq ->
            MP_TAC (AP_TERM `U64` heq) THEN REWRITE_TAC[U64_W64] THEN
            SUBGOAL_THEN `(va + bias) + i < sp + j` ASSUME_TAC THENL
             [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2642696 + bias` THEN CONJ_TAC THENL
               [SUBGOAL_THEN `(va + bias) + i = (va + i) + bias` SUBST1_TAC THENL
                 [W (fun (_, w) -> ACCEPT_TAC (AC ADD_AC w));
                  REWRITE_TAC[LT_ADD_RCANCEL] THEN MATCH_MP_TAC LTE_TRANS THEN
                  EXISTS_TAC `va + LENGTH (xs:byte8 list)` THEN ASM_REWRITE_TAC[LT_ADD_LCANCEL]];
                MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `sp:num` THEN ASM_REWRITE_TAC[LE_ADD]];
              ALL_TAC] THEN
            SUBGOAL_THEN `sp + j < WORD64_MOD` ASSUME_TAC THENL
             [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + 8` THEN ASM_REWRITE_TAC[LT_ADD_LCANCEL]; ALL_TAC] THEN
            SUBGOAL_THEN `(va + bias) + i < WORD64_MOD` ASSUME_TAC THENL
             [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `sp + j` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
            ASM_SIMP_TAC[MOD_LT] THEN DISCH_THEN (fun heq2 ->
              MP_TAC (ASSUME `(va + bias) + i < sp + j`) THEN REWRITE_TAC[heq2; LT_REFL]));
          FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]))));
      ALL_TAC] THEN
    SUBGOAL_THEN `x64_caller_loaded (x64_dmem final) bias` ASSUME_TAC THENL
     [REWRITE_TAC[x64_caller_loaded; x64_select_at; x64_serial_at; x64_phase_a_at; x64_call_pc] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[] THEN keep_slice `1498871` X64_LEN_SELECT_TEXT (REWRITE_RULE[x64_select_at] (ASSUME `x64_select_at (x64_dmem req) bias`));
        REWRITE_TAC[X64_LEN_SELECT_TEXT] THEN CONV_TAC NUM_REDUCE_CONV;
        ASM_REWRITE_TAC[] THEN keep_slice `1499029` X64_LEN_SERIAL_TEXT (REWRITE_RULE[x64_serial_at] (ASSUME `x64_serial_at (x64_dmem req) bias`));
        REWRITE_TAC[X64_LEN_SERIAL_TEXT] THEN CONV_TAC NUM_REDUCE_CONV;
        ASM_REWRITE_TAC[] THEN keep_slice `1499044` (prove (`LENGTH x64_main_call = 5`, REWRITE_TAC[x64_main_call; x64_main_disp; MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV)) (REWRITE_RULE[x64_call_pc] (ASSUME `x64_bytes_at (x64_dmem req) (x64_call_pc bias) x64_main_call`));
        REWRITE_TAC[x64_main_call; x64_main_disp; MAP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
        ASM_REWRITE_TAC[] THEN keep_slice `1498898` X64_LEN_PHASE_A_TEXT (REWRITE_RULE[x64_phase_a_at] (ASSUME `x64_phase_a_at (x64_dmem req) bias`));
        REWRITE_TAC[X64_LEN_PHASE_A_TEXT] THEN CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC] THEN
    MP_TAC (SPECL [`bias:num`; `sp:num`; `mode:word64`; `size:word64`; `ptr:word64`;
                   `W64 base`; `d:x64_data`; `final:x64_data`] X64_MAIN_REGION_DISPATCH) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    EXISTS_TAC `first:x64_data` THEN EXISTS_TAC `final:x64_data` THEN
    REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[x64_issued_checker] THEN
    DISJ_CASES_TAC (SPEC `x64_sequential_mode mode` EXCLUDED_MIDDLE) THENL
     [DISJ1_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      DISJ2_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]]]);;

(* ========================================================================= *)
(* Summary banner                                                            *)
(* ========================================================================= *)
let x64_numeric_main_region_loop_theorems = [
  "X64_SLOT_END_LT_REGION", X64_SLOT_END_LT_REGION;
  "X64_MAIN_LOOP_RANGES", X64_MAIN_LOOP_RANGES;
  "X64_LOOP_COUNTER", X64_LOOP_COUNTER;
  "X64_LOOP_ADVANCE_CURSOR", X64_LOOP_ADVANCE_CURSOR;
  "X64_MAIN_LOOP_STEP_COUNTER", X64_MAIN_LOOP_STEP_COUNTER;
  "X64_MAIN_LOOP_REQUEST", X64_MAIN_LOOP_REQUEST;
  "X64_MAIN_LOOP_RESUME_COUNTER", X64_MAIN_LOOP_RESUME_COUNTER;
  "X64_LEN_ENTRY_TEXT", X64_LEN_ENTRY_TEXT;
  "X64_ELF_EMBEDDED_ENTRY_FILE", X64_ELF_EMBEDDED_ENTRY_FILE;
  "X64_ENTRY_SLICES", X64_ENTRY_SLICES;
  "X64_DECODE_NUM_LEA_COUNT_NONE", X64_DECODE_NUM_LEA_COUNT_NONE;
  "X64_DECODE_EXTRA_LEA_COUNT", X64_DECODE_EXTRA_LEA_COUNT;
  "X64_DECODE_LOAD_COUNT", X64_DECODE_LOAD_COUNT;
  "X64_DECODE_NUM_TEST_COUNT_NONE", X64_DECODE_NUM_TEST_COUNT_NONE;
  "X64_DECODE_EXTRA_TEST_COUNT", X64_DECODE_EXTRA_TEST_COUNT;
  "X64_SKIP_SLOTS_TARGET", X64_SKIP_SLOTS_TARGET;
  "X64_DECODE_SKIP_SLOTS", X64_DECODE_SKIP_SLOTS;
  "X64_DECODE_NUM_LEA_OFFSET_NONE", X64_DECODE_NUM_LEA_OFFSET_NONE;
  "X64_DECODE_EXTRA_LEA_OFFSET", X64_DECODE_EXTRA_LEA_OFFSET;
  "X64_DECODE_LOAD_OFFSET", X64_DECODE_LOAD_OFFSET;
  "X64_DECODE_NUM_LEA_STRIDE_NONE", X64_DECODE_NUM_LEA_STRIDE_NONE;
  "X64_DECODE_EXTRA_LEA_STRIDE", X64_DECODE_EXTRA_LEA_STRIDE;
  "X64_DECODE_LOAD_STRIDE", X64_DECODE_LOAD_STRIDE;
  "X64_DECODE_COMBINE_HIGH", X64_DECODE_COMBINE_HIGH;
  "X64_DECODE_READ_REGION", X64_DECODE_READ_REGION;
  "X64_DECODE_ADD_REGION", X64_DECODE_ADD_REGION;
  "X64_DECODE_COMBINE_LOW", X64_DECODE_COMBINE_LOW;
  "X64_DECODE_PAD_LOW", X64_DECODE_PAD_LOW;
  "X64_ENTER_HINT_TARGET", X64_ENTER_HINT_TARGET;
  "X64_DECODE_ENTER_HINT", X64_DECODE_ENTER_HINT;
  "X64_SET_REG_SWAP", X64_SET_REG_SWAP;
  "X64_LOOP_FIRST_CURSOR", X64_LOOP_FIRST_CURSOR;
  "X64_REL_SUB_SITE", X64_REL_SUB_SITE;
  "X64_MAIN_LOOP_ENTER", X64_MAIN_LOOP_ENTER;
  "X64_LOOP_KEPT_CHAIN", X64_LOOP_KEPT_CHAIN;
  "X64_MAIN_LOOP_CHAIN_FIRST", X64_MAIN_LOOP_CHAIN_FIRST;
  "X64_MAIN_LOOP_CHAIN_LATER", X64_MAIN_LOOP_CHAIN_LATER;
  "X64_MAIN_LOOP_CHAIN_LAST", X64_MAIN_LOOP_CHAIN_LAST;
  "X64_LOOP_POP_REQUEST", X64_LOOP_POP_REQUEST;
  "X64_LOOP_VISIT_INDUCTION", X64_LOOP_VISIT_INDUCTION;
  "X64_MAIN_LOOP_ALL_SLOTS", X64_MAIN_LOOP_ALL_SLOTS;
  "X64_LEN_SELECT_TEXT", X64_LEN_SELECT_TEXT;
  "X64_LEN_SERIAL_TEXT", X64_LEN_SERIAL_TEXT;
  "X64_LEN_PHASE_A_TEXT", X64_LEN_PHASE_A_TEXT;
  "X64_ELF_EMBEDDED_CALLER_LOADED", X64_ELF_EMBEDDED_CALLER_LOADED;
  "X64_SELECT_SLICES", X64_SELECT_SLICES;
  "X64_SERIAL_SLICES", X64_SERIAL_SLICES;
  "X64_PHASE_A_SLICES", X64_PHASE_A_SLICES;
  "X64_DECODE_READ_MODE", X64_DECODE_READ_MODE;
  "X64_DECODE_NUM_LEA_PINS_NONE", X64_DECODE_NUM_LEA_PINS_NONE;
  "X64_DECODE_EXTRA_LEA_PINS", X64_DECODE_EXTRA_LEA_PINS;
  "X64_DECODE_NUM_PINS_LENGTH_NONE", X64_DECODE_NUM_PINS_LENGTH_NONE;
  "X64_DECODE_EXTRA_PINS_LENGTH", X64_DECODE_EXTRA_PINS_LENGTH;
  "X64_CALLER_FRESH_CMP_MODE", X64_CALLER_FRESH_CMP_MODE;
  "X64_DECODE_COMPARE_CMP_MODE", X64_DECODE_COMPARE_CMP_MODE;
  "X64_JL_SINGLE_TARGET", X64_JL_SINGLE_TARGET;
  "X64_DECODE_JL_SINGLE", X64_DECODE_JL_SINGLE;
  "X64_DECODE_COPY_INPUT", X64_DECODE_COPY_INPUT;
  "X64_DECODE_COPY_LENGTH", X64_DECODE_COPY_LENGTH;
  "X64_DECODE_READ_BASE", X64_DECODE_READ_BASE;
  "X64_DECODE_READ_LENGTH", X64_DECODE_READ_LENGTH;
  "X64_DECODE_READ_BASE12", X64_DECODE_READ_BASE12;
  "X64_DECODE_COPY_BASE12", X64_DECODE_COPY_BASE12;
  "X64_DECODE_READ_LENGTH_BX", X64_DECODE_READ_LENGTH_BX;
  "X64_DECODE_COPY_LENGTH_BX", X64_DECODE_COPY_LENGTH_BX;
  "X64_PHASE_A_CALL_TARGET", X64_PHASE_A_CALL_TARGET;
  "X64_DECODE_PHASE_A_CALL", X64_DECODE_PHASE_A_CALL;
  "X64_CALLER_CHOOSE_CHECKER", X64_CALLER_CHOOSE_CHECKER;
  "X64_CALLER_INPUT_ARGS", X64_CALLER_INPUT_ARGS;
  "X64_CALLER_TO_SERIAL", X64_CALLER_TO_SERIAL;
  "X64_CALLER_TO_PHASE_A", X64_CALLER_TO_PHASE_A;
  "X64_LOOP_KEPT_LOCAL", X64_LOOP_KEPT_LOCAL;
  "X64_MAIN_REGION_DISPATCH", X64_MAIN_REGION_DISPATCH;
  "X64_MAIN_REGION_FROM_CLOSE", X64_MAIN_REGION_FROM_CLOSE;
  "X64_MAIN_REGION_TO_CHECKER", X64_MAIN_REGION_TO_CHECKER
];;

List.iter (fun (name, _) ->
  Printf.printf "[X64 NUMERIC MAIN REGION LOOP VERIFIED] %s\n%!" name)
  x64_numeric_main_region_loop_theorems;;
