(* ========================================================================= *)
(* x64_output_sink.ml: Faithful HOL Light port of `X64OutputService.v`,      *)
(* `X64OutputSink.v`, and `X64PLTDispatch.v`:                                *)
(*   1. Output service invocations (`x64_output_arg`, `x64_output_inv_puts`, *)
(*      `x64_output_inv_u1`, `x64_output_inv_two`, `x64_output_invocation`)  *)
(*      and deterministic output formatting (`X64_INVOCATION_UNIQUE` proved  *)
(*      from `X64_CSTRING_UNIQUE`, `~MEM 37 pre`, and distinct GOT slots!).  *)
(*   2. Bounded-capacity output sink (`x64_take_n`, `x64_output_reported`,   *)
(*      `x64_output_stop_at`, `X64_OUTPUT_COMPLETE_COUNT`,                   *)
(*      `X64_OUTPUT_SHORT_COUNT`, `X64_TAKE_N_LENGTH`, `X64_TAKE_N_ALL`,     *)
(*      `X64_OUTPUT_STOP_MEM_EQ`, `X64_OUTPUT_STOP_RETURN_PRESERVED`,        *)
(*      `X64_OUTPUT_POPPED_RET_BOUNDED_1`).                                  *)
(*   3. Concrete ELF PLT/GOT dispatch (`x64_uses_puts`, `x64_plt_stub`       *)
(*      `2633632`/`2633456`, `x64_got_slot` `2642560`/`2642472`,             *)
(*      `x64_dispatched`, `X64_PLT_STUB_PUTS`, `X64_PLT_STUB_PRINTF`,        *)
(*      `X64_PLT_GOT_SLOT_PUTS`, `X64_PLT_GOT_SLOT_PRINTF`,                  *)
(*      `X64_PLT_DISPATCH_BOUNDED_1`).                                       *)
(*                                                                           *)
(* Uses only the minimal 3-axiom HOL Light `hol_fast` kernel, zero extra     *)
(* axioms, zero cheats, zero MESON.                                          *)
(* ========================================================================= *)
open X64_words;;
open X64_semantics;;
open X64_execution_bound;;
open X64_caller_verdict;;
open X64_trampoline_exit;;
open Agua_checker_abi_result;;

(* ------------------------------------------------------------------------- *)
(* Part 1: `X64OutputService.v` — Exact Reachable Output Signatures          *)
(* ------------------------------------------------------------------------- *)
let x64_output_arg = new_definition
 `x64_output_arg (s:x64_state) (r:reg16) (xs:num list) <=>
    x64_cstring (x64_dmem (x64_machine s)) (x64_regs (x64_machine s) r) xs`;;

let x64_has_return = new_definition
 `x64_has_return (s:x64_state) <=>
    ?target. x64_load 8 (x64_dmem (x64_machine s)) (x64_regs (x64_machine s) RSP) = SOME (U64 target)`;;

(* Exact pinned GOT offsets in checker.s / ELF image *)
let X64_GOT_PUTS = new_definition `X64_GOT_PUTS = 2642560`;;
let X64_GOT_PRINTF = new_definition `X64_GOT_PRINTF = 2642472`;;
let X64_PLT_PUTS = new_definition `X64_PLT_PUTS = 2633632`;;
let X64_PLT_PRINTF = new_definition `X64_PLT_PRINTF = 2633456`;;
let X64_RETURN_ACCEPT_SITE = new_definition `X64_RETURN_ACCEPT_SITE = 4194304 + 1499878`;;

(* Exact format literals: "ok %llu\n", "ok 1\n", "%s%s\n" *)
let X64_FMT_OK_LLU = new_definition `X64_FMT_OK_LLU = [111; 107; 32; 37; 108; 108; 117; 10]`;;
let X64_OUT_OK_1   = new_definition `X64_OUT_OK_1   = [111; 107; 32; 49; 10]`;;
let X64_FMT_SS_NL  = new_definition `X64_FMT_SS_NL  = [37; 115; 37; 115; 10]`;;

let x64_output_inv_puts = new_definition
 `x64_output_inv_puts (value:num->word64) (s:x64_state) (out:num list) <=>
    ?xs. x64_pc s = value X64_GOT_PUTS /\
         x64_output_arg s RDI xs /\
         out = APPEND xs [10]`;;

let x64_output_inv_u1 = new_definition
 `x64_output_inv_u1 (value:num->word64) (s:x64_state) (out:num list) <=>
    x64_pc s = value X64_GOT_PRINTF /\
    x64_regs (x64_machine s) RAX = W64 0 /\
    x64_output_arg s RDI X64_FMT_OK_LLU /\
    x64_regs (x64_machine s) RSI = W64 1 /\
    out = X64_OUT_OK_1`;;

let x64_output_inv_two = new_definition
 `x64_output_inv_two (value:num->word64) (s:x64_state) (out:num list) <=>
    ?pre sep msg.
      x64_pc s = value X64_GOT_PRINTF /\
      x64_regs (x64_machine s) RAX = W64 0 /\
      ~(MEM 37 pre) /\
      x64_output_arg s RDI (APPEND pre X64_FMT_SS_NL) /\
      x64_output_arg s RSI sep /\
      x64_output_arg s RDX msg /\
      out = APPEND pre (APPEND sep (APPEND msg [10]))`;;

let x64_output_invocation = new_definition
 `x64_output_invocation (value:num->word64) (s:x64_state) (out:num list) <=>
    x64_output_inv_puts value s out \/
    x64_output_inv_u1 value s out \/
    x64_output_inv_two value s out`;;

(* Prefix before the first '%' (37) is uniquely determined by the full format string *)
let X64_PREFIX_BEFORE_PERCENT_UNIQUE = prove
 (`!p1 p2 s1 s2.
     ~(MEM 37 p1) /\ ~(MEM 37 p2) /\
     APPEND p1 (CONS 37 s1) = APPEND p2 (CONS 37 s2) ==>
     p1 = p2 /\ s1 = s2`,
  LIST_INDUCT_TAC THENL
   [LIST_INDUCT_TAC THENL
     [REPEAT GEN_TAC THEN REWRITE_TAC[APPEND; MEM; CONS_11];
      REPEAT GEN_TAC THEN REWRITE_TAC[APPEND; MEM; CONS_11; DE_MORGAN_THM] THEN
      DISCH_THEN (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[]];
    LIST_INDUCT_TAC THENL
     [REPEAT GEN_TAC THEN REWRITE_TAC[APPEND; MEM; CONS_11; DE_MORGAN_THM] THEN
      DISCH_THEN (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[];
      REPEAT GEN_TAC THEN REWRITE_TAC[APPEND; MEM; CONS_11; DE_MORGAN_THM] THEN
      DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
        (CONJUNCTS_THEN2 STRIP_ASSUME_TAC STRIP_ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM (fun ih ->
        MATCH_MP_TAC ih THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC)]]);;

let X64_FMT_OK_LLU_DISJOINT_TWO = prove
 (`!pre. ~(MEM 37 pre) ==> ~(APPEND pre X64_FMT_SS_NL = X64_FMT_OK_LLU)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `X64_FMT_OK_LLU = APPEND [111; 107; 32] (CONS 37 [108; 108; 117; 10])`
    ASSUME_TAC THENL
   [REWRITE_TAC[X64_FMT_OK_LLU; APPEND]; ALL_TAC] THEN
  SUBGOAL_THEN `~(MEM 37 [111; 107; 32])` ASSUME_TAC THENL
   [REWRITE_TAC[MEM] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC (SPECL [`pre:num list`; `[111; 107; 32]`; `[115; 37; 115; 10]`; `[108; 108; 117; 10]`]
    X64_PREFIX_BEFORE_PERCENT_UNIQUE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      TRANS_TAC EQ_TRANS `X64_FMT_OK_LLU` THEN CONJ_TAC THENL
       [MP_TAC (ASSUME `APPEND pre X64_FMT_SS_NL = X64_FMT_OK_LLU`) THEN
        REWRITE_TAC[X64_FMT_SS_NL] THEN DISCH_THEN ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC]];
    REWRITE_TAC[CONS_11] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]]);;

let X64_INVOCATION_UNIQUE = prove
 (`!value s out1 out2.
     ~(value X64_GOT_PUTS = value X64_GOT_PRINTF) /\
     x64_output_invocation value s out1 /\
     x64_output_invocation value s out2 ==>
     out1 = out2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x64_output_invocation] THEN
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (fun th -> MP_TAC (CONJUNCT2 th) THEN MP_TAC (CONJUNCT1 th))) THEN
  DISCH_THEN (DISJ_CASES_THEN ASSUME_TAC) THENL
   [(* out1 is Puts *)
    DISCH_THEN (DISJ_CASES_THEN ASSUME_TAC) THENL
     [(* out2 is Puts *)
      MP_TAC (ASSUME `x64_output_inv_puts value s out1`) THEN
      MP_TAC (ASSUME `x64_output_inv_puts value s out2`) THEN
      REWRITE_TAC[x64_output_inv_puts; x64_output_arg] THEN
      DISCH_THEN (X_CHOOSE_THEN `xs2:num list` STRIP_ASSUME_TAC) THEN
      DISCH_THEN (X_CHOOSE_THEN `xs1:num list` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `xs1 = (xs2:num list)` ASSUME_TAC THENL
       [MATCH_MP_TAC X64_CSTRING_UNIQUE THEN
        MAP_EVERY EXISTS_TAC [`x64_dmem (x64_machine s)`; `x64_regs (x64_machine s) RDI`] THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ASM_REWRITE_TAC[]];
      (* out2 is U1 or Two: pc clash *)
      POP_ASSUM (DISJ_CASES_THEN MP_TAC) THEN
      REWRITE_TAC[x64_output_inv_u1; x64_output_inv_two] THEN
      MP_TAC (ASSUME `x64_output_inv_puts value s out1`) THEN
      REWRITE_TAC[x64_output_inv_puts] THEN
      REPEAT STRIP_TAC THEN
      (SUBGOAL_THEN `(value:num->word64) X64_GOT_PUTS = value X64_GOT_PRINTF` MP_TAC THENL
        [TRANS_TAC EQ_TRANS `x64_pc s` THEN CONJ_TAC THENL
          [CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC;
           FIRST_ASSUM ACCEPT_TAC];
         ASM_REWRITE_TAC[]])];
    (* out1 is U1 or Two *)
    POP_ASSUM (DISJ_CASES_THEN ASSUME_TAC) THENL
     [(* out1 is U1 *)
      DISCH_THEN (DISJ_CASES_THEN ASSUME_TAC) THENL
       [(* out2 is Puts: pc clash *)
        MP_TAC (ASSUME `x64_output_inv_u1 value s out1`) THEN
        MP_TAC (ASSUME `x64_output_inv_puts value s out2`) THEN
        REWRITE_TAC[x64_output_inv_u1; x64_output_inv_puts] THEN
        REPEAT STRIP_TAC THEN
        SUBGOAL_THEN `(value:num->word64) X64_GOT_PUTS = value X64_GOT_PRINTF` MP_TAC THENL
         [TRANS_TAC EQ_TRANS `x64_pc s` THEN CONJ_TAC THENL
           [CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC;
            FIRST_ASSUM ACCEPT_TAC];
          ASM_REWRITE_TAC[]];
        POP_ASSUM (DISJ_CASES_THEN ASSUME_TAC) THENL
         [(* out2 is U1 *)
          MP_TAC (ASSUME `x64_output_inv_u1 value s out1`) THEN
          MP_TAC (ASSUME `x64_output_inv_u1 value s out2`) THEN
          REWRITE_TAC[x64_output_inv_u1] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
          (* out2 is Two: format clash *)
          MP_TAC (ASSUME `x64_output_inv_u1 value s out1`) THEN
          MP_TAC (ASSUME `x64_output_inv_two value s out2`) THEN
          REWRITE_TAC[x64_output_inv_u1; x64_output_inv_two; x64_output_arg] THEN
          REPEAT STRIP_TAC THEN
          SUBGOAL_THEN `APPEND pre X64_FMT_SS_NL = X64_FMT_OK_LLU` ASSUME_TAC THENL
           [MATCH_MP_TAC X64_CSTRING_UNIQUE THEN
            MAP_EVERY EXISTS_TAC [`x64_dmem (x64_machine s)`; `x64_regs (x64_machine s) RDI`] THEN
            CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
          MP_TAC (SPEC `pre:num list` X64_FMT_OK_LLU_DISJOINT_TWO) THEN
          ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[]]]];
      (* out1 is Two *)
      DISCH_THEN (DISJ_CASES_THEN ASSUME_TAC) THENL
       [(* out2 is Puts: pc clash *)
        MP_TAC (ASSUME `x64_output_inv_two value s out1`) THEN
        MP_TAC (ASSUME `x64_output_inv_puts value s out2`) THEN
        REWRITE_TAC[x64_output_inv_two; x64_output_inv_puts] THEN
        REPEAT STRIP_TAC THEN
        SUBGOAL_THEN `(value:num->word64) X64_GOT_PUTS = value X64_GOT_PRINTF` MP_TAC THENL
         [TRANS_TAC EQ_TRANS `x64_pc s` THEN CONJ_TAC THENL
           [CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC;
            FIRST_ASSUM ACCEPT_TAC];
          ASM_REWRITE_TAC[]];
        POP_ASSUM (DISJ_CASES_THEN ASSUME_TAC) THENL
         [(* out2 is U1: format clash *)
          MP_TAC (ASSUME `x64_output_inv_two value s out1`) THEN
          MP_TAC (ASSUME `x64_output_inv_u1 value s out2`) THEN
          REWRITE_TAC[x64_output_inv_two; x64_output_inv_u1; x64_output_arg] THEN
          REPEAT STRIP_TAC THEN
          SUBGOAL_THEN `APPEND pre X64_FMT_SS_NL = X64_FMT_OK_LLU` ASSUME_TAC THENL
           [MATCH_MP_TAC X64_CSTRING_UNIQUE THEN
            MAP_EVERY EXISTS_TAC [`x64_dmem (x64_machine s)`; `x64_regs (x64_machine s) RDI`] THEN
            CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
          MP_TAC (SPEC `pre:num list` X64_FMT_OK_LLU_DISJOINT_TWO) THEN
          ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[]];
          (* out2 is Two *)
          MP_TAC (ASSUME `x64_output_inv_two value s out1`) THEN
          MP_TAC (ASSUME `x64_output_inv_two value s out2`) THEN
          REWRITE_TAC[x64_output_inv_two; x64_output_arg] THEN
          DISCH_THEN (X_CHOOSE_THEN `pre2:num list` (X_CHOOSE_THEN `sep2:num list`
            (X_CHOOSE_THEN `msg2:num list` STRIP_ASSUME_TAC))) THEN
          DISCH_THEN (X_CHOOSE_THEN `pre1:num list` (X_CHOOSE_THEN `sep1:num list`
            (X_CHOOSE_THEN `msg1:num list` STRIP_ASSUME_TAC))) THEN
          SUBGOAL_THEN `APPEND pre1 X64_FMT_SS_NL = APPEND pre2 X64_FMT_SS_NL` ASSUME_TAC THENL
           [MATCH_MP_TAC X64_CSTRING_UNIQUE THEN
            MAP_EVERY EXISTS_TAC [`x64_dmem (x64_machine s)`; `x64_regs (x64_machine s) RDI`] THEN
            CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
          SUBGOAL_THEN `pre1 = (pre2:num list)` ASSUME_TAC THENL
           [MP_TAC (SPECL [`pre1:num list`; `pre2:num list`; `[115; 37; 115; 10]`; `[115; 37; 115; 10]`]
              X64_PREFIX_BEFORE_PERCENT_UNIQUE) THEN
            ANTS_TAC THENL
             [REPEAT CONJ_TAC THENL
               [FIRST_ASSUM ACCEPT_TAC;
                FIRST_ASSUM ACCEPT_TAC;
                MP_TAC (ASSUME `APPEND pre1 X64_FMT_SS_NL = APPEND pre2 X64_FMT_SS_NL`) THEN
                REWRITE_TAC[X64_FMT_SS_NL] THEN DISCH_THEN ACCEPT_TAC];
              STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC]; ALL_TAC] THEN
          SUBGOAL_THEN `sep1 = (sep2:num list)` ASSUME_TAC THENL
           [MATCH_MP_TAC X64_CSTRING_UNIQUE THEN
            MAP_EVERY EXISTS_TAC [`x64_dmem (x64_machine s)`; `x64_regs (x64_machine s) RSI`] THEN
            CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
          SUBGOAL_THEN `msg1 = (msg2:num list)` ASSUME_TAC THENL
           [MATCH_MP_TAC X64_CSTRING_UNIQUE THEN
            MAP_EVERY EXISTS_TAC [`x64_dmem (x64_machine s)`; `x64_regs (x64_machine s) RDX`] THEN
            CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
          ASM_REWRITE_TAC[]]]]]);;

(* ------------------------------------------------------------------------- *)
(* Part 2: `X64OutputSink.v` — Bounded-Capacity Stream Sink & Post-RET Step  *)
(* ------------------------------------------------------------------------- *)
let x64_take_n = new_recursive_definition num_RECURSION
 `(!xs. x64_take_n 0 (xs:num list) = []) /\
  (!n xs. x64_take_n (SUC n) xs =
     match xs with
     | [] -> []
     | CONS h t -> CONS h (x64_take_n n t))`;;

let x64_output_reported = new_definition
 `x64_output_reported (cap:num) (xs:num list) : word64 =
    if LENGTH xs <= cap then W64 (LENGTH xs) else W64 (WORD64_MOD - 1)`;;

let x64_output_stop_at = new_definition
 `x64_output_stop_at (called:x64_state) (cap:num) (xs:num list) : x64_state =
    MK_x64_state
      (x64_set_reg (x64_machine called) RAX (x64_output_reported cap xs))
      (W64 X64_RETURN_ACCEPT_SITE)`;;

let X64_OUTPUT_COMPLETE_COUNT = prove
 (`!cap xs. LENGTH xs <= cap ==> x64_output_reported cap xs = W64 (LENGTH xs)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[x64_output_reported]);;

let X64_OUTPUT_SHORT_COUNT = prove
 (`!cap xs. cap < LENGTH xs ==> x64_output_reported cap xs = W64 (WORD64_MOD - 1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x64_output_reported] THEN
  SUBGOAL_THEN `~(LENGTH (xs:num list) <= cap)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NOT_LE]; ASM_REWRITE_TAC[]]);;

let X64_OUTPUT_COMPLETE_NONNEG = prove
 (`!cap xs. LENGTH xs <= cap /\ LENGTH xs <= 212 ==>
    U64 (x64_output_reported cap xs) = LENGTH xs /\
    U64 (x64_output_reported cap xs) < WORD64_HALF`,
  REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  ASM_SIMP_TAC[X64_OUTPUT_COMPLETE_COUNT; U64_W64] THEN
  SUBGOAL_THEN `LENGTH (xs:num list) < WORD64_HALF` ASSUME_TAC THENL
   [MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `212` THEN
    ASM_REWRITE_TAC[WORD64_HALF] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH (xs:num list) < WORD64_MOD` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `WORD64_HALF` THEN
    ASM_REWRITE_TAC[WORD64_HALF; WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT]);;

let X64_OUTPUT_SHORT_NEG_MSB = prove
 (`!cap xs. cap < LENGTH xs ==> w64_msb (x64_output_reported cap xs)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[X64_OUTPUT_SHORT_COUNT] THEN
  REWRITE_TAC[w64_msb; U64_W64; WORD64_HALF; WORD64_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let X64_TAKE_N_ALL = prove
 (`!n xs. LENGTH xs <= n ==> x64_take_n n xs = xs`,
  INDUCT_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[x64_take_n; LENGTH; CONJUNCT1 LE; NOT_SUC; LE_SUC; CONS_11] THEN
  DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let X64_TAKE_N_LENGTH = prove
 (`!n xs. LENGTH (x64_take_n n xs) <= n /\ LENGTH (x64_take_n n xs) <= LENGTH xs`,
  INDUCT_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[x64_take_n; LENGTH; LE_0; LE_SUC] THEN
  FIRST_ASSUM MATCH_ACCEPT_TAC);;

let X64_OUTPUT_STOP_MEM_EQ = prove
 (`!called cap xs. x64_dmem (x64_machine (x64_output_stop_at called cap xs)) = x64_dmem (x64_machine called)`,
  REWRITE_TAC[x64_output_stop_at; x64_machine; x64_set_reg; x64_dmem]);;

let X64_OUTPUT_STOP_RETURN_PRESERVED = prove
 (`!called cap xs target.
     x64_load 8 (x64_dmem (x64_machine called)) (x64_regs (x64_machine called) RSP) = SOME (U64 target) ==>
     x64_load 8 (x64_dmem (x64_machine (x64_output_stop_at called cap xs)))
                (x64_regs (x64_machine (x64_output_stop_at called cap xs)) RSP) = SOME (U64 target)`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[x64_output_stop_at; x64_machine; x64_set_reg; x64_dmem; x64_regs;
                  put_reg; distinctness "reg16"]);;

let X64_OUTPUT_POPPED_RET_BOUNDED_1 = prove
 (`!exe called cap xs target npc.
     x64_fetch exe (W64 X64_RETURN_ACCEPT_SITE) = SOME (XRet, npc) /\
     x64_load 8 (x64_dmem (x64_machine called)) (x64_regs (x64_machine called) RSP) = SOME (U64 target) ==>
     x64_within exe
       (\s. x64_pc s = target /\
            x64_machine s =
              x64_set_reg
                (x64_set_reg (x64_machine called) RAX (x64_output_reported cap xs))
                RSP (w64_add (x64_regs (x64_machine called) RSP) (W64 8)) /\
            x64_regs (x64_machine s) RAX = x64_output_reported cap xs /\
            x64_regs (x64_machine s) RSP = w64_add (x64_regs (x64_machine called) RSP) (W64 8) /\
            x64_dmem (x64_machine s) = x64_dmem (x64_machine called))
       1 (x64_output_stop_at called cap xs)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `1 = SUC 0` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[x64_within] THEN DISJ2_TAC THEN
  ASM_REWRITE_TAC[x64_output_stop_at; x64_step_all; x64_pc; x64_machine;
                  x64_interp_all; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[x64_read_mem_all; x64_set_reg; x64_dmem; x64_regs;
                  x64_pc; x64_machine; put_reg; distinctness "reg16"; W64_U64] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[x64_within] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[x64_set_reg; x64_dmem; x64_regs;
                  x64_pc; x64_machine; put_reg; distinctness "reg16"; W64_U64]);;

(* ------------------------------------------------------------------------- *)
(* Part 3: `X64PLTDispatch.v` — Live GOT Slot Selection & Indirect JMP       *)
(* ------------------------------------------------------------------------- *)
let x64_verdict_accepted = new_definition
 `x64_verdict_accepted (w:word64) (status:word64) <=> status = W64 0 /\ w = W64 1`;;

let x64_uses_puts = new_definition
 `x64_uses_puts (d:x64_data) <=>
    x64_verdict_accepted (x64_regs d RDI) (x64_regs d RSI) \/ x64_regs d RSI = W64 1`;;

let x64_plt_stub = new_definition
 `x64_plt_stub (d:x64_data) = if x64_uses_puts d then X64_PLT_PUTS else X64_PLT_PRINTF`;;

let x64_got_slot = new_definition
 `x64_got_slot (d:x64_data) = if x64_uses_puts d then X64_GOT_PUTS else X64_GOT_PRINTF`;;

let x64_dispatched = new_definition
 `x64_dispatched (value:num->word64) (d:x64_data) (out:x64_state) =
    MK_x64_state (x64_machine out) (value (x64_got_slot d))`;;

let X64_PLT_STUB_PUTS = prove
 (`!d. x64_uses_puts d ==> x64_plt_stub d = X64_PLT_PUTS /\ x64_got_slot d = X64_GOT_PUTS`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[x64_plt_stub; x64_got_slot]);;

let X64_PLT_STUB_PRINTF = prove
 (`!d. ~(x64_uses_puts d) ==> x64_plt_stub d = X64_PLT_PRINTF /\ x64_got_slot d = X64_GOT_PRINTF`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[x64_plt_stub; x64_got_slot]);;

let X64_PLT_DISPATCH_BOUNDED_1 = prove
 (`!exe value b d out lbl_puts lbl_printf npc_puts npc_printf.
     x64_pc out = W64 (b + x64_plt_stub d) /\
     x64_fetch exe (W64 (b + X64_PLT_PUTS))   = SOME (XJump lbl_puts, npc_puts) /\
     x64_fetch exe (W64 (b + X64_PLT_PRINTF)) = SOME (XJump lbl_printf, npc_printf) /\
     x64_labels exe lbl_puts   = value X64_GOT_PUTS /\
     x64_labels exe lbl_printf = value X64_GOT_PRINTF ==>
     x64_within exe (\s. s = x64_dispatched value d out) 1 out`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `1 = SUC 0` SUBST1_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[x64_within] THEN DISJ2_TAC THEN
  REWRITE_TAC[x64_step_all; x64_dispatched] THEN
  ASM_CASES_TAC `x64_uses_puts d` THEN
  ASM_REWRITE_TAC[x64_plt_stub; x64_got_slot; x64_interp_all] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[x64_within] THEN
  CONV_TAC (REDEPTH_CONV BETA_CONV) THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Closedness and axiom self-audit                                           *)
(* ------------------------------------------------------------------------- *)
let x64_output_sink_theorems =
 [ "X64_PREFIX_BEFORE_PERCENT_UNIQUE", X64_PREFIX_BEFORE_PERCENT_UNIQUE;
   "X64_FMT_OK_LLU_DISJOINT_TWO", X64_FMT_OK_LLU_DISJOINT_TWO;
   "X64_INVOCATION_UNIQUE", X64_INVOCATION_UNIQUE;
   "X64_OUTPUT_COMPLETE_COUNT", X64_OUTPUT_COMPLETE_COUNT;
   "X64_OUTPUT_SHORT_COUNT", X64_OUTPUT_SHORT_COUNT;
   "X64_OUTPUT_COMPLETE_NONNEG", X64_OUTPUT_COMPLETE_NONNEG;
   "X64_OUTPUT_SHORT_NEG_MSB", X64_OUTPUT_SHORT_NEG_MSB;
   "X64_TAKE_N_ALL", X64_TAKE_N_ALL;
   "X64_TAKE_N_LENGTH", X64_TAKE_N_LENGTH;
   "X64_OUTPUT_STOP_MEM_EQ", X64_OUTPUT_STOP_MEM_EQ;
   "X64_OUTPUT_STOP_RETURN_PRESERVED", X64_OUTPUT_STOP_RETURN_PRESERVED;
   "X64_OUTPUT_POPPED_RET_BOUNDED_1", X64_OUTPUT_POPPED_RET_BOUNDED_1;
   "X64_PLT_STUB_PUTS", X64_PLT_STUB_PUTS;
   "X64_PLT_STUB_PRINTF", X64_PLT_STUB_PRINTF;
   "X64_PLT_DISPATCH_BOUNDED_1", X64_PLT_DISPATCH_BOUNDED_1 ];;

let () =
  List.iter
    (fun (name, th) ->
      if hyp th <> [] || frees (concl th) <> [] then
        failwith ("Non-closed X64 output sink theorem: " ^ name);
      Printf.printf "[X64 OUTPUT SINK VERIFIED] %s\n%!" name)
    x64_output_sink_theorems;
  if List.length (axioms ()) <> 3 then
    failwith "Unexpected HOL Light axiom count in x64_output_sink";;
