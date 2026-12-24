(* ========================================================================= *)
(* agua_pending_driver.ml: Faithful HOL Light port of `AguaLPendingMarker.v`,*)
(* `AguaLPendingDriver.v`, and the `AguaLELFVerdict.v` status composition    *)
(* over genuine fixed-width `word64`, `x64_data`, `l_mem`, and `l_result`.   *)
(*                                                                           *)
(* Proves:                                                                   *)
(*   - `HALF_MODULUS_EQ_WORD64_HALF`, `HALF_MODULUS_ADD_HALF`,               *)
(*     `U64_W64_HALF_MODULUS`, `ONE_LT_HALF_MODULUS`,                        *)
(*     `CHECKER_ACCEPT_LT_HALF_MODULUS`                                      *)
(*   - `PENDING_MARKER_SPEC`: `2^63 + n` exact unsigned value and `sub`      *)
(*     recovery `w64_sub (pending_marker n) (W64 HALF_MODULUS) = n`          *)
(*   - `PENDING_MARKER_HIGH`, `PENDING_MARKER_NE_1`,                         *)
(*     `PENDING_MARKER_NE_ACCEPT`                                            *)
(*   - `PENDING_FORWARDED`: `pending_handoff` forces `l_driver_result` to    *)
(*     dispatch directly to `phase_b n m`                                    *)
(*   - `PENDING_DRIVER_COMPLETED`: exact biconditional characterizing every  *)
(*     successful two-phase `l_driver_result` (`AguaLPendingDriver.completed`)*)
(*   - `PENDING_SOURCE_ACCEPT`: `driver_source_accepts <=> completed_pending`*)
(*   - `PENDING_REGISTER_ACCEPT`: machine `(RDX = 0 /\ RAX = CHECKER_ACCEPT)`*)
(*     `<=> (~(RDX = 1) /\ completed_pending)`                               *)
(*   - `PENDING_STATUS_VERDICT`: derives `status_verdict` directly from      *)
(*     phase-A/phase-B classification and `l_source_reply`                   *)
(*   - `PENDING_EXACT_PROCESS_STATUS`: end-to-end 4-way exit-code theorem    *)
(*     (`0 / 1 / 2 / 3`) specialized to the 160-entry `pinned_reason_tags`.  *)
(*                                                                           *)
(* Uses only the minimal 3-axiom HOL Light `hol_fast` kernel, zero extra     *)
(* axioms, zero cheats.                                                      *)
(* ========================================================================= *)
open X64_words;;
open X64_semantics;;
open Agua_l_syntax;;
open X64_elf_call;;
open Agua_driver_outcome;;
open Agua_process_status;;

(* ------------------------------------------------------------------------- *)
(* Part 1: Pending marker `2^63 + n` arithmetic (`AguaLPendingMarker.v`)     *)
(* ------------------------------------------------------------------------- *)
let pending_marker = new_definition
 `pending_marker (n:word64) = w64_add (W64 HALF_MODULUS) n`;;

let HALF_MODULUS_EQ_WORD64_HALF = prove
 (`HALF_MODULUS = WORD64_HALF`,
  REWRITE_TAC[HALF_MODULUS; WORD64_HALF] THEN CONV_TAC NUM_REDUCE_CONV);;

let HALF_MODULUS_ADD_HALF = prove
 (`HALF_MODULUS + HALF_MODULUS = WORD64_MOD`,
  REWRITE_TAC[HALF_MODULUS; WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV);;

let WORD64_MOD_SUB_HALF = prove
 (`WORD64_MOD - HALF_MODULUS = HALF_MODULUS`,
  REWRITE_TAC[HALF_MODULUS; WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV);;

let U64_W64_HALF_MODULUS = prove
 (`U64 (W64 HALF_MODULUS) = HALF_MODULUS`,
  REWRITE_TAC[U64_W64; HALF_MODULUS; WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV);;

let ONE_LT_HALF_MODULUS = prove
 (`U64 (W64 1) < HALF_MODULUS`,
  REWRITE_TAC[U64_W64; HALF_MODULUS; WORD64_MOD] THEN CONV_TAC NUM_REDUCE_CONV);;

let CHECKER_ACCEPT_LT_HALF_MODULUS = prove
 (`U64 CHECKER_ACCEPT < HALF_MODULUS`,
  REWRITE_TAC[CHECKER_ACCEPT; U64_W64; HALF_MODULUS; WORD64_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let PENDING_MARKER_SPEC = prove
 (`!n. U64 n < HALF_MODULUS ==>
       U64 (pending_marker n) = HALF_MODULUS + U64 n /\
       w64_sub (pending_marker n) (W64 HALF_MODULUS) = n`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `U64 (pending_marker n) = HALF_MODULUS + U64 n` ASSUME_TAC THENL
   [REWRITE_TAC[pending_marker; w64_add; U64_W64; U64_W64_HALF_MODULUS] THEN
    MATCH_MP_TAC MOD_LT THEN
    REWRITE_TAC[GSYM HALF_MODULUS_ADD_HALF; LT_ADD_LCANCEL] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[w64_sub; U64_W64_HALF_MODULUS; WORD64_MOD_SUB_HALF; W64_EQ_IFF; U64_W64] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(HALF_MODULUS + U64 n) + HALF_MODULUS = WORD64_MOD + U64 n`
      SUBST1_TAC THENL
     [REWRITE_TAC[GSYM HALF_MODULUS_ADD_HALF; GSYM ADD_ASSOC] THEN
      AP_TERM_TAC THEN MATCH_ACCEPT_TAC ADD_SYM;
      REWRITE_TAC[MOD_ADD_SELF_L] THEN MATCH_MP_TAC MOD_LT THEN
      MATCH_ACCEPT_TAC U64_LT]]);;

let PENDING_MARKER_HIGH = prove
 (`!n. U64 n < HALF_MODULUS ==> ~(U64 (pending_marker n) < HALF_MODULUS)`,
  GEN_TAC THEN DISCH_THEN (fun h ->
    MP_TAC (CONJUNCT1 (MATCH_MP PENDING_MARKER_SPEC h))) THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[NOT_LT; LE_ADD]);;

let PENDING_MARKER_NE_1 = prove
 (`!n. U64 n < HALF_MODULUS ==> ~(pending_marker n = W64 1)`,
  GEN_TAC THEN DISCH_THEN (fun h ->
    MP_TAC (MATCH_MP PENDING_MARKER_HIGH h)) THEN
  DISCH_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `~(U64 (pending_marker n) < HALF_MODULUS)` THEN
  ASM_REWRITE_TAC[ONE_LT_HALF_MODULUS]);;

let PENDING_MARKER_NE_ACCEPT = prove
 (`!n. U64 n < HALF_MODULUS ==> ~(pending_marker n = CHECKER_ACCEPT)`,
  GEN_TAC THEN DISCH_THEN (fun h ->
    MP_TAC (MATCH_MP PENDING_MARKER_HIGH h)) THEN
  DISCH_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `~(U64 (pending_marker n) < HALF_MODULUS)` THEN
  ASM_REWRITE_TAC[CHECKER_ACCEPT_LT_HALF_MODULUS]);;

(* ------------------------------------------------------------------------- *)
(* Part 2: Pending handoff and two-phase driver biconditional                *)
(* (`AguaLPendingDriver.v`)                                                  *)
(* ------------------------------------------------------------------------- *)
let pending_handoff = new_definition
 `pending_handoff (phase_a:(word64 list # l_mem) l_result)
                  (installed:l_mem->bool) (pending_pred:l_mem->word64->bool)
                  (m:l_mem) (n:word64) <=>
    phase_a = LOk ([pending_marker n], m) /\
    installed m /\
    pending_pred m n /\
    U64 n < HALF_MODULUS`;;

let pending_phase_a_classified = new_definition
 `pending_phase_a_classified (phase_a:(word64 list # l_mem) l_result)
                             (installed:l_mem->bool)
                             (pending_pred:l_mem->word64->bool) <=>
    !values m.
      phase_a = LOk (values, m) ==>
      values = [W64 1] \/
      (installed m /\
       ?n. pending_pred m n /\ U64 n < HALF_MODULUS /\
           values = [pending_marker n])`;;

let pending_phase_b_spec = new_definition
 `pending_phase_b_spec (phase_b:word64->l_mem->(word64 list # l_mem) l_result)
                       (pending_pred:l_mem->word64->bool)
                       (pending_run:l_mem->word64->l_mem->bool) <=>
    !m n values final.
      pending_pred m n ==>
      (phase_b n m = LOk (values, final) <=>
       values = [CHECKER_ACCEPT] /\ pending_run m n final)`;;

let completed_pending = new_definition
 `completed_pending (phase_a:(word64 list # l_mem) l_result)
                    (installed:l_mem->bool)
                    (pending_pred:l_mem->word64->bool)
                    (pending_run:l_mem->word64->l_mem->bool) <=>
    ?m n final.
      pending_handoff phase_a installed pending_pred m n /\
      pending_run m n final`;;

let driver_source_accepts = new_definition
 `driver_source_accepts (r:(word64 list # l_mem) l_result) <=>
    ?values final. r = LOk (values, final) /\ l_hd0 values = CHECKER_ACCEPT`;;

let PENDING_FORWARDED = prove
 (`!phase_a phase_b installed pending_pred m n.
     pending_handoff phase_a installed pending_pred m n ==>
     l_driver_result phase_a phase_b = phase_b n m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[pending_handoff] THEN STRIP_TAC THEN
  MP_TAC (CONJUNCT2 (MATCH_MP PENDING_MARKER_SPEC (ASSUME `U64 n < HALF_MODULUS`))) THEN
  DISCH_TAC THEN
  MP_TAC (MATCH_MP PENDING_MARKER_HIGH (ASSUME `U64 n < HALF_MODULUS`)) THEN
  DISCH_TAC THEN
  ASM_REWRITE_TAC[l_driver_result; FST; SND; l_hd0]);;

let PENDING_DRIVER_COMPLETED = prove
 (`!phase_a phase_b installed pending_pred pending_run values final.
     pending_phase_a_classified phase_a installed pending_pred /\
     pending_phase_b_spec phase_b pending_pred pending_run ==>
     (l_driver_result phase_a phase_b = LOk (values, final) <=>
      (phase_a = LOk ([W64 1], final) /\ values = [W64 1]) \/
      (?m n. pending_handoff phase_a installed pending_pred m n /\
             pending_run m n final /\
             values = [CHECKER_ACCEPT]))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [(* Forward direction *)
    DISCH_TAC THEN
    MP_TAC (ISPEC `phase_a:(word64 list # l_mem) l_result` (cases "l_result")) THEN
    DISCH_THEN (DISJ_CASES_THEN2
      (X_CHOOSE_THEN `vm:word64 list # l_mem` ASSUME_TAC)
      (X_CHOOSE_THEN `e:l_error` ASSUME_TAC)) THENL
     [MP_TAC (ISPEC `vm:word64 list # l_mem` PAIR_SURJECTIVE) THEN
      DISCH_THEN (X_CHOOSE_THEN `vs:word64 list`
        (X_CHOOSE_THEN `m:l_mem` SUBST_ALL_TAC)) THEN
      MP_TAC (SPECL [`vs:word64 list`; `m:l_mem`]
        (REWRITE_RULE[pending_phase_a_classified]
          (ASSUME `pending_phase_a_classified phase_a (installed:l_mem->bool) (pending_pred:l_mem->word64->bool)`))) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN (DISJ_CASES_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `n:word64` STRIP_ASSUME_TAC))) THENL
       [(* Frontend rejection: vs = [W64 1] *)
        DISJ1_TAC THEN
        UNDISCH_TAC `l_driver_result phase_a phase_b = LOk (values, final)` THEN
        ASM_REWRITE_TAC[l_driver_result; FST; SND; l_hd0; ONE_LT_HALF_MODULUS;
          injectivity "l_result"; PAIR_EQ] THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[];
        (* Handoff to phase B *)
        DISJ2_TAC THEN
        SUBGOAL_THEN `pending_handoff phase_a (installed:l_mem->bool) (pending_pred:l_mem->word64->bool) (m:l_mem) n` ASSUME_TAC THENL
         [ASM_REWRITE_TAC[pending_handoff]; ALL_TAC] THEN
        MP_TAC (SPECL
          [`phase_a:(word64 list # l_mem) l_result`;
           `phase_b:word64->l_mem->(word64 list # l_mem) l_result`;
           `installed:l_mem->bool`; `pending_pred:l_mem->word64->bool`;
           `m:l_mem`; `n:word64`] PENDING_FORWARDED) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN (fun fwd ->
          MP_TAC (REWRITE_RULE[fwd]
            (ASSUME `l_driver_result phase_a phase_b = LOk (values, final)`))) THEN
        MP_TAC (SPECL [`m:l_mem`; `n:word64`; `values:word64 list`; `final:l_mem`]
          (REWRITE_RULE[pending_phase_b_spec]
            (ASSUME `pending_phase_b_spec phase_b (pending_pred:l_mem->word64->bool) (pending_run:l_mem->word64->l_mem->bool)`))) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN SUBST1_TAC THEN STRIP_TAC THEN
        EXISTS_TAC `m:l_mem` THEN EXISTS_TAC `n:word64` THEN
        ASM_REWRITE_TAC[]];
      (* Error in phase_a contradicts LOk *)
      UNDISCH_TAC `l_driver_result phase_a phase_b = LOk (values, final)` THEN
      ASM_REWRITE_TAC[l_driver_result; distinctness "l_result"]];
    (* Reverse direction *)
    DISCH_THEN (DISJ_CASES_THEN2 STRIP_ASSUME_TAC
      (X_CHOOSE_THEN `m:l_mem` (X_CHOOSE_THEN `n:word64` STRIP_ASSUME_TAC))) THENL
     [ASM_REWRITE_TAC[l_driver_result; FST; SND; l_hd0; ONE_LT_HALF_MODULUS];
      MP_TAC (SPECL
        [`phase_a:(word64 list # l_mem) l_result`;
         `phase_b:word64->l_mem->(word64 list # l_mem) l_result`;
         `installed:l_mem->bool`; `pending_pred:l_mem->word64->bool`;
         `m:l_mem`; `n:word64`] PENDING_FORWARDED) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC (SPECL [`m:l_mem`; `n:word64`; `values:word64 list`; `final:l_mem`]
        (REWRITE_RULE[pending_phase_b_spec]
          (ASSUME `pending_phase_b_spec phase_b (pending_pred:l_mem->word64->bool) (pending_run:l_mem->word64->l_mem->bool)`))) THEN
      ANTS_TAC THENL
       [UNDISCH_TAC `pending_handoff phase_a (installed:l_mem->bool) (pending_pred:l_mem->word64->bool) (m:l_mem) n` THEN
        REWRITE_TAC[pending_handoff] THEN REPEAT STRIP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]]]);;

let PENDING_SOURCE_ACCEPT = prove
 (`!phase_a phase_b installed pending_pred pending_run.
     pending_phase_a_classified phase_a installed pending_pred /\
     pending_phase_b_spec phase_b pending_pred pending_run ==>
     (driver_source_accepts (l_driver_result phase_a phase_b) <=>
      completed_pending phase_a installed pending_pred pending_run)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[driver_source_accepts; completed_pending] THEN EQ_TAC THENL
   [DISCH_THEN (X_CHOOSE_THEN `values:word64 list`
      (X_CHOOSE_THEN `final:l_mem` STRIP_ASSUME_TAC)) THEN
    MP_TAC (SPECL
      [`phase_a:(word64 list # l_mem) l_result`;
       `phase_b:word64->l_mem->(word64 list # l_mem) l_result`;
       `installed:l_mem->bool`; `pending_pred:l_mem->word64->bool`;
       `pending_run:l_mem->word64->l_mem->bool`;
       `values:word64 list`; `final:l_mem`]
      PENDING_DRIVER_COMPLETED) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN (DISJ_CASES_THEN2 STRIP_ASSUME_TAC
      (X_CHOOSE_THEN `m:l_mem` (X_CHOOSE_THEN `n:word64` STRIP_ASSUME_TAC))) THENL
     [UNDISCH_TAC `l_hd0 values = CHECKER_ACCEPT` THEN
      ASM_REWRITE_TAC[l_hd0; GSYM CHECKER_ACCEPT_NE_1];
      EXISTS_TAC `m:l_mem` THEN EXISTS_TAC `n:word64` THEN
      EXISTS_TAC `final:l_mem` THEN ASM_REWRITE_TAC[]];
    DISCH_THEN (X_CHOOSE_THEN `m:l_mem`
      (X_CHOOSE_THEN `n:word64` (X_CHOOSE_THEN `final:l_mem` STRIP_ASSUME_TAC))) THEN
    EXISTS_TAC `[CHECKER_ACCEPT]` THEN EXISTS_TAC `final:l_mem` THEN
    REWRITE_TAC[l_hd0] THEN
    MP_TAC (SPECL
      [`phase_a:(word64 list # l_mem) l_result`;
       `phase_b:word64->l_mem->(word64 list # l_mem) l_result`;
       `installed:l_mem->bool`; `pending_pred:l_mem->word64->bool`;
       `pending_run:l_mem->word64->l_mem->bool`;
       `[CHECKER_ACCEPT]`; `final:l_mem`]
      PENDING_DRIVER_COMPLETED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISJ2_TAC THEN EXISTS_TAC `m:l_mem` THEN EXISTS_TAC `n:word64` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Part 3: Machine register acceptance, status verdict, and pinned exit code *)
(* ------------------------------------------------------------------------- *)
let PENDING_REGISTER_ACCEPT = prove
 (`!phase_a phase_b installed pending_pred pending_run d.
     pending_phase_a_classified phase_a installed pending_pred /\
     pending_phase_b_spec phase_b pending_pred pending_run /\
     l_source_reply (l_driver_result phase_a phase_b) d ==>
     ((x64_regs d RDX = W64 0 /\ x64_regs d RAX = CHECKER_ACCEPT) <=>
      (~(x64_regs d RDX = W64 1) /\
       completed_pending phase_a installed pending_pred pending_run))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPECL
    [`phase_a:(word64 list # l_mem) l_result`;
     `phase_b:word64->l_mem->(word64 list # l_mem) l_result`;
     `installed:l_mem->bool`; `pending_pred:l_mem->word64->bool`;
     `pending_run:l_mem->word64->l_mem->bool`]
    PENDING_SOURCE_ACCEPT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN
  EQ_TAC THENL
   [STRIP_TAC THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[W64_0_NE_1];
      UNDISCH_TAC `l_source_reply (l_driver_result phase_a phase_b) d` THEN
      REWRITE_TAC[l_source_reply; driver_source_accepts] THEN
      DISCH_THEN (DISJ_CASES_THEN2 ASSUME_TAC
        (DISJ_CASES_THEN2
          (CONJUNCTS_THEN2 ASSUME_TAC
            (X_CHOOSE_THEN `vs:word64 list` (X_CHOOSE_THEN `m:l_mem` STRIP_ASSUME_TAC)))
          (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `e:l_error` STRIP_ASSUME_TAC)))) THENL
       [UNDISCH_TAC `x64_regs d RDX = W64 1` THEN ASM_REWRITE_TAC[W64_0_NE_1];
        EXISTS_TAC `vs:word64 list` THEN EXISTS_TAC `m:l_mem` THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `x64_regs d RAX = l_hd0 vs` THEN
        DISCH_THEN (SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC;
        UNDISCH_TAC `x64_regs d RDX = W64 2` THEN ASM_REWRITE_TAC[W64_0_NE_2]]];
    REWRITE_TAC[driver_source_accepts] THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `values:word64 list` (X_CHOOSE_THEN `final:l_mem` STRIP_ASSUME_TAC))) THEN
    UNDISCH_TAC `l_source_reply (l_driver_result phase_a phase_b) d` THEN
    ASM_REWRITE_TAC[l_source_reply; injectivity "l_result"; distinctness "l_result"; PAIR_EQ] THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `vs:word64 list` (X_CHOOSE_THEN `m:l_mem` STRIP_ASSUME_TAC))) THEN
    CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC `x64_regs d RAX = l_hd0 vs` THEN
      UNDISCH_TAC `(values:word64 list) = vs` THEN DISCH_THEN (SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[]]]);;

let PENDING_STATUS_VERDICT = prove
 (`!phase_a phase_b installed pending_pred pending_run d.
     pending_phase_a_classified phase_a installed pending_pred /\
     pending_phase_b_spec phase_b pending_pred pending_run /\
     l_source_reply (l_driver_result phase_a phase_b) d ==>
     status_verdict phase_a
       (completed_pending phase_a installed pending_pred pending_run) d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[status_verdict] THEN CONJ_TAC THENL
   [MATCH_MP_TAC PENDING_REGISTER_ACCEPT THEN
    EXISTS_TAC `phase_b:word64->l_mem->(word64 list # l_mem) l_result` THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    UNDISCH_TAC `l_source_reply (l_driver_result phase_a phase_b) d` THEN
    REWRITE_TAC[l_source_reply] THEN
    DISCH_THEN (DISJ_CASES_THEN2 ASSUME_TAC
      (DISJ_CASES_THEN2
        (CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `vs:word64 list` (X_CHOOSE_THEN `final:l_mem` STRIP_ASSUME_TAC)))
        (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `e:l_error` STRIP_ASSUME_TAC)))) THENL
     [UNDISCH_TAC `x64_regs d RDX = W64 1` THEN ASM_REWRITE_TAC[W64_0_NE_1];
      MP_TAC (SPECL
        [`phase_a:(word64 list # l_mem) l_result`;
         `phase_b:word64->l_mem->(word64 list # l_mem) l_result`;
         `installed:l_mem->bool`; `pending_pred:l_mem->word64->bool`;
         `pending_run:l_mem->word64->l_mem->bool`;
         `vs:word64 list`; `final:l_mem`]
        PENDING_DRIVER_COMPLETED) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN (DISJ_CASES_THEN2 STRIP_ASSUME_TAC
        (X_CHOOSE_THEN `m:l_mem` (X_CHOOSE_THEN `n:word64` STRIP_ASSUME_TAC))) THENL
       [DISJ1_TAC THEN CONJ_TAC THENL
         [UNDISCH_TAC `x64_regs d RAX = l_hd0 vs` THEN
          ASM_REWRITE_TAC[l_hd0];
          EXISTS_TAC `final:l_mem` THEN FIRST_ASSUM ACCEPT_TAC];
        DISJ2_TAC THEN CONJ_TAC THENL
         [UNDISCH_TAC `x64_regs d RAX = l_hd0 vs` THEN
          ASM_REWRITE_TAC[l_hd0];
          REWRITE_TAC[completed_pending] THEN
          EXISTS_TAC `m:l_mem` THEN EXISTS_TAC `n:word64` THEN
          EXISTS_TAC `final:l_mem` THEN ASM_REWRITE_TAC[]]];
      UNDISCH_TAC `x64_regs d RDX = W64 2` THEN ASM_REWRITE_TAC[W64_0_NE_2]]]);;

let PENDING_EXACT_PROCESS_STATUS = prove
 (`!phase_a phase_b installed pending_pred pending_run failing_item d.
     pending_phase_a_classified phase_a installed pending_pred /\
     pending_phase_b_spec phase_b pending_pred pending_run /\
     status_phase_obs pinned_reason_tags phase_a phase_b failing_item d ==>
     exact_process_status phase_a failing_item
       (completed_pending phase_a installed pending_pred pending_run) d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `l_source_reply (l_driver_result phase_a phase_b) d` ASSUME_TAC THENL
   [UNDISCH_TAC `status_phase_obs pinned_reason_tags phase_a phase_b failing_item d` THEN
    REWRITE_TAC[status_phase_obs] THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `status_reply d` ASSUME_TAC THENL
   [UNDISCH_TAC `l_source_reply (l_driver_result phase_a phase_b) d` THEN
    REWRITE_TAC[l_source_reply; status_reply] THEN
    DISCH_THEN (DISJ_CASES_THEN2 ASSUME_TAC
      (DISJ_CASES_THEN2
        (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))
        (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `status_verdict phase_a (completed_pending phase_a (installed:l_mem->bool) (pending_pred:l_mem->word64->bool) (pending_run:l_mem->word64->l_mem->bool)) d`
    ASSUME_TAC THENL
   [MATCH_MP_TAC PENDING_STATUS_VERDICT THEN
    EXISTS_TAC `phase_b:word64->l_mem->(word64 list # l_mem) l_result` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EXACT_PROCESS_STATUS THEN
  EXISTS_TAC `pinned_reason_tags` THEN
  EXISTS_TAC `phase_b:word64->l_mem->(word64 list # l_mem) l_result` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Closedness self-audit                                                     *)
(* ------------------------------------------------------------------------- *)
let agua_pending_driver_theorems =
 [ "HALF_MODULUS_EQ_WORD64_HALF", HALF_MODULUS_EQ_WORD64_HALF;
   "HALF_MODULUS_ADD_HALF", HALF_MODULUS_ADD_HALF;
   "WORD64_MOD_SUB_HALF", WORD64_MOD_SUB_HALF;
   "U64_W64_HALF_MODULUS", U64_W64_HALF_MODULUS;
   "ONE_LT_HALF_MODULUS", ONE_LT_HALF_MODULUS;
   "CHECKER_ACCEPT_LT_HALF_MODULUS", CHECKER_ACCEPT_LT_HALF_MODULUS;
   "PENDING_MARKER_SPEC", PENDING_MARKER_SPEC;
   "PENDING_MARKER_HIGH", PENDING_MARKER_HIGH;
   "PENDING_MARKER_NE_1", PENDING_MARKER_NE_1;
   "PENDING_MARKER_NE_ACCEPT", PENDING_MARKER_NE_ACCEPT;
   "PENDING_FORWARDED", PENDING_FORWARDED;
   "PENDING_DRIVER_COMPLETED", PENDING_DRIVER_COMPLETED;
   "PENDING_SOURCE_ACCEPT", PENDING_SOURCE_ACCEPT;
   "PENDING_REGISTER_ACCEPT", PENDING_REGISTER_ACCEPT;
   "PENDING_STATUS_VERDICT", PENDING_STATUS_VERDICT;
   "PENDING_EXACT_PROCESS_STATUS", PENDING_EXACT_PROCESS_STATUS ];;

let () =
  List.iter
    (fun (name, th) ->
      if hyp th <> [] || frees (concl th) <> [] then
        failwith ("Non-closed Agua pending driver theorem: " ^ name);
      Printf.printf "[AGUA PENDING DRIVER VERIFIED] %s\n%!" name)
    agua_pending_driver_theorems;
  if List.length (axioms ()) <> 3 then
    failwith "Unexpected HOL Light axiom count in agua_pending_driver";;
