(* The checker state admits primitive and previously constructed general
   recursors. Recursive service correctness is a theorem of this concrete
   state, rather than an assumed bounded-iota callback. *)
open Con_leche;;
open Source_knot;;
open Source_recursor_history_services;;
open Source_runtime_iota_shape;;
open Source_structure_services;;
open Source_structure_invariant;;
open Source_nat_availability;;
open Source_builtin_initial;;
open Source_builtin_state;;
open Source_eta_build_family;;
open Source_k_capability_state;;
open Source_sort_capability_state;;
open Source_rule_scope_install;;
open Source_rule_rhs_install;;
open Source_resolution_eta_guards;;
let SOURCE_HISTORY_STATE = new_definition
 `source_historyState S cval env <=> GradedEnvModel S env cval /\ source_envScoped env /\
   source_natCertified S cval env /\ source_wfCertified S cval env /\ source_reduceInvariant S cval env /\
   source_structureLaws S cval env /\ source_natGuarded env /\
   source_runtimeIotaShape env /\ source_etaBuildValues S cval env /\ source_recursorHistoryState S cval env`;;
let SOURCE_HISTORY_STATE_KNOT = prove
 (`!S cval env phi. SetTheory S /\ source_historyState S cval env ==>
   !fuel mode. source_verifiedChecks mode ==> source_callsSound S cval env phi(source_pureKnot mode fuel)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_HISTORY_STATE;SOURCE_STRUCTURE_LAWS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `natLit_wf env ==> source_natLitSupported env` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NAT_GUARDED_READY];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_STRUCTURE_CERTIFIED_KNOT THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC[`fuel:num`;`mode:source_mode`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC[`d:num`;`e:kexpr`;`result:kexpr`] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `mode:source_mode`;`fuel:num`;`d:num`;`e:kexpr`;`result:kexpr`]SOURCE_RECURSOR_HISTORY_IOTA) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC(SPECL[`n:num`;`mode:source_mode`](ASSUME
      `!k mode'. k<=fuel /\ source_verifiedChecks mode' ==>
       source_callsSound S cval env phi(source_pureKnot mode' k)`)) THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]]);;
let SOURCE_HISTORY_STATE_CORE = prove
 (`!S cval env phi mode. SetTheory S /\ source_historyState S cval env /\ source_verifiedChecks mode ==>
   source_callsSound S cval env phi(source_core mode)`,
  REWRITE_TAC[SOURCE_CORE] THEN MESON_TAC[SOURCE_HISTORY_STATE_KNOT]);;
let SOURCE_HISTORY_STATE_EMPTY = prove
 (`!S cval. SetTheory S ==> source_historyState S cval Env_empty`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`]SOURCE_BUILTIN_STATE_EMPTY) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[SOURCE_BUILTIN_STATE] THEN STRIP_TAC] THEN
  REWRITE_TAC[SOURCE_HISTORY_STATE;SOURCE_RUNTIME_IOTA_SHAPE] THEN
  ASM_REWRITE_TAC[SOURCE_RULES_SCOPE_EMPTY;SOURCE_RULE_RHS_EMPTY;SOURCE_K_SHAPE_EMPTY;
    SOURCE_SORT_GUARD_EMPTY;SOURCE_ETA_BUILD_VALUES_EMPTY;SOURCE_STORED_ETA_GUARDS;
    SOURCE_RECURSOR_HISTORY_STATE;ENV_EMPTY;ENV_FIND;env_consts;find_const;ALL;distinctness "option"]);;
let source_history_state_theorems=[
 "SOURCE_HISTORY_STATE_KNOT",SOURCE_HISTORY_STATE_KNOT;
 "SOURCE_HISTORY_STATE_CORE",SOURCE_HISTORY_STATE_CORE;
 "SOURCE_HISTORY_STATE_EMPTY",SOURCE_HISTORY_STATE_EMPTY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE HISTORY STATE VERIFIED] %s\n%!" name)source_history_state_theorems;;
