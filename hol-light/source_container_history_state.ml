(* Native-safe static history contract. Its operational service theorem is
   deliberately separate and must be derived from the selected runtime path. *)
open Con_leche;;
open Source_eta_available_values;;
open Source_knot;;
open Source_container_recursor_history;;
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
let SOURCE_CONTAINER_HISTORY_STATE = new_definition
 `source_containerHistoryState S cval env <=> GradedEnvModel S env cval /\ source_envScoped env /\
   source_natCertified S cval env /\ source_wfCertified S cval env /\ source_reduceInvariant S cval env /\
   source_structureLaws S cval env /\ source_natGuarded env /\
   source_runtimeIotaShape env /\ source_etaBuildValues S cval env /\ source_containerRecursorHistoryState S cval env`;;
let SOURCE_CONTAINER_HISTORY_STATE_EMPTY = prove
 (`!S cval. SetTheory S ==> source_containerHistoryState S cval Env_empty`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`]SOURCE_BUILTIN_STATE_EMPTY) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[SOURCE_BUILTIN_STATE] THEN STRIP_TAC] THEN
  REWRITE_TAC[SOURCE_CONTAINER_HISTORY_STATE;SOURCE_RUNTIME_IOTA_SHAPE] THEN
  ASM_REWRITE_TAC[SOURCE_RULES_SCOPE_EMPTY;SOURCE_RULE_RHS_EMPTY;SOURCE_K_SHAPE_EMPTY;
    SOURCE_SORT_GUARD_EMPTY;SOURCE_ETA_BUILD_VALUES_EMPTY;SOURCE_STORED_ETA_GUARDS;
    SOURCE_CONTAINER_RECURSOR_HISTORY_STATE;ENV_EMPTY;ENV_FIND;env_consts;find_const;ALL;distinctness "option"]);;
let SOURCE_CONTAINER_AVAILABLE_HISTORY_STATE = new_definition
 `source_containerAvailableHistoryState S cval env <=> GradedEnvModel S env cval /\ source_envScoped env /\
   source_natCertified S cval env /\ source_wfCertified S cval env /\ source_reduceInvariant S cval env /\
   source_structureLaws S cval env /\ source_natGuarded env /\
   source_runtimeIotaShape env /\ source_etaAvailableValues S cval env /\ source_containerRecursorHistoryState S cval env`;;
let SOURCE_CONTAINER_HISTORY_STATE_AVAILABLE = prove
 (`!S cval env. source_containerHistoryState S cval env ==> source_containerAvailableHistoryState S cval env`,
  REWRITE_TAC[SOURCE_CONTAINER_HISTORY_STATE;SOURCE_CONTAINER_AVAILABLE_HISTORY_STATE] THEN MESON_TAC[SOURCE_ETA_BUILD_AVAILABLE]);;
let SOURCE_CONTAINER_AVAILABLE_HISTORY_STATE_EMPTY = prove
 (`!S cval. SetTheory S ==> source_containerAvailableHistoryState S cval Env_empty`,
  MESON_TAC[SOURCE_CONTAINER_HISTORY_STATE_EMPTY;SOURCE_CONTAINER_HISTORY_STATE_AVAILABLE]);;
let source_container_history_state_theorems=[
 "SOURCE_CONTAINER_HISTORY_STATE_EMPTY",SOURCE_CONTAINER_HISTORY_STATE_EMPTY;
 "SOURCE_CONTAINER_HISTORY_STATE_AVAILABLE",SOURCE_CONTAINER_HISTORY_STATE_AVAILABLE;
 "SOURCE_CONTAINER_AVAILABLE_HISTORY_STATE_EMPTY",SOURCE_CONTAINER_AVAILABLE_HISTORY_STATE_EMPTY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER HISTORY VERIFIED] %s\n%!" name)source_container_history_state_theorems;;
