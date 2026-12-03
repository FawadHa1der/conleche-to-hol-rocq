(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_anyfuel_prefix;;
open Source_builtin_initial;;
open Source_builtin_state;;
open Source_container_available_history_services;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_container_recursor_history_services;;
open Source_eta_available_values;;
open Source_eta_build_family;;
open Source_fueled_core;;
open Source_fueled_resolution;;
open Source_k_capability_state;;
open Source_knot;;
open Source_nat_availability;;
open Source_resolution_eta_guards;;
open Source_rule_rhs_install;;
open Source_rule_scope_install;;
open Source_runtime_iota_shape;;
open Source_sort_capability_state;;
open Source_structure_invariant;;
open Source_structure_services;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_STATE_CORE = prove
 (`!S cval env phi mode anyFuel. SetTheory S /\ source_containerHistoryState S cval env /\ source_verifiedChecks mode ==>
   source_callsSound S cval env phi(source_pureKnot mode anyFuel)`,
  MESON_TAC[SOURCE_FUELED_HISTORY_CALLS;SOURCE_ANYFUEL_PREFIX_METADATA;SOURCE_ANYFUEL_PREFIX_SHAPE;SOURCE_FUELED_PREFIX_METADATA]);;

let SOURCE_ANYFUEL_CONTAINER_AVAILABLE_HISTORY_STATE_CORE = prove
 (`!S cval env phi mode anyFuel. SetTheory S /\ source_containerAvailableHistoryState S cval env /\ source_verifiedChecks mode ==>
   source_callsSound S cval env phi(source_pureKnot mode anyFuel)`,
  MESON_TAC[SOURCE_FUELED_AVAILABLE_HISTORY_CALLS;SOURCE_ANYFUEL_PREFIX_METADATA;SOURCE_ANYFUEL_PREFIX_SHAPE;SOURCE_FUELED_PREFIX_METADATA]);;
let source_anyfuel_container_history_services_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_STATE_CORE",SOURCE_ANYFUEL_CONTAINER_HISTORY_STATE_CORE;
 "SOURCE_ANYFUEL_CONTAINER_AVAILABLE_HISTORY_STATE_CORE",SOURCE_ANYFUEL_CONTAINER_AVAILABLE_HISTORY_STATE_CORE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_container_history_services_theorems;;
