(* Arbitrary-fuel source interface corresponding to CheckerBase.fueledOps.
   No bound or monotonicity of fuel is used. The standard core is one
   specialization; the native-history services quantify over every fuel. *)
open Con_leche;;
open Source_knot;;
open Source_container_history_state;;
open Source_container_history_services;;
open Source_container_history_installed_state;;
let SOURCE_FUELED_CORE = new_definition
 `source_fueledCore mode fuel=source_pureKnot mode fuel`;;
let SOURCE_FUELED_CORE_DEFAULT = prove
 (`!mode. source_fueledCore mode source_checkFuel=source_core mode`,
  REWRITE_TAC[SOURCE_FUELED_CORE;SOURCE_CORE]);;
let SOURCE_FUELED_HISTORY_CALLS = prove
 (`!S cval env phi mode fuel.
   SetTheory S /\ source_containerHistoryState S cval env /\ source_verifiedChecks mode ==>
   source_callsSound S cval env phi(source_pureKnot mode fuel)`,
  MESON_TAC[SOURCE_CONTAINER_HISTORY_STATE_KNOT]);;
let SOURCE_FUELED_AVAILABLE_HISTORY_CALLS = prove
 (`!S cval env phi mode fuel.
   SetTheory S /\ source_containerAvailableHistoryState S cval env /\ source_verifiedChecks mode ==>
   source_callsSound S cval env phi(source_pureKnot mode fuel)`,
  MESON_TAC[SOURCE_CONTAINER_AVAILABLE_HISTORY_STATE_KNOT]);;
let SOURCE_FUELED_INSTALLED_CALLS = prove
 (`!S cval env blocks phi mode fuel.
   SetTheory S /\ source_containerHistoryInstalledState S env cval blocks /\ source_verifiedChecks mode ==>
   source_callsSound S cval env phi(source_fueledCore mode fuel)`,
  REWRITE_TAC[SOURCE_FUELED_CORE;SOURCE_CONTAINER_HISTORY_INSTALLED_STATE] THEN
  MESON_TAC[SOURCE_FUELED_HISTORY_CALLS]);;
let source_fueled_core_theorems=[
 "SOURCE_FUELED_CORE_DEFAULT",SOURCE_FUELED_CORE_DEFAULT;
 "SOURCE_FUELED_HISTORY_CALLS",SOURCE_FUELED_HISTORY_CALLS;
 "SOURCE_FUELED_AVAILABLE_HISTORY_CALLS",SOURCE_FUELED_AVAILABLE_HISTORY_CALLS;
 "SOURCE_FUELED_INSTALLED_CALLS",SOURCE_FUELED_INSTALLED_CALLS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FUELED CORE VERIFIED] %s\n%!" name)source_fueled_core_theorems;;
