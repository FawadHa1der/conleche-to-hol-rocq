(* The static checker contract is unchanged; only exact recursor history is narrowed. *)
open Con_leche;;
open Source_history_static_state;;
open Source_container_history_state;;
let SOURCE_CONTAINER_HISTORY_STATIC = prove
 (`!S cval env. source_containerHistoryState S cval env ==> source_historyStaticState S cval env`,
  REWRITE_TAC[SOURCE_CONTAINER_HISTORY_STATE;SOURCE_HISTORY_STATIC_STATE] THEN MESON_TAC[]);;
let SOURCE_CONTAINER_HISTORY_FROM_STATIC = prove
 (`!S cval env. source_historyStaticState S cval env /\ source_runtimeIotaShape env /\
   source_containerRecursorHistoryState S cval env ==> source_containerHistoryState S cval env`,
  REWRITE_TAC[SOURCE_CONTAINER_HISTORY_STATE;SOURCE_HISTORY_STATIC_STATE] THEN MESON_TAC[]);;

let source_container_history_static_bridge_theorems=[
 "SOURCE_CONTAINER_HISTORY_STATIC",SOURCE_CONTAINER_HISTORY_STATIC;
 "SOURCE_CONTAINER_HISTORY_FROM_STATIC",SOURCE_CONTAINER_HISTORY_FROM_STATIC];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER HISTORY PRESERVATION VERIFIED] %s\n%!" name)source_container_history_static_bridge_theorems;;
