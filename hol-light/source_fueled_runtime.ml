(* Runtime syntax is a step invariant at every supplied operation record.
   A mixed-fuel declaration run therefore needs no homogeneous prefix fold. *)
open Con_leche;;
open Source_runtime_iota_shape;;
open Source_declaration_iota_scope;;
open Source_block_iota_scopes;;
open Source_rule_scope_install;;
open Source_k_capability_fold;;
open Source_sort_capability_fold;;
open Source_resolution_eta_fold;;
open Source_container_history_state;;
open Source_container_history_installed_state;;
let SOURCE_FUELED_RUNTIME_DECL = prove
 (`!decl r pins fe out.
   source_runtimeIotaShape(source_flattenEnv fe) /\ source_checkFullDecl r pins fe decl=INR out ==>
   source_runtimeIotaShape(source_flattenEnv out)`,
  REWRITE_TAC[SOURCE_RUNTIME_IOTA_SHAPE] THEN
  MESON_TAC[SOURCE_FULL_DECL_IOTA_SCOPE;SOURCE_IOTA_SCOPED;SOURCE_K_FULL_DECL_CAPABILITY;
    SOURCE_SORT_FULL_DECL_CAPABILITY;SOURCE_FULL_DECL_STORED_ETA]);;
let SOURCE_FUELED_INSTALLED_RUNTIME = prove
 (`!S cval blocks decl r pins fe out.
   source_containerHistoryInstalledState S(source_flattenEnv fe)cval blocks /\
   source_checkFullDecl r pins fe decl=INR out ==>
   source_runtimeIotaShape(source_flattenEnv out)`,
  REWRITE_TAC[SOURCE_CONTAINER_HISTORY_INSTALLED_STATE;SOURCE_CONTAINER_HISTORY_STATE] THEN
  MESON_TAC[SOURCE_FUELED_RUNTIME_DECL]);;
let source_fueled_runtime_theorems=[
 "SOURCE_FUELED_RUNTIME_DECL",SOURCE_FUELED_RUNTIME_DECL;
 "SOURCE_FUELED_INSTALLED_RUNTIME",SOURCE_FUELED_INSTALLED_RUNTIME];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FUELED RUNTIME VERIFIED] %s\n%!" name)source_fueled_runtime_theorems;;
