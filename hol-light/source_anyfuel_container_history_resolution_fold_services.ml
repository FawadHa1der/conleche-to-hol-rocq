(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_anyfuel_prefix;;
open Source_container_ctor_history_install;;
open Source_container_history_nonrecursive_prior_fields;;
open Source_container_history_resolution_fold_services;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_fueled_resolution;;
open Source_resolution_declaration_store;;
open Source_resolution_eta_fold;;
open Source_resolution_formers;;
open Source_resolution_knot;;
open Source_resolution_native;;
open Source_resolution_table_fold;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_FOLD_RESOLUTION_METADATA = prove
 (`!ds. !r:source_calls. !pins out. source_anyFuelPrefix ds pins out ==>
   source_storedResolved(source_flattenEnv out)(source_flattenEnv out) /\
   source_resolutionProjections(source_flattenEnv out)(source_flattenEnv out) /\
   source_resolutionInstalledHeads(source_flattenEnv out)(source_flattenEnv out)`,
  MESON_TAC[SOURCE_FUELED_RESOLUTION_METADATA;SOURCE_ANYFUEL_PREFIX_METADATA;SOURCE_ANYFUEL_PREFIX_SHAPE;SOURCE_FUELED_PREFIX_METADATA]);;
let source_anyfuel_container_history_resolution_fold_services_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_FOLD_RESOLUTION_METADATA",SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_FOLD_RESOLUTION_METADATA];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_container_history_resolution_fold_services_theorems;;
