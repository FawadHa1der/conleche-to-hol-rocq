(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_anyfuel_prefix;;
open Source_eta_names_block;;
open Source_eta_names_fold;;
open Source_eta_names_values;;
open Source_fueled_resolution;;

let SOURCE_ANYFUEL_ACCEPTED_FOLD_ETA_NAMES = prove
 (`!ds. !r:source_calls. !pins out. source_anyFuelPrefix ds pins out ==>
   source_etaNames(source_flattenEnv out)(source_flattenEnv out)`,
  MESON_TAC[SOURCE_FUELED_PREFIX_METADATA;SOURCE_ANYFUEL_PREFIX_METADATA;SOURCE_ANYFUEL_PREFIX_SHAPE;SOURCE_FUELED_PREFIX_METADATA]);;
let source_anyfuel_eta_names_fold_theorems=[
 "SOURCE_ANYFUEL_ACCEPTED_FOLD_ETA_NAMES",SOURCE_ANYFUEL_ACCEPTED_FOLD_ETA_NAMES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_eta_names_fold_theorems;;
