(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_anyfuel_prefix;;
open Source_fueled_resolution;;
open Source_fueled_scopes;;
open Source_full_dispatch;;
open Source_full_invariant;;
open Source_full_table_names;;
open Source_inference;;
open Source_result_geometry;;
open Source_table_ctor_retention;;
open Source_table_invariant;;
open Source_table_names;;
open Source_table_records;;

let SOURCE_ANYFUEL_FULL_FOLD_PROJECTION_NAMES = prove
 (`!ds. !r:source_calls. !pins out. source_anyFuelPrefix ds pins out ==>
   source_projectionNames(source_flattenEnv out)`,
  MESON_TAC[SOURCE_FULL_PROJECTION_NAMES;SOURCE_FUELED_PREFIX_SHAPE;SOURCE_ANYFUEL_PREFIX_METADATA;SOURCE_ANYFUEL_PREFIX_SHAPE;SOURCE_FUELED_PREFIX_METADATA]);;
let source_anyfuel_full_table_names_theorems=[
 "SOURCE_ANYFUEL_FULL_FOLD_PROJECTION_NAMES",SOURCE_ANYFUEL_FULL_FOLD_PROJECTION_NAMES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_full_table_names_theorems;;
