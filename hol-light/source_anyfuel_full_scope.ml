(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_prefix;;
open Source_block_pass;;
open Source_block_pass_records;;
open Source_block_tail;;
open Source_fueled_resolution;;
open Source_fueled_scopes;;
open Source_full_dispatch;;
open Source_inference;;
open Source_table_records;;
open Source_table_scope;;

let SOURCE_ANYFUEL_FULL_FOLD_PROJECTION_SCOPE = prove
 (`!ds. !r:source_calls. !pins out. source_anyFuelPrefix ds pins out ==>
   source_projectionScoped(source_flattenEnv out)`,
  MESON_TAC[SOURCE_FUELED_PREFIX_SCOPES;SOURCE_ANYFUEL_PREFIX_METADATA;SOURCE_ANYFUEL_PREFIX_SHAPE;SOURCE_FUELED_PREFIX_METADATA]);;
let source_anyfuel_full_scope_theorems=[
 "SOURCE_ANYFUEL_FULL_FOLD_PROJECTION_SCOPE",SOURCE_ANYFUEL_FULL_FOLD_PROJECTION_SCOPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_full_scope_theorems;;
