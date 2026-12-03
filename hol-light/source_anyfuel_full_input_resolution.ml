(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_prefix;;
open Source_canonical_annotation_support;;
open Source_declaration_checks;;
open Source_fueled_resolution;;
open Source_full_input_resolution;;
open Source_infer_input_constants;;
open Source_knot;;
open Source_literal_checked;;
open Source_literal_guard_names;;

let SOURCE_ANYFUEL_CORE_INPUT_RESOLVED = prove
 (`!mode anyFuel env d e ty. source_projectionNames env /\ source_annotationsResolve env e /\
   source_call_infer(source_pureKnot mode anyFuel)env d e=INR ty ==> source_constsResolve env e`,
  MESON_TAC[SOURCE_KNOT_INPUT_RESOLVED;SOURCE_ANYFUEL_PREFIX_METADATA;SOURCE_ANYFUEL_PREFIX_SHAPE;SOURCE_FUELED_PREFIX_METADATA]);;
let source_anyfuel_full_input_resolution_theorems=[
 "SOURCE_ANYFUEL_CORE_INPUT_RESOLVED",SOURCE_ANYFUEL_CORE_INPUT_RESOLVED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_full_input_resolution_theorems;;
