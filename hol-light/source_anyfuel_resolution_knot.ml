(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_prefix;;
open Source_fueled_resolution;;
open Source_resolution_knot;;
open Source_resolution_normal;;

let SOURCE_ANYFUEL_RESOLUTION_CORE = prove
 (`!support env mode anyFuel. source_resolutionStored support env ==> source_resolutionCalls support env(source_pureKnot mode anyFuel)`,
  MESON_TAC[SOURCE_RESOLUTION_KNOT;SOURCE_ANYFUEL_PREFIX_METADATA;SOURCE_ANYFUEL_PREFIX_SHAPE;SOURCE_FUELED_PREFIX_METADATA]);;
let source_anyfuel_resolution_knot_theorems=[
 "SOURCE_ANYFUEL_RESOLUTION_CORE",SOURCE_ANYFUEL_RESOLUTION_CORE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_resolution_knot_theorems;;
