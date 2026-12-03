(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_accepted_positivity;;
open Source_anyfuel_prefix;;
open Source_fueled_positivity;;
open Source_fueled_resolution;;
open Source_positivity_gaps;;

let SOURCE_ANYFUEL_ACCEPTED_FORMERS_WHNF_FRAMES = prove
 (`!ds r pins base p isRec out cvs p1 mode anyFuel.
   source_anyFuelPrefix ds pins base /\
   source_checkBlockInds r(source_flattenEnv base)p isRec=INR(out,cvs,p1) ==>
   source_whnfFrames(source_pureKnot mode anyFuel)out`,
  MESON_TAC[SOURCE_FUELED_FORMERS_WHNF_FRAMES;SOURCE_ANYFUEL_PREFIX_METADATA;SOURCE_ANYFUEL_PREFIX_SHAPE;SOURCE_FUELED_PREFIX_METADATA]);;
let source_anyfuel_accepted_positivity_theorems=[
 "SOURCE_ANYFUEL_ACCEPTED_FORMERS_WHNF_FRAMES",SOURCE_ANYFUEL_ACCEPTED_FORMERS_WHNF_FRAMES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_accepted_positivity_theorems;;
