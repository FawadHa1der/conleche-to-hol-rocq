(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_accepted_structural;;
open Source_anyfuel_prefix;;
open Source_declaration_iota_scope;;
open Source_fueled_resolution;;
open Source_fueled_scopes;;
open Source_full_decl_scope;;
open Source_structural_knot;;

let SOURCE_ANYFUEL_ACCEPTED_FORMERS_STRUCTURAL_CORE = prove
 (`!ds r pins base p isRec out cvs p1 mode anyFuel.
   source_anyFuelPrefix ds pins base /\
   source_checkBlockInds r(source_flattenEnv base)p isRec=INR(out,cvs,p1) ==>
   source_callsShift out(source_pureKnot mode anyFuel) /\ source_callsFrames out(source_pureKnot mode anyFuel)`,
  MESON_TAC[SOURCE_FUELED_FORMERS_STRUCTURAL;SOURCE_ANYFUEL_PREFIX_METADATA;SOURCE_ANYFUEL_PREFIX_SHAPE;SOURCE_FUELED_PREFIX_METADATA]);;
let source_anyfuel_accepted_structural_theorems=[
 "SOURCE_ANYFUEL_ACCEPTED_FORMERS_STRUCTURAL_CORE",SOURCE_ANYFUEL_ACCEPTED_FORMERS_STRUCTURAL_CORE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_accepted_structural_theorems;;
