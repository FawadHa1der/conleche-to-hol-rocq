(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_accepted_former_unitlike;;
open Source_accepted_root_records;;
open Source_anyfuel_prefix;;
open Source_fueled_nonrecursive_formers;;
open Source_fueled_resolution;;
open Source_nonrecursive_former_install;;

let SOURCE_ANYFUEL_NONRECURSIVE_FORMERS_UNIT_TYPES = prove
 (`!S cval ds r pins base p isRec out cvs p1 ctx hs cr css sorts mode anyFuel outs st iws.
   SetTheory S /\ source_unitTypes S cval(source_flattenEnv base) /\
   source_anyFuelPrefix ds pins base /\
   source_checkBlockInds r(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ ~source_blockRawRec p1 /\
   source_checkBlockCtors cr out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_pureKnot mode anyFuel)out ctx hs css source_emptyNestState=INR(outs,st) ==>
   source_unitTypes S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out`,
  MESON_TAC[SOURCE_FUELED_NONRECURSIVE_FORMERS_UNIT_TYPES;SOURCE_ANYFUEL_PREFIX_METADATA;SOURCE_ANYFUEL_PREFIX_SHAPE;SOURCE_FUELED_PREFIX_METADATA]);;
let source_anyfuel_nonrecursive_former_install_theorems=[
 "SOURCE_ANYFUEL_NONRECURSIVE_FORMERS_UNIT_TYPES",SOURCE_ANYFUEL_NONRECURSIVE_FORMERS_UNIT_TYPES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_nonrecursive_former_install_theorems;;
