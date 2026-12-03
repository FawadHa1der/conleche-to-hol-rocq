(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_anyfuel_prefix;;
open Source_container_history_recursive_formers;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_container_recursive_former_history;;
open Source_fueled_history_formers;;
open Source_fueled_resolution;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_ACTUAL_FORMERS_STATE_CORE = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode anyFuel outs st iws.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_anyFuelPrefix ds pins base /\
   source_checkBlockInds(source_pureKnot mode anyFuel)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ (isRec <=> source_blockRawRec p1) /\
   source_checkBlockCtors(source_pureKnot mode anyFuel)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_pureKnot mode anyFuel)out ctx hs css source_emptyNestState=INR(outs,st) ==>
   !phi. source_callsSound S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out phi(source_pureKnot mode anyFuel)`,
  MESON_TAC[SOURCE_FUELED_HISTORY_ACTUAL_FORMERS_CALLS;SOURCE_ANYFUEL_PREFIX_METADATA;SOURCE_ANYFUEL_PREFIX_SHAPE;SOURCE_FUELED_PREFIX_METADATA]);;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_ACTUAL_FORMERS_STATE = prove
 (`!S cval ds r pins base p isRec out cvs p1 ctx hs cr css sorts mode anyFuel outs st iws.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\
   (!phi. source_callsSound S cval(source_flattenEnv base)phi r) /\
   source_anyFuelPrefix ds pins base /\
   source_checkBlockInds r(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ (isRec <=> source_blockRawRec p1) /\
   source_checkBlockCtors cr out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_pureKnot mode anyFuel)out ctx hs css source_emptyNestState=INR(outs,st) ==>
   source_containerAvailableHistoryState S(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out`,
  MESON_TAC[SOURCE_FUELED_HISTORY_ACTUAL_FORMERS_STATE;SOURCE_ANYFUEL_PREFIX_METADATA;SOURCE_ANYFUEL_PREFIX_SHAPE;SOURCE_FUELED_PREFIX_METADATA]);;
let source_anyfuel_container_history_recursive_formers_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_ACTUAL_FORMERS_STATE_CORE",SOURCE_ANYFUEL_CONTAINER_HISTORY_ACTUAL_FORMERS_STATE_CORE;
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_ACTUAL_FORMERS_STATE",SOURCE_ANYFUEL_CONTAINER_HISTORY_ACTUAL_FORMERS_STATE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_container_history_recursive_formers_theorems;;
