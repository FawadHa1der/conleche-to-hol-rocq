(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_accepted_lfp;;
open Source_anyfuel_container_history_accepted_stored_field_bounds;;
open Source_anyfuel_prefix;;
open Source_container_ctor_history_install;;
open Source_container_history_accepted_fields_bound_on;;
open Source_container_history_accepted_stored_field_bounds;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_nested_telescope_steps;;
open Source_recursive_candidate_frames;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_FIELDS_BOUND_ON = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode anyFuel outs st iws first phi rho values m j fs.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_anyFuelPrefix ds pins base /\
   source_checkBlockInds(source_pureKnot mode anyFuel)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ (isRec <=> source_blockRawRec p1) /\
   source_checkBlockCtors(source_pureKnot mode anyFuel)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestUniform ctx css=INR T /\
   source_nestRoot(source_pureKnot mode anyFuel)out ctx hs css source_emptyNestState=INR(outs,st) /\
   source_checkAbsCtorSortsAll(source_pureKnot mode anyFuel)out ctx css outs=INR T /\
   source_nthOption cvs 0=SOME first /\
   source_spineFit S cval(source_flattenEnv base)phi rho(source_formerParameters(source_bs_nP p)first)values /\
   m<LENGTH(source_ctxNames ctx) /\ source_nthOption(source_recordedFields ctx p1 outs m)j=SOME fs ==>
   source_fieldsBoundOn S cval(source_flattenEnv base)phi(Level_eval phi(source_ctxSort ctx))
    (source_candidateRel S cval(source_flattenEnv base)phi(source_consValues values rho)
     (Level_eval phi(source_ctxSort ctx))(LENGTH(source_ctxNames ctx))(source_contextIndices ctx)(iws phi)
     (source_acceptedIndexSpace S cval(source_flattenEnv base)phi ctx rho values(iws phi)))fs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_FIELDS_BOUND_ON] THEN
  MAP_EVERY X_GEN_TAC[`sigma:num->V`;`sigma':num->V`] THEN REWRITE_TAC[SOURCE_CANDIDATE_REL] THEN
  DISCH_THEN(X_CHOOSE_THEN `X:num->V`(X_CHOOSE_THEN `Y:num->V` STRIP_ASSUME_TAC)) THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[SOURCE_CANDIDATE_FRAME;GSYM SOURCE_ACCEPTED_FRAME] THEN
  MATCH_MP_TAC(SPEC_ALL SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_FIELD_BOUND) THEN ASM_REWRITE_TAC[]);;
let source_anyfuel_container_history_accepted_fields_bound_on_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_FIELDS_BOUND_ON",SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_FIELDS_BOUND_ON];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_container_history_accepted_fields_bound_on_theorems;;
