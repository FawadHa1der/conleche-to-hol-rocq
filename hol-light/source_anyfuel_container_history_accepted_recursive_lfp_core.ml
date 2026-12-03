(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_accepted_lfp;;
open Source_anyfuel_container_history_accepted_recursive_rows;;
open Source_anyfuel_prefix;;
open Source_container_ctor_history_install;;
open Source_container_history_accepted_recursive_lfp_core;;
open Source_container_history_accepted_recursive_rows;;
open Source_container_history_accepted_stored_lfp;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_container_lfp_state;;
open Source_recorded_lfp_core;;
open Source_recorded_lfp_data;;
open Source_recorded_lfp_signature;;

let SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_LFP_CORE = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode anyFuel outs st iws blocks.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_anyFuelPrefix ds pins base /\
   source_checkBlockInds(source_pureKnot mode anyFuel)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ (isRec <=> source_blockRawRec p1) /\
   source_checkBlockCtors(source_pureKnot mode anyFuel)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestUniform ctx css=INR T /\
   source_nestRoot(source_pureKnot mode anyFuel)out ctx hs css source_emptyNestState=INR(outs,st) /\
   source_lfpContainerSupportedState S(source_flattenEnv base)cval blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpCtorSyntaxCoverage(source_flattenEnv base)blocks /\
   source_lfpCtorReturnGuardCoverage(source_flattenEnv base)blocks /\
   source_lfpCtorResultCoverage(source_flattenEnv base)blocks /\ source_lfpFieldBoundCoverage S blocks /\
   source_checkAbsCtorSortsAll(source_pureKnot mode anyFuel)out ctx css outs=INR T ==>
   source_lfpCore S(source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?first. source_nthOption(cvs:constant_val list)0=SOME first`
   (X_CHOOSE_THEN `first:constant_val` ASSUME_TAC) THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_STORED_FIRST];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpParams(source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs)=
    source_formerParameters(source_bs_nP p)first` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_ACCEPTED_STORED_LFP_PARAMETERS];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_RECORDED_LFP_CORE THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC[`phi:kname->num`;`params:num->V`] THEN
  REWRITE_TAC[SOURCE_RECORDED_LFP_PARAM_SAT] THEN
  ONCE_REWRITE_TAC[ASSUME `source_lfpParams(source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs)=
    source_formerParameters(source_bs_nP p)first`] THEN
  DISCH_THEN(X_CHOOSE_THEN `rho:num->V`(X_CHOOSE_THEN `values:V list`(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
  EXISTS_TAC `\m j i. source_kindOrdinary(source_getDefault(FST(source_getDefault(source_getDefault outs m[])j([],EBVar 0)))i SourceOrdinary)` THEN
  MP_TAC(SPEC_ALL SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_ROWS) THEN
  ASM_REWRITE_TAC[SOURCE_ACCEPTED_INDEX_SPACE]);;
let source_anyfuel_container_history_accepted_recursive_lfp_core_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_LFP_CORE",SOURCE_ANYFUEL_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_LFP_CORE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_container_history_accepted_recursive_lfp_core_theorems;;
