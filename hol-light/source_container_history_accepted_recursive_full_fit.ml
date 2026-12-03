(* Derive full fit monotonicity for the actual accepted recorded block,
   including returned indices outside its index domain. *)
open Con_leche;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_container_lfp_state;;
open Source_accepted_stored_lfp;;
open Source_container_history_accepted_recursive_rows;;
open Source_recorded_full_fit_mono;;
open Source_recorded_lfp_signature;;
open Source_accepted_lfp;;
open Source_recorded_lfp_data;;
let SOURCE_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_FULL_FIT_MONO = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode outs st iws blocks.
   SetTheory S /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR base /\
   source_checkBlockInds(source_core mode)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ (isRec <=> source_blockRawRec p1) /\
   source_checkBlockCtors(source_core mode)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestUniform ctx css=INR T /\
   source_nestRoot(source_core mode)out ctx hs css source_emptyNestState=INR(outs,st) /\
   source_lfpContainerSupportedState S(source_flattenEnv base)cval blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpCtorSyntaxCoverage(source_flattenEnv base)blocks /\
   source_lfpCtorReturnGuardCoverage(source_flattenEnv base)blocks /\
   source_lfpCtorResultCoverage(source_flattenEnv base)blocks /\ source_lfpFieldBoundCoverage S blocks /\
   source_checkAbsCtorSortsAll(source_core mode)out ctx css outs=INR T ==>
   source_lfpFullFitMono S(source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?first. source_nthOption(cvs:constant_val list)0=SOME first`
   (X_CHOOSE_THEN `first:constant_val` ASSUME_TAC) THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_STORED_FIRST];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpParams(source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs)=
    source_formerParameters(source_bs_nP p)first` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_STORED_LFP_PARAMETERS];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_RECORDED_FULL_FIT_MONO THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC[`phi:kname->num`;`params:num->V`] THEN
  REWRITE_TAC[SOURCE_RECORDED_LFP_PARAM_SAT] THEN
  ONCE_REWRITE_TAC[ASSUME `source_lfpParams(source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs)=
    source_formerParameters(source_bs_nP p)first`] THEN
  DISCH_THEN(X_CHOOSE_THEN `rho:num->V`(X_CHOOSE_THEN `values:V list`(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
  EXISTS_TAC `\m j i. source_kindOrdinary(source_getDefault(FST(source_getDefault(source_getDefault outs m[])j([],EBVar 0)))i SourceOrdinary)` THEN
  MP_TAC(SPEC_ALL SOURCE_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_ROWS) THEN
  ASM_REWRITE_TAC[SOURCE_ACCEPTED_INDEX_SPACE]);;
let source_container_history_accepted_recursive_full_fit_theorems=["SOURCE_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_FULL_FIT_MONO",SOURCE_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_FULL_FIT_MONO];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACCEPTED RECURSIVE FULL FIT VERIFIED] %s\n%!" name)source_container_history_accepted_recursive_full_fit_theorems;;
