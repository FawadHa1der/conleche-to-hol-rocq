(* The preceding accepted environment may contain earlier generated recursors.
   Its actual historical checker services are used throughout this proof. *)
(* Installation retains the constructed recursive core and every previous
   former presentation at the actual installed former readings. *)
open Con_leche;;
open Source_container_history_services;;
open Source_container_lfp_state;;
open Source_nonrecursive_former_install;;
open Source_recorded_lfp_data;;
open Source_resolution_fields;;
open Source_stored_lfp_data;;
open Source_stored_lfp_domain_state;;
open Source_container_history_state;;
open Source_container_history_state;;
open Source_container_ctor_history_install;;
open Source_container_history_accepted_recursive_lfp_core;;
open Source_recorded_lfp_state;;
open Source_recorded_container_lfp_state;;
open Source_stored_lfp_names;;
let SOURCE_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_FORMER_STATE = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode outs st iws blocks.
   SetTheory S /\ source_blockLevelParams p /\ source_containerHistoryState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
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
   source_lfpContainerFormerState S out(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)(APPEND blocks[source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs]) /\
   source_lfpNameCoverage out(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)(APPEND blocks[source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lfpCore S(source_recordedLfpData S cval(source_flattenEnv base)ctx iws p1 outs)` ASSUME_TAC THENL
   [MATCH_MP_TAC(SPEC_ALL SOURCE_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_LFP_CORE) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_retainedNames cval(source_flattenEnv base)(source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 outs cvs)out` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_RECORDED_FORMER_READINGS] THEN ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_RETAINED];ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_RECORDED_CONTAINER_LFP_FORMER_STATE THEN
    MAP_EVERY EXISTS_TAC[`source_core mode`;`p:source_block_shape`;`isRec:bool`;`hs:kexpr list`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_STATE;SOURCE_CONTAINER_AVAILABLE_HISTORY_STATE];ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_STATE_CORE;SOURCE_CONTAINER_AVAILABLE_HISTORY_STATE_CORE];
      ASM_MESON_TAC[SOURCE_LFP_CONTAINER_SUPPORTED_STATE;SOURCE_LFP_CONTAINER_READING_STATE]];
    MATCH_MP_TAC SOURCE_LFP_NAME_COVERAGE_APPEND THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_LFP_NAME_COVERAGE_EXTEND THEN
      MAP_EVERY EXISTS_TAC[`source_flattenEnv base`;`cval:kname->(kname->num)->V`] THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_CONTAINER_SUPPORTED_STATE];
      ASM_REWRITE_TAC[SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_FROZENVALUES;SOURCE_LFP_FROZENENV]]]);;
let source_container_history_accepted_recursive_former_state_theorems=["SOURCE_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_FORMER_STATE",SOURCE_CONTAINER_HISTORY_ACCEPTED_RECURSIVE_FORMER_STATE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACCEPTED RECURSIVE FORMER STATE VERIFIED] %s\n%!" name)source_container_history_accepted_recursive_former_state_theorems;;
