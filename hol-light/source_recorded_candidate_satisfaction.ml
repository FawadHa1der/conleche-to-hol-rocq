(* The checked former prefix satisfies the root annotation context for
   every typed candidate tuple, at its actual stored parameter frame. *)
open Con_leche;;
open Source_former_context_transfer;;
open Source_accepted_stored_lfp;;
open Source_recorded_lfp_data;;
open Source_nonrecursive_former_install;;
let SOURCE_RECORDED_CANDIDATE_SATISFACTION = prove
 (`!S cval env phi r p isRec out cvs p1 first ctx hs iws outs D params X.
   SetTheory S /\ GradedEnvModel S env cval /\ (!psi. source_callsSound S cval env psi r) /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_nthOption cvs 0=SOME first /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   D=source_recordedLfpData S cval env ctx iws p1 outs /\ source_lfpParamSat S D phi params /\
   c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi params)X ==>
   GSat S(source_recordedFormerReadings S cval env ctx iws p1 outs cvs)out
    (source_variableContext(APPEND(source_ctxParams ctx)hs))phi(source_lfpFrame S D phi params X)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lfpParams D=source_formerParameters(source_bs_nP p)first` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_ACCEPTED_STORED_LFP_PARAMETERS THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`hs:kexpr list`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(ASSUME `source_lfpParamSat S D phi params`) THEN
  REWRITE_TAC[ASSUME `D=source_recordedLfpData S cval env ctx iws p1 outs`;SOURCE_RECORDED_LFP_PARAM_SAT] THEN
  REWRITE_TAC[GSYM(ASSUME `D=source_recordedLfpData S cval env ctx iws p1 outs`);
   ASSUME `source_lfpParams D=source_formerParameters(source_bs_nP p)first`] THEN
  DISCH_THEN(X_CHOOSE_THEN `base:num->V`(X_CHOOSE_THEN `values:V list` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `c_inTupleSpace(st_core S)(Level_eval phi(source_ctxSort ctx))(LENGTH(source_ctxNames ctx))
   (source_acceptedIndexSpace S cval env phi ctx base values(iws phi))X` ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_LEVEL;SOURCE_LFP_SORT;SOURCE_LFP_WIDTH]
    (REWRITE_RULE[ASSUME `D=source_recordedLfpData S cval env ctx iws p1 outs`;
     ASSUME `params=source_consValues values base`;SOURCE_RECORDED_LFP_INDEX]
     (ASSUME `c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)
      (source_lfpIndexSpace S D phi params)X`))) THEN REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_RECORDED_LFP_FRAME;SOURCE_RECORDED_FORMER_READINGS] THEN
  MATCH_MP_TAC SOURCE_INSTALLED_FORMER_CANDIDATE_CONTEXT THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`p1:source_block_shape`;`first:constant_val`] THEN
  ASM_REWRITE_TAC[]);;
let source_recorded_candidate_satisfaction_theorems=[
 "SOURCE_RECORDED_CANDIDATE_SATISFACTION",SOURCE_RECORDED_CANDIDATE_SATISFACTION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECORDED CANDIDATE SATISFACTION VERIFIED] %s\n%!" name)source_recorded_candidate_satisfaction_theorems;;
