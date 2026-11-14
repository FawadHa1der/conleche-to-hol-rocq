(* Actual accepted former parameter comparisons construct the stored
   coherence law for every member and every raw fitting valuation. *)
open Con_leche;;
open Source_stored_lfp_parameters;;
open Source_recorded_lfp_signature;;
open Source_block_parameter_fit;;
let SOURCE_RECORDED_LFP_PARAMETER_COHERENCE = prove
 (`!S cval env r p isRec out cvs p1 ctx hs iws outs.
   SetTheory S /\ (!phi. source_callsSound S cval env phi r) /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) ==>
   source_lfpParameterCoherence S(source_recordedLfpData S cval env ctx iws p1 outs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?first. source_nthOption(cvs:constant_val list)0=SOME first`
   (X_CHOOSE_THEN `first:constant_val` ASSUME_TAC) THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_STORED_FIRST];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpParams(source_recordedLfpData S cval env ctx iws p1 outs)=
   source_formerParameters(source_bs_nP p)first` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_STORED_LFP_PARAMETERS];ALL_TAC] THEN
  SUBGOAL_THEN `source_ctxNumParams ctx=source_bs_nP p` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_CONTEXT_LAYOUT];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_LFP_PARAMETER_COHERENCE;CONJUNCT1(SPEC_ALL SOURCE_RECORDED_LFP_RAW)] THEN
  MAP_EVERY X_GEN_TAC[`m:num`;`n:kname`;`phi:kname->num`;`base:num->V`;`values:V list`] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
   `cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;`m:num`;`n:kname`]
   SOURCE_ACCEPTED_STORED_POSITION) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:constant_val` STRIP_ASSUME_TAC) THEN
  ONCE_REWRITE_TAC[ASSUME `source_lfpParams(source_recordedLfpData S cval env ctx iws p1 outs)=
   source_formerParameters(source_bs_nP p)first`] THEN
  ASM_REWRITE_TAC[SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_FROZENVALUES;SOURCE_LFP_FROZENENV;SOURCE_LFP_OWNPARAMS] THEN
  MATCH_MP_TAC SOURCE_ACCEPTED_STORED_PARAMETER_FIT THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL]);;
let source_recorded_lfp_parameters_theorems=[
 "SOURCE_RECORDED_LFP_PARAMETER_COHERENCE",SOURCE_RECORDED_LFP_PARAMETER_COHERENCE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECORDED LFP PARAMETERS VERIFIED] %s\n%!" name)source_recorded_lfp_parameters_theorems;;
