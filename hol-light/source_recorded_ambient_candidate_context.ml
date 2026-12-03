(* The recorded current datum exposes exactly the arbitrary candidate
   frame typed by the executed former installation. *)
open Con_leche;;
open Source_former_ambient_candidate_context;;
open Source_former_positions;;
open Source_generation_parameter_closure;;
open Source_recorded_lfp_data;;
open Source_nonrecursive_former_install;;
open Source_recorded_operator_bounds;;
open Source_stored_lfp_data;;
open Source_accepted_candidate;;
let SOURCE_RECORDED_AMBIENT_CANDIDATE_CONTEXT = prove
 (`!S cval env r p isRec out cvs p1 ctx hs iws outs phi rootPhi initial X.
   let D=source_recordedLfpData S cval env ctx iws p1 outs in
   SetTheory S /\ GradedEnvModel S env cval /\ (!psi. source_callsSound S cval env psi r) /\
   source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   rootPhi=Level_substFn phi(source_ctxLps ctx)(MAP LParam(source_ctxLps ctx)) /\
   source_lfpParamSat S D rootPhi initial /\
   c_inTupleSpace(st_core S)(source_lfpLevel D rootPhi)(source_lfpWidth D)
    (source_lfpIndexSpace S D rootPhi initial)X ==>
   GSat S(source_recordedFormerReadings S cval env ctx iws p1 outs cvs)out
    (source_variableContext(APPEND(source_ctxParams ctx)hs))phi
    (source_lfpFrame S D rootPhi initial X)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`p1:source_block_shape`;`cvs:constant_val list`;`Env_find out`;
   `ctx:source_nest_ctx`;`hs:kexpr list`]SOURCE_BLOCK_NEST_PARAMS_RUN) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `first:constant_val`(X_CHOOSE_THEN `vars:kexpr list`
   (X_CHOOSE_THEN `body:kexpr` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
   `cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;`0`;`first:constant_val`]
   SOURCE_ACCEPTED_CONTEXT_POSITION) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  SUBGOAL_THEN `source_contextFormer ctx 0=first` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONTEXT_FORMER_FOUND];ALL_TAC] THEN
  SUBGOAL_THEN `source_ctxNumParams ctx=source_bs_nP p` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_CONTEXT_LAYOUT];ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[SOURCE_LFP_PARAM_SAT;SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_FROZENVALUES;
   SOURCE_LFP_FROZENENV;SOURCE_LFP_PARAMS;ASSUME `source_contextFormer ctx 0=first`;
   ASSUME `source_ctxNumParams ctx=source_bs_nP p`]
   (ASSUME `source_lfpParamSat S(source_recordedLfpData S cval env ctx iws p1 outs)rootPhi initial`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `base:num->V`(X_CHOOSE_THEN `values:V list` STRIP_ASSUME_TAC)) THEN
  SUBST_ALL_TAC(ASSUME `initial=source_consValues values base`) THEN
  MP_TAC(REWRITE_RULE[SOURCE_RECORDED_LFP_INDEX;SOURCE_LFP_LEVEL;
   SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_SORT;SOURCE_LFP_WIDTH]
   (ASSUME `c_inTupleSpace(st_core S)
   (source_lfpLevel(source_recordedLfpData S cval env ctx iws p1 outs)rootPhi)
   (source_lfpWidth(source_recordedLfpData S cval env ctx iws p1 outs))
   (source_lfpIndexSpace S(source_recordedLfpData S cval env ctx iws p1 outs)rootPhi(source_consValues values base))X`)) THEN
  DISCH_TAC THEN
  REWRITE_TAC[SOURCE_RECORDED_LFP_FRAME;SOURCE_RECORDED_FORMER_READINGS;
   GSYM SOURCE_RECORDED_FIELDS;GSYM SOURCE_RECORDED_RESULTS] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
   `rootPhi:kname->num`;`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
   `cvs:constant_val list`;`p1:source_block_shape`;`first:constant_val`;`ctx:source_nest_ctx`;`hs:kexpr list`;
   `base:num->V`;`values:V list`;`(iws:(kname->num)->num->num)rootPhi`;`X:num->V`;
   `iws:(kname->num)->num->num`;`source_recordedFields ctx p1 outs`;`source_recordedResults ctx p1 outs`]
   SOURCE_INSTALLED_FORMER_AMBIENT_CONTEXT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]);;
let source_recorded_ambient_candidate_context_theorems=[
 "SOURCE_RECORDED_AMBIENT_CANDIDATE_CONTEXT",SOURCE_RECORDED_AMBIENT_CANDIDATE_CONTEXT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECORDED AMBIENT CANDIDATE CONTEXT VERIFIED] %s\n%!" name)source_recorded_ambient_candidate_context_theorems;;
