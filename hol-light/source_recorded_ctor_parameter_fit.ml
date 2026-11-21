(* The executed constructor comparison gives its raw parameter fit from
   the current datum's common parameters, in the actual former model. *)
open Con_leche;;
open Source_ctor_parameter_transport;;
open Source_recorded_former_context;;
open Source_recorded_lfp_signature;;
let SOURCE_RECORDED_CTOR_PARAMETER_FIT = prove
 (`!S cval env r p isRec out cvs p1 ctx hs iws outs D phi cvTa t ni s prop large cv nf checked rho values.
   SetTheory S /\ GradedEnvModel S env cval /\ (!v. source_callsSound S cval env v r) /\
   source_callsSound S(source_recordedFormerReadings S cval env ctx iws p1 outs cvs)out phi r /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   D=source_recordedLfpData S cval env ctx iws p1 outs /\ MEM cvTa cvs /\
   source_checkSumCtor r out out t(source_lfpLparams D)(LENGTH(source_lfpParams D))ni s prop large cv nf cvTa=INR checked ==>
   (source_spineFit S(source_recordedFormerReadings S cval env ctx iws p1 outs cvs)out phi rho
     (source_formerParameters(LENGTH(source_lfpParams D))cv)values <=>
    source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi rho(source_lfpParams D)values)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?first. source_nthOption(cvs:constant_val list)0=SOME first`
    (X_CHOOSE_THEN `first:constant_val` ASSUME_TAC) THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_STORED_FIRST];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpParams D=source_formerParameters(source_bs_nP p)first /\
    LENGTH(source_lfpParams D)=source_bs_nP p` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_ACCEPTED_STORED_LFP_PARAMETERS];
      ASM_MESON_TAC[SOURCE_RECORDED_LFP_PARAMETER_COUNT;SOURCE_ACCEPTED_CONTEXT_LAYOUT]];ALL_TAC] THEN
  SUBGOAL_THEN `GradedTransfer S cval env(source_recordedFormerReadings S cval env ctx iws p1 outs cvs)out`
    ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RECORDED_FORMERS_TRANSFER];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `source_recordedFormerReadings S cval env ctx iws p1 outs cvs`;`out:kenv`;`phi:kname->num`;
    `r:source_calls`;`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`cvs:constant_val list`;`p1:source_block_shape`;
    `first:constant_val`;`cvTa:constant_val`;`t:kname`;`source_lfpLparams D`;`ni:num`;`s:klevel`;`prop:bool`;`large:bool`;
    `cv:constant_val`;`nf:num`;`checked:constant_val#klevel list`;`rho:num->V`;`values:V list`]
    SOURCE_CTOR_PARAMETERS_TO_FIRST) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `source_checkSumCtor r out out t(source_lfpLparams D)(LENGTH(source_lfpParams D))ni s prop large cv nf cvTa=INR checked` THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `source_lfpFrozenValues D=cval /\ source_lfpFrozenEnv D=env` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_FROZENVALUES;SOURCE_LFP_FROZENENV];
    ASM_REWRITE_TAC[SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_FROZENVALUES;SOURCE_LFP_FROZENENV]]);;
let source_recorded_ctor_parameter_fit_theorems=["SOURCE_RECORDED_CTOR_PARAMETER_FIT",SOURCE_RECORDED_CTOR_PARAMETER_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECORDED CTOR PARAMETER FIT VERIFIED] %s\n%!" name)source_recorded_ctor_parameter_fit_theorems;;
