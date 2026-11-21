(* A selected current constructor row retains the exact source check in
   the current datum's own parameter, universe and result-sort metadata. *)
open Con_leche;;
open Source_recorded_ctor_parameter_fit;;
open Source_ctor_accepted_calls;;
let SOURCE_RECORDED_CTOR_CHECK = prove
 (`!S cval env r p isRec out cvs p1 ctx hs iws outs D css sorts m j cv nf.
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockLevelParams p /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_checkBlockCtors r out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   D=source_recordedLfpData S cval env ctx iws p1 outs /\
   m<LENGTH(source_ctxNames ctx) /\ source_nthOption(source_ms_ctors(source_blockMemberAt p1 m))j=SOME(cv,nf) ==>
   ?cvTa checked. MEM cvTa cvs /\ cv_lparams cv=source_lfpLparams D /\
    source_checkSumCtor r out out(cv_name(source_ms_cvT(source_blockMemberAt p1 m)))
     (source_lfpLparams D)(LENGTH(source_lfpParams D))(LENGTH(source_lfpIndices D m))
     (source_lfpSort D)(source_bs_isProp p1)(source_bs_large p1)cv nf cvTa=INR checked`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
    `cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`]
    SOURCE_ACCEPTED_CTOR_CALL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cvTa:constant_val`(X_CHOOSE_THEN `checked:constant_val#klevel list` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `LENGTH(source_lfpParams D)=source_ctxNumParams ctx /\ source_ctxSort ctx=source_bs_resSort p1`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_RECORDED_LFP_PARAMETER_COUNT];
      ASM_MESON_TAC[SOURCE_ACCEPTED_CONTEXT_LAYOUT]];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`cvTa:constant_val`;`checked:constant_val#klevel list`] THEN
  UNDISCH_TAC `D=source_recordedLfpData S cval env ctx iws p1 outs` THEN DISCH_THEN SUBST_ALL_TAC THEN
  ASM_REWRITE_TAC[SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_LPARAMS;SOURCE_LFP_INDICES;SOURCE_LFP_SORT]);;
let SOURCE_RECORDED_ROW_PARAMETER_FIT = prove
 (`!S cval env r p isRec out cvs p1 ctx hs iws outs D phi css sorts m j cv nf rho values.
   SetTheory S /\ GradedEnvModel S env cval /\ (!v. source_callsSound S cval env v r) /\
   source_callsSound S(source_recordedFormerReadings S cval env ctx iws p1 outs cvs)out phi r /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockLevelParams p /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_checkBlockCtors r out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   D=source_recordedLfpData S cval env ctx iws p1 outs /\
   m<LENGTH(source_ctxNames ctx) /\ source_nthOption(source_ms_ctors(source_blockMemberAt p1 m))j=SOME(cv,nf) ==>
   (source_spineFit S(source_recordedFormerReadings S cval env ctx iws p1 outs cvs)out phi rho
     (source_formerParameters(LENGTH(source_lfpParams D))cv)values <=>
    source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi rho(source_lfpParams D)values)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`r:source_calls`;`p:source_block_shape`;`isRec:bool`;
    `out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `iws:(kname->num)->num->num`;`outs:((source_nest_kind list#kexpr)list)list`;`D:source_lfp_datum`;
    `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`]
    SOURCE_RECORDED_CTOR_CHECK) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cvTa:constant_val`(X_CHOOSE_THEN `checked:constant_val#klevel list` STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC SOURCE_RECORDED_CTOR_PARAMETER_FIT THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`hs:kexpr list`;`cvTa:constant_val`;
    `cv_name(source_ms_cvT(source_blockMemberAt p1 m))`;`LENGTH(source_lfpIndices D m)`;`source_lfpSort D`;
    `source_bs_isProp p1`;`source_bs_large p1`;`nf:num`;`checked:constant_val#klevel list`] THEN ASM_REWRITE_TAC[]);;
let source_recorded_ctor_check_theorems=[
 "SOURCE_RECORDED_CTOR_CHECK",SOURCE_RECORDED_CTOR_CHECK;
 "SOURCE_RECORDED_ROW_PARAMETER_FIT",SOURCE_RECORDED_ROW_PARAMETER_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECORDED CTOR CHECK VERIFIED] %s\n%!" name)source_recorded_ctor_check_theorems;;
