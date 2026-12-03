(* Successful source parameter-domain checks construct the retained
   common-parameter law in the actual former-stage interpretation. *)
open Con_leche;;
open Source_stored_ctor_parameters;;
open Source_checked_ctor_value_law;;
open Source_resolution_record;;
let SOURCE_CHECKED_CTOR_PARAM_LAW = prove
 (`!S cval env next out r p isRec cvs p1 ctx hs css sorts iws outs m j cv nf.
   SetTheory S /\ GradedTransfer S cval env next out /\
   (!phi. source_callsSound S cval env phi r) /\ (!phi. source_callsSound S next out phi r) /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockLevelParams p /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_checkBlockCtors r out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   m<LENGTH(source_ctxNames ctx) /\ source_nthOption(source_ms_ctors(source_blockMemberAt p1 m))j=SOME(cv,nf) ==>
   source_lfpCtorParamLaw S(source_recordedLfpData S cval env ctx iws p1 outs)cv next out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(source_lfpParams(source_recordedLfpData S cval env ctx iws p1 outs))=source_ctxNumParams ctx`
   ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_RECORDED_LFP_PARAMETER_COUNT];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;
    `p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;`css:((constant_val#num)list)list`;
    `sorts:((klevel list)list)list`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`]SOURCE_ACCEPTED_CTOR_CALL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cvTa:constant_val`(X_CHOOSE_THEN `checked:constant_val#klevel list` STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[SOURCE_LFP_CTOR_PARAM_LAW] THEN ASM_REWRITE_TAC[SOURCE_RECORDED_LFP_HEADER;SOURCE_RECORDED_LFP_RAW] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`out:kenv`;`out:kenv`;`cv_name(source_ms_cvT(source_blockMemberAt p1 m))`;
      `source_ctxLps ctx`;`source_ctxNumParams ctx`;`LENGTH(source_contextIndices ctx m)`;
      `source_bs_resSort p1`;`source_bs_isProp p1`;`source_bs_large p1`;`cv:constant_val`;`nf:num`;
      `cvTa:constant_val`;`checked:constant_val#klevel list`]SOURCE_SUM_CTOR_PARAMETER_PARTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `pfs:kexpr list`(X_CHOOSE_THEN `rest:kexpr`
      (X_CHOOSE_THEN `vars:kexpr list`(X_CHOOSE_THEN `tail:kexpr` STRIP_ASSUME_TAC)))) THEN
    SUBGOAL_THEN `source_formerParameters(source_ctxNumParams ctx)cv=pfs` SUBST1_TAC THENL
     [ASM_MESON_TAC[SOURCE_CTOR_PARAMETER_FIELDS];ALL_TAC] THEN
    SUBGOAL_THEN `source_constsResolve out(cv_type cv)` ASSUME_TAC THENL
     [
    MP_TAC(SPECL[`r:source_calls`;`out:kenv`;`out:kenv`;`cv_name(source_ms_cvT(source_blockMemberAt p1 m))`;
      `source_ctxLps ctx`;`source_ctxNumParams ctx`;`LENGTH(source_contextIndices ctx m)`;
      `source_bs_resSort p1`;`source_bs_isProp p1`;`source_bs_large p1`;`cv:constant_val`;`nf:num`;
      `cvTa:constant_val`;`checked:constant_val#klevel list`]SOURCE_SUM_CTOR_PARAMETER_CHECKS) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SOURCE_CHECK_CONSTANT_RUN] THEN MESON_TAC[];ALL_TAC] THEN
    MP_TAC(SPECL[`source_ctxNumParams ctx`;`cv_type cv`;`out:kenv`;`pfs:kexpr list`;`rest:kexpr`]
      SOURCE_STRIP_PIS_RESOLVES) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
    MAP_EVERY X_GEN_TAC[`phi:kname->num`;`values:V list`] THEN
    MP_TAC(SPECL(fst(strip_forall(concl SOURCE_CHECKED_CTOR_COMMON_PARAMETERS)))SOURCE_CHECKED_CTOR_COMMON_PARAMETERS) THEN
    ASM_REWRITE_TAC[]]);;
let source_checked_ctor_parameters_theorems=["SOURCE_CHECKED_CTOR_PARAM_LAW",SOURCE_CHECKED_CTOR_PARAM_LAW];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CHECKED CTOR PARAMETERS VERIFIED] %s\n%!" name)source_checked_ctor_parameters_theorems;;
