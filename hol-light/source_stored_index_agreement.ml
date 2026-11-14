(* Actual N2 checks for a selected recorded member preserve every frozen
   index domain at the source key frames. Exact frozen name coverage is
   constructed separately by the accepted former/constructor installers. *)
open Con_leche;;
open Source_container_instance_reading;;
open Source_stored_lfp_names;;
open Source_resolution_record;;
let SOURCE_MK_PIS_RESOLVES = prove
 (`!fs body env. source_constsResolve env(source_mkPis fs body) <=>
   ALL(source_constsResolve env)fs /\ source_constsResolve env body`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_MK_PIS;SOURCE_CONSTS_RESOLVE;ALL] THEN MESON_TAC[]);;
let SOURCE_LFP_INDEX_AGREEMENT = prove
 (`!D m n cv caps ctx env hi us ds ni ty S cval phi rho rho'.
   source_lfpFormerEntry D env m n cv caps /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   LENGTH ds=LENGTH(source_lfpParams D) /\ ALL(source_frame hi)ds /\
   source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty) /\
   source_agreeOff(source_closedHoles hi(source_ctxNumParams ctx)hi)rho rho' ==>
   ni=LENGTH(source_lfpIndices D m) /\
   source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(cv_lparams cv)us)
    (source_groupKeyFrame S cval env phi hi ds rho)
    (source_groupKeyFrame S cval env phi hi ds rho')(source_lfpIndices D m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_FORMER_ENTRY] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`env:kenv`;`hi:num`;`n:kname`;`us:klevel list`;`ds:kexpr list`;
    `cv:constant_val`;`caps:ind_caps`;`source_lfpOwnParams D m`;`source_lfpIndices D m`;`source_formerSort cv`;
    `ni:num`;`ty:kexpr`;`S:st_ops`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`rho:num->V`;`rho':num->V`]
    SOURCE_CONTAINER_INSTANCE_READING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ALL(source_constsResolve(source_lfpFrozenEnv D))(source_lfpIndices D m)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_MK_PIS_RESOLVES];ALL_TAC] THEN
  MP_TAC(SPECL[`source_lfpIndices D m`;`S:st_ops`;`source_lfpFrozenValues D`;`source_lfpFrozenEnv D`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`Level_substFn phi(cv_lparams cv)us`;
    `source_groupKeyFrame S cval env phi hi ds rho`;`source_groupKeyFrame S cval env phi hi ds rho'`]
    SOURCE_TELE_EQ_RETAINED) THEN ASM_REWRITE_TAC[]);;
let SOURCE_LFP_COVERED_INDEX_AGREEMENT = prove
 (`!S env cval blocks D m n cv caps ctx hi us ds ni ty phi rho rho'.
   source_lfpSupportedState S env cval blocks /\ MEM D blocks /\
   source_nthOption(source_lfpNames D)m=SOME n /\ Env_find env n=SOME(CIIndAll cv caps) /\
   source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   LENGTH ds=LENGTH(source_lfpParams D) /\ ALL(source_frame hi)ds /\
   source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty) /\
   source_agreeOff(source_closedHoles hi(source_ctxNumParams ctx)hi)rho rho' ==>
   ni=LENGTH(source_lfpIndices D m) /\
   source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
    (source_groupKeyFrame S cval env phi hi ds rho)
    (source_groupKeyFrame S cval env phi hi ds rho')(source_lfpIndices D m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_SUPPORTED_STATE;SOURCE_LFP_READING_STATE;
    SOURCE_LFP_FORMER_STATE;SOURCE_LFP_FORMER_RECORDS;SOURCE_LFP_NAME_COVERAGE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lfpFormerRecord S D env cval` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpFormerEntry D env m n cv caps /\ cv_lparams cv=source_lfpLparams D` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_FORMER_SYNTAX_LOOKUP;SOURCE_LFP_LEVEL_PARAMS_LOOKUP];ALL_TAC] THEN
  MP_TAC(SPECL[`D:source_lfp_datum`;`m:num`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;`ctx:source_nest_ctx`;
    `env:kenv`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`ni:num`;`ty:kexpr`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`phi:kname->num`;`rho:num->V`;`rho':num->V`]SOURCE_LFP_INDEX_AGREEMENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[]);;
let source_stored_index_agreement_theorems=[
 "SOURCE_MK_PIS_RESOLVES",SOURCE_MK_PIS_RESOLVES;
 "SOURCE_LFP_INDEX_AGREEMENT",SOURCE_LFP_INDEX_AGREEMENT;
 "SOURCE_LFP_COVERED_INDEX_AGREEMENT",SOURCE_LFP_COVERED_INDEX_AGREEMENT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED INDEX AGREEMENT VERIFIED] %s\n%!" name)source_stored_index_agreement_theorems;;
