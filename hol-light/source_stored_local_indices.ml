(* Index transport depends on the selected stored record and its retained
   names, not a cover for newly introduced declarations in the environment. *)
open Con_leche;;
open Source_stored_index_agreement;;
open Source_stored_group_index_agreement;;
open Source_stored_key_agreement;;
let SOURCE_LFP_LOCAL_INDEX_AGREEMENT = prove
 (`!S env cval D m n cv caps ctx hi us ds ni ty phi rho rho'.
   source_lfpFormerRecord S D env cval /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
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

let SOURCE_LFP_LOCAL_GROUP_INDEX_DOMAINS = prove
 (`!S env cval D ctx hi n us ds ni ty names grp phi rho rho'.
   source_lfpFormerRecord S D env cval /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\ source_lfpTableShape D /\
   (!name. MEM name(MAP FST grp) <=> MEM name(source_lfpNames D)) /\
   source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   LENGTH ds=LENGTH(source_lfpParams D) /\ ALL(source_frame hi)ds /\
   source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty) /\
   source_nestGrowGroup ctx hi us ds names[(n,ty)]=INR grp /\
   source_agreeOff(source_closedHoles hi(source_ctxNumParams ctx)hi)rho rho' ==>
   !m. m<source_lfpWidth D ==>
    source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
     (source_groupKeyFrame S cval env phi hi ds rho)
     (source_groupKeyFrame S cval env phi hi ds rho')(source_lfpIndices D m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lfpFormerSyntax D env /\ source_lfpWidth D=source_lfpMembers D` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_SUPPORTED_STATE;SOURCE_LFP_READING_STATE;SOURCE_LFP_FORMER_STATE;
     SOURCE_LFP_FORMER_RECORDS;SOURCE_LFP_FORMER_RECORD];ALL_TAC] THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `m<source_lfpMembers D` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`D:source_lfp_datum`;`env:kenv`;`ctx:source_nest_ctx`;`hi:num`;`n:kname`;`us:klevel list`;
   `ds:kexpr list`;`ni:num`;`ty:kexpr`;`names:kname list`;`grp:(kname#kexpr)list`]SOURCE_LFP_GROUP_INSTANCES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `m:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `p:kname#kexpr`(X_CHOOSE_THEN `cv:constant_val`
    (X_CHOOSE_THEN `caps:ind_caps`(X_CHOOSE_THEN `nj:num` STRIP_ASSUME_TAC))))) THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;
   `D:source_lfp_datum`;`m:num`;`FST(p:kname#kexpr)`;`cv:constant_val`;`caps:ind_caps`;`ctx:source_nest_ctx`;
   `hi:num`;`us:klevel list`;`ds:kexpr list`;`nj:num`;`SND(p:kname#kexpr)`;`phi:kname->num`;`rho:num->V`;`rho':num->V`]
    SOURCE_LFP_LOCAL_INDEX_AGREEMENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY];MESON_TAC[]]);;

let SOURCE_LFP_LOCAL_DROPPED_INDEX_AGREEMENT = prove
 (`!S env cval D ctx hi k n us ds ni ty names grp phi rel.
   source_lfpFormerRecord S D env cval /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\ source_lfpTableShape D /\
   (!name. MEM name(MAP FST grp) <=> MEM name(source_lfpNames D)) /\
   source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   LENGTH ds=LENGTH(source_lfpParams D) /\ ALL(source_frame hi)ds /\
   source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty) /\
   source_nestGrowGroup ctx hi us ds names[(n,ty)]=INR grp /\
   source_agreesOff rel(source_closedHoles(hi+k)(source_ctxNumParams ctx)hi) ==>
   !sigma sigma' m. source_dropRel k rel sigma sigma' /\ m<source_lfpWidth D ==>
    source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
     (source_groupKeyFrame S cval env phi hi ds sigma)(source_groupKeyFrame S cval env phi hi ds sigma')(source_lfpIndices D m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_agreesOff(source_dropRel k rel)(source_closedHoles hi(source_ctxNumParams ctx)hi)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_DROP_REL_AGREES_OFF THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC[`sigma:num->V`;`sigma':num->V`;`m:num`] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;
   `D:source_lfp_datum`;`ctx:source_nest_ctx`;`hi:num`;`n:kname`;`us:klevel list`;`ds:kexpr list`;`ni:num`;`ty:kexpr`;
   `names:kname list`;`grp:(kname#kexpr)list`;`phi:kname->num`;`sigma:num->V`;`sigma':num->V`]SOURCE_LFP_LOCAL_GROUP_INDEX_DOMAINS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_AGREES_OFF];DISCH_THEN(MP_TAC o SPEC `m:num`) THEN ASM_REWRITE_TAC[]]);;

let source_stored_local_indices_theorems=[
 "SOURCE_LFP_LOCAL_INDEX_AGREEMENT",SOURCE_LFP_LOCAL_INDEX_AGREEMENT;
 "SOURCE_LFP_LOCAL_GROUP_INDEX_DOMAINS",SOURCE_LFP_LOCAL_GROUP_INDEX_DOMAINS;
 "SOURCE_LFP_LOCAL_DROPPED_INDEX_AGREEMENT",SOURCE_LFP_LOCAL_DROPPED_INDEX_AGREEMENT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED LOCAL INDICES VERIFIED] %s\n%!" name)source_stored_local_indices_theorems;;
