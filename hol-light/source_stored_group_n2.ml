(* Complete N2 package for the actual source-selected mutual container.
   Constructor ordering fixes the real parameter count; every component's
   frozen index telescope and payload universe then follow from executions. *)
open Con_leche;;
open Source_stored_group_index_values;;
open Source_container_instance_sort;;
open Source_stored_container_parameters;;
let SOURCE_STORED_GROUP_N2 = prove
 (`!S env cval blocks ctx n cv caps hi us ds ni ty grp np cs.
   source_lfpSupportedState S env cval blocks /\ source_lfpShapeCoverage blocks /\
   source_envScoped env /\ source_ctxFind ctx=Env_find env /\ Env_find env n=SOME(CIIndAll cv caps) /\
   source_nestContainer ctx n=SOME(np,cs) /\ LENGTH ds=np /\ ALL(source_frame hi)ds /\
   source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty) /\
   source_nestGrowGroup ctx hi us ds(source_nestFrameMates ctx n)[(n,ty)]=INR grp ==>
   ?D. MEM D blocks /\ source_lfpFormerRecord S D env cval /\ source_lfpTableShape D /\
    source_lfpConstructorDomains S D env /\ LENGTH ds=LENGTH(source_lfpParams D) /\
    cv_lparams cv=source_lfpLparams D /\ LENGTH us=LENGTH(source_lfpLparams D) /\
    (!name. MEM name(MAP FST grp) <=> MEM name(source_lfpNames D)) /\
    (!phi. source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us)=Level_eval phi(source_ctxSort ctx)) /\
    (!phi rho rho'. source_agreeOff(source_closedHoles hi(source_ctxNumParams ctx)hi)rho rho' ==>
      !m. m<source_lfpWidth D ==>
       source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
        (source_groupKeyFrame S cval env phi hi ds rho)
        (source_groupKeyFrame S cval env phi hi ds rho')(source_lfpIndices D m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lfpFormerState S env cval blocks /\ source_lfpConstructorCoverage S env blocks`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_LFP_SUPPORTED_STATE;SOURCE_LFP_READING_STATE];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`blocks:source_lfp_datum list`;
    `ctx:source_nest_ctx`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;`hi:num`;
    `us:klevel list`;`ds:kexpr list`;`ty:kexpr`;`grp:(kname#kexpr)list`]SOURCE_STORED_GROUP_SELECTED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `D:source_lfp_datum` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `source_lfpTableShape D /\ source_lfpConstructorDomains S D env /\
    source_lfpFormerSyntax D env /\ source_lfpLevelParams D env /\ source_lfpWidth D=source_lfpMembers D`
    STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_SHAPE_COVERAGE;SOURCE_LFP_CONSTRUCTOR_COVERAGE;SOURCE_LFP_FORMER_RECORD];ALL_TAC] THEN
  SUBGOAL_THEN `MEM n(MAP FST(grp:(kname#kexpr)list))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_nestFrameMates ctx n`;`ctx:source_nest_ctx`;`hi:num`;`us:klevel list`;`ds:kexpr list`;
      `[(n:kname,ty:kexpr)]`;`grp:(kname#kexpr)list`]SOURCE_NEST_GROW_GROUP_NAMES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(fun th->REWRITE_TAC[th;MAP;FST;APPEND;MEM])];ALL_TAC] THEN
  SUBGOAL_THEN `source_nthOption(source_lfpNames D)(source_lfpMember D n)=SOME n /\
    source_lfpMember D n<source_lfpMembers D` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_MEMBER_SELECTED];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpFormerEntry D env(source_lfpMember D n)n cv caps /\ cv_lparams cv=source_lfpLparams D`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_LFP_FORMER_SYNTAX_LOOKUP;SOURCE_LFP_LEVEL_PARAMS_LOOKUP];ALL_TAC] THEN
  SUBGOAL_THEN `np=LENGTH(source_lfpParams D)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_STORED_CONTAINER_PARAMETERS THEN
    MAP_EVERY EXISTS_TAC[`S:st_ops`;`env:kenv`;`ctx:source_nest_ctx`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;
     `source_lfpMember D n`;`cs:(constant_val#num)list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(us:klevel list)=LENGTH(source_lfpLparams D)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`ctx:source_nest_ctx`;`hi:num`;`n:kname`;`us:klevel list`;`ds:kexpr list`;
     `cv:constant_val`;`caps:ind_caps`;`ni:num`;`ty:kexpr`]SOURCE_NEST_INDEX_INSTANCE) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  EXISTS_TAC `D:source_lfp_datum` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL[`D:source_lfp_datum`;`source_lfpMember D n`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;
     `ctx:source_nest_ctx`;`env:kenv`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`ni:num`;`ty:kexpr`]
     SOURCE_LFP_INSTANCE_SORT) THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC[`phi:kname->num`;`rho:num->V`;`rho':num->V`] THEN DISCH_TAC THEN
    MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`blocks:source_lfp_datum list`;
     `D:source_lfp_datum`;`ctx:source_nest_ctx`;`hi:num`;`n:kname`;`us:klevel list`;`ds:kexpr list`;`ni:num`;`ty:kexpr`;
     `source_nestFrameMates ctx n`;`grp:(kname#kexpr)list`;`phi:kname->num`;`rho:num->V`;`rho':num->V`]
     SOURCE_LFP_GROUP_INDEX_DOMAINS) THEN ASM_REWRITE_TAC[]]);;
let source_stored_group_n2_theorems=["SOURCE_STORED_GROUP_N2",SOURCE_STORED_GROUP_N2];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED GROUP N2 VERIFIED] %s\n%!" name)source_stored_group_n2_theorems;;
