(* One datum is selected from actual prior coverage before valuations and
   candidate tuples. Its executed source hole context is then satisfied
   uniformly, with parameter fitting derived from the checked head type. *)
open Con_leche;;
open Source_stored_group_context;;
open Source_stored_group_n2;;
open Source_nat_reduction;;
let SOURCE_SELECTED_GROUP_CONTEXT = prove
 (`!S env cval blocks ctx n cv caps hi us ds ni ty grp np cs.
   SetTheory S /\ GradedEnvModel S env cval /\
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
    (!phi rho vars rest X.
      source_gradedTy S cval env phi rho(source_readAt hi(mkAppN(EConst n us)(APPEND ds rest))) /\
      LENGTH vars=hi /\ GSat S cval env(source_variableContext vars)phi rho /\
      c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))(source_lfpWidth D)
       (source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho))X ==>
      GSat S cval env(source_variableContext(APPEND vars(source_mapIdx(\i p. EFVar(hi+i)(SND p))grp)))phi
       (source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)
         (source_groupKeyFrame S cval env phi hi ds rho)X grp)rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`blocks:source_lfp_datum list`;
    `ctx:source_nest_ctx`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;`hi:num`;`us:klevel list`;
    `ds:kexpr list`;`ni:num`;`ty:kexpr`;`grp:(kname#kexpr)list`;`np:num`;`cs:(constant_val#num)list`]
    SOURCE_STORED_GROUP_N2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:source_lfp_datum` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `MEM n(MAP FST(grp:(kname#kexpr)list))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_nestFrameMates ctx n`;`ctx:source_nest_ctx`;`hi:num`;`us:klevel list`;`ds:kexpr list`;
      `[(n:kname,ty:kexpr)]`;`grp:(kname#kexpr)list`]SOURCE_NEST_GROW_GROUP_NAMES) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];DISCH_THEN(fun th->REWRITE_TAC[th;MAP;FST;APPEND;MEM])];ALL_TAC] THEN
  SUBGOAL_THEN `source_nthOption(source_lfpNames D)(source_lfpMember D n)=SOME n` ASSUME_TAC THENL
   [MP_TAC(SPECL[`D:source_lfp_datum`;`n:kname`]SOURCE_LFP_MEMBER_SELECTED) THEN
    ANTS_TAC THENL
     [MP_TAC(SPEC `n:kname`(ASSUME `!name. MEM name(MAP FST(grp:(kname#kexpr)list)) <=> MEM name(source_lfpNames D)`)) THEN
      ASM_REWRITE_TAC[];SIMP_TAC[]];ALL_TAC] THEN
  EXISTS_TAC `D:source_lfp_datum` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC[`phi:kname->num`;`rho:num->V`;`vars:kexpr list`;`rest:kexpr list`;`X:num->V`] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;
    `ctx:source_nest_ctx`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`n:kname`;`source_lfpMember D n`;
    `ni:num`;`ty:kexpr`;`source_nestFrameMates ctx n`;`grp:(kname#kexpr)list`;`MAP(source_readAt hi)(rest:kexpr list)`;
    `vars:kexpr list`;`phi:kname->num`;`rho:num->V`;`X:num->V`]SOURCE_LFP_GROUP_CONTEXT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN `GradedDenoted S cval env
      (mkAppN(EConst n us)(APPEND(MAP(source_readAt hi)ds)(MAP(source_readAt hi)rest)))phi rho /\
    st_IsTy S(interp S cval env
      (mkAppN(EConst n us)(APPEND(MAP(source_readAt hi)ds)(MAP(source_readAt hi)rest)))phi rho)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `source_gradedTy S cval env phi rho(source_readAt hi(mkAppN(EConst n us)(APPEND ds rest)))` THEN
    REWRITE_TAC[SOURCE_GRADEDTY;SOURCE_READ_MKAPPN;MAP_APPEND;SOURCE_READ_AT;SOURCE_CLOSEN];ALL_TAC] THEN
  SUBGOAL_THEN `source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env` ASSUME_TAC THENL
   [MP_TAC(CONJUNCT2(REWRITE_RULE[SOURCE_LFP_SUPPORTED_STATE]
      (ASSUME `source_lfpSupportedState S env cval blocks`))) THEN
    REWRITE_TAC[SOURCE_LFP_NAME_COVERAGE] THEN DISCH_THEN(MP_TAC o SPEC `D:source_lfp_datum`) THEN
    ASM_REWRITE_TAC[];ASM_SIMP_TAC[ST_ISTY_NE_PT]]);;
let source_selected_group_context_theorems=["SOURCE_SELECTED_GROUP_CONTEXT",SOURCE_SELECTED_GROUP_CONTEXT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SELECTED GROUP CONTEXT VERIFIED] %s\n%!" name)source_selected_group_context_theorems;;
