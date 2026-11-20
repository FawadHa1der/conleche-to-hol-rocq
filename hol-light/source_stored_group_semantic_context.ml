(* The actual nested group constructs its satisfying semantic context
   from the original field context, with no synthetic variable-list premise. *)
open Con_leche;;
open Source_stored_group_context;;
open Source_stored_group_annotations;;
open Source_container_type_context;;
open Source_group_context_images;;
open Source_hole_satisfaction;;
let SOURCE_LFP_GROUP_SEMANTIC_CONTEXT = prove
 (`!S D env cval ctx hi us ds n m ni ty names grp rest Gamma phi rho X.
   SetTheory S /\ GradedEnvModel S env cval /\ source_lfpFormerRecord S D env cval /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   source_nthOption(source_lfpNames D)m=SOME n /\
   (!name. MEM name(MAP FST grp) ==> MEM name(source_lfpNames D)) /\
   LENGTH ds=LENGTH(source_lfpParams D) /\ ALL(source_frame hi)ds /\
   source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty) /\
   source_nestGrowGroup ctx hi us ds names[(n,ty)]=INR grp /\
   GradedDenoted S cval env(mkAppN(EConst n us)(APPEND(MAP(source_readAt hi)ds)rest))phi rho /\
   ~(interp S cval env(mkAppN(EConst n us)(APPEND(MAP(source_readAt hi)ds)rest))phi rho=st_pt S) /\
   LENGTH Gamma=hi /\ GSat S cval env Gamma phi rho /\
   ALL(source_iotaGood S cval env phi hi Gamma rho)ds /\
   c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))(source_lfpWidth D)
    (source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho))X ==>
   GSat S cval env(APPEND(REVERSE(source_readFields hi(MAP SND grp)))Gamma)phi
    (source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)
      (source_groupKeyFrame S cval env phi hi ds rho)X grp)rho) /\
   ALL(source_iotaGood S cval env phi(hi+LENGTH grp)(APPEND(REVERSE(source_readFields hi(MAP SND grp)))Gamma)
    (source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)
      (source_groupKeyFrame S cval env phi hi ds rho)X grp)rho))
    (APPEND ds(source_mapIdx(\i p. EFVar(hi+i)(SND p))grp))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?cv caps. source_lfpFormerEntry D env m n cv caps /\ cv_lparams cv=source_lfpLparams D`
   (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_FORMER_SYNTAX;SOURCE_LFP_FORMER_ENTRY;SOURCE_LFP_LEVEL_PARAMS_LOOKUP];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(us:klevel list)=LENGTH(cv_lparams cv)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`ctx:source_nest_ctx`;`hi:num`;`n:kname`;`us:klevel list`;`ds:kexpr list`;
      `cv:constant_val`;`caps:ind_caps`;`ni:num`;`ty:kexpr`]SOURCE_NEST_INDEX_INSTANCE) THEN
    ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\a. GradedDenoted S cval env(source_readAt hi a)phi rho)ds` ASSUME_TAC THENL
   [MP_TAC(SPECL[`APPEND(MAP(source_readAt hi)(ds:kexpr list))rest`;`S:st_ops`;`cval:kname->(kname->num)->V`;
      `env:kenv`;`phi:kname->num`;`rho:num->V`;`EConst n us`]GRADED_SPINE_INV) THEN
    ASM_REWRITE_TAC[ALL_APPEND;ALL_MAP;o_DEF] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)
    (Level_substFn phi(source_lfpLparams D)us)rho(source_lfpParams D)
     (MAP(\a. interp S cval env(source_readAt hi a)phi rho)ds)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;
      `m:num`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;`phi:kname->num`;`rho:num->V`;
      `us:klevel list`;`MAP(source_readAt hi)(ds:kexpr list)`;`rest:kexpr list`;`rho:num->V`]
      SOURCE_LFP_NAMED_COMMON_FIT) THEN
    ASM_REWRITE_TAC[LENGTH_MAP;GSYM MAP_o;o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_MESON_TAC[GEM_LEGACY;SOURCE_LFP_FORMER_RECORD];ALL_TAC] THEN
  SUBGOAL_THEN `ALL2(\A x. source_frame hi A /\ source_gradedTy S cval env phi rho(source_readAt hi A) /\
     st_mem S x(interp S cval env(source_readAt hi A)phi rho))(MAP SND grp)
    (source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)
      (source_groupKeyFrame S cval env phi hi ds rho)X grp)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_GROUP_ANNOTATIONS THEN
    MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`n:kname`;`ni:num`;`ty:kexpr`;`names:kname list`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL[`MAP SND(grp:(kname#kexpr)list)`;
     `source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)X grp`;
     `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`hi:num`;`[]:V list`;`Gamma:kexpr list`]
      SOURCE_INDEPENDENT_CONTEXT_GSAT) THEN ASM_REWRITE_TAC[LENGTH;ADD_CLAUSES;SOURCE_CONS_VALUES];ALL_TAC] THEN
  SUBGOAL_THEN `source_iotaGood S cval env phi hi Gamma rho ty` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_INST_TYPE_IOTA_CONTEXT THEN
    MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`hi:num`;`SourceNestKey n us ds`;`ni:num`] THEN
    ASM_REWRITE_TAC[SOURCE_KEYARGS];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\p:kname#kexpr. source_iotaGood S cval env phi hi Gamma rho(SND p))grp` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_GROW_GROUP_IOTA_CONTEXT THEN
    MAP_EVERY EXISTS_TAC[`names:kname list`;`ctx:source_nest_ctx`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`[(n:kname,ty:kexpr)]`] THEN
    ASM_REWRITE_TAC[ALL;SND];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_GROUP_CONTEXT_IMAGES THEN ASM_REWRITE_TAC[SOURCE_LFP_GROUP_VALUES_LENGTH] THEN
  MP_TAC(ISPECL[`MAP SND(grp:(kname#kexpr)list)`;
    `source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)X grp`;
    `\A:kexpr. \x:V. source_frame hi A /\ source_gradedTy S cval env phi rho(source_readAt hi A) /\ st_mem S x(interp S cval env(source_readAt hi A)phi rho)`;
    `\A:kexpr. source_gradedTy S cval env phi rho(source_readAt hi A)`]SOURCE_ALL2_LEFT_PREDICATE) THEN
  ASM_REWRITE_TAC[ALL_MAP;o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN MESON_TAC[]);;
let source_stored_group_semantic_context_theorems=["SOURCE_LFP_GROUP_SEMANTIC_CONTEXT",SOURCE_LFP_GROUP_SEMANTIC_CONTEXT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED GROUP SEMANTIC CONTEXT VERIFIED] %s\n%!" name)source_stored_group_semantic_context_theorems;;
