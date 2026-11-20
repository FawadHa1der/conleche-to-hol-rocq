(* Progressive satisfaction for the exact enumerated holes used by
   source_nestFrame, with common parameters derived from its named head. *)
open Con_leche;;
open Source_stored_group_annotations;;
open Source_hole_satisfaction;;
open Source_container_hole_frames;;
let SOURCE_ZIP_RIGHT_EQUAL = prove
 (`!xs:A list. !ys:B list. LENGTH xs=LENGTH ys ==> MAP SND(source_zip xs ys)=ys`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ys:B list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_ZIP;LENGTH;NOT_SUC;SUC_INJ;MAP;SND] THEN ASM_MESON_TAC[]);;
let SOURCE_GROUP_HOLE_TYPES = prove
 (`!grp:(kname#kexpr)list. !hi.
   MAP source_fvarTypeD(source_mapIdx(\i p. EFVar(hi+i)(SND p))grp)=MAP SND grp`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_MAP_IDX;GSYM MAP_o;o_DEF;SOURCE_FVAR_TYPE] THEN
  SUBGOAL_THEN `MAP(\x:num#kname#kexpr. SND(SND x))
    (source_zip(list_of_seq(\i:num. i)(LENGTH grp))grp)=
    MAP SND(MAP SND(source_zip(list_of_seq(\i:num. i)(LENGTH grp))grp))` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM MAP_o;o_DEF];
    ASM_SIMP_TAC[SOURCE_ZIP_RIGHT_EQUAL;LENGTH_LIST_OF_SEQ]]);;
let SOURCE_LFP_GROUP_CONTEXT = prove
 (`!S D env cval ctx hi us ds n m ni ty names grp rest vars phi rho X.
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
   LENGTH vars=hi /\ GSat S cval env(source_variableContext vars)phi rho /\
   c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us))(source_lfpWidth D)
    (source_lfpIndexSpace S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho))X ==>
   GSat S cval env(source_variableContext(APPEND vars(source_mapIdx(\i p. EFVar(hi+i)(SND p))grp)))phi
    (source_consValues(source_lfpGroupValues S D(Level_substFn phi(source_lfpLparams D)us)
      (source_groupKeyFrame S cval env phi hi ds rho)X grp)rho)`,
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
  MATCH_MP_TAC SOURCE_HOLE_CONTEXT_GSAT THEN ASM_REWRITE_TAC[SOURCE_GROUP_HOLE_TYPES] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;
    `ctx:source_nest_ctx`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`n:kname`;`ni:num`;`ty:kexpr`;
    `names:kname list`;`grp:(kname#kexpr)list`;`phi:kname->num`;`rho:num->V`;`X:num->V`]
    SOURCE_LFP_GROUP_ANNOTATIONS) THEN ASM_REWRITE_TAC[]);;
let source_stored_group_context_theorems=[
 "SOURCE_ZIP_RIGHT_EQUAL",SOURCE_ZIP_RIGHT_EQUAL;
 "SOURCE_GROUP_HOLE_TYPES",SOURCE_GROUP_HOLE_TYPES;
 "SOURCE_LFP_GROUP_CONTEXT",SOURCE_LFP_GROUP_CONTEXT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED GROUP CONTEXT VERIFIED] %s\n%!" name)source_stored_group_context_theorems;;
