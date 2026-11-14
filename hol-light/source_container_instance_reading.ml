(* The executed N2 check gives exact raw index-domain agreement at the two
   actual key frames, including arbitrary bases below the common parameters. *)
open Con_leche;;
open Source_container_instance_telescope;;
open Source_universe_telescope;;
open Source_container_group_indices;;
let SOURCE_CONTAINER_INSTANCE_ARITY = prove
 (`!ctx env hi n us ds cv caps ps fs s ni ty.
   source_ctxFind ctx=Env_find env /\ Env_find env n=SOME(CIIndAll cv caps) /\
   cv_type cv=source_mkPis ps(source_mkPis fs(ESort s)) /\ LENGTH ps=LENGTH ds /\
   source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty) ==>
   LENGTH us=LENGTH(cv_lparams cv) /\ ni=LENGTH fs /\
   source_instPisWith ds(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME ty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH us=LENGTH(cv_lparams cv) /\
    source_instPisWith ds(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME ty`
   STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_INDEX_INSTANCE THEN MAP_EVERY EXISTS_TAC
     [`ctx:source_nest_ctx`;`hi:num`;`n:kname`;`caps:ind_caps`;`ni:num`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `LENGTH(FST(source_piBinders ty))=LENGTH(fs:kexpr list)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`ds:kexpr list`;`MAP(source_instantiateLevels(cv_lparams cv)us)ps`;
      `MAP(source_instantiateLevels(cv_lparams cv)us)fs`;`uc_subst(cv_lparams cv)us s`;`ty:kexpr`]
      SOURCE_SPECIALIZED_SORT_ARITY) THEN
    ASM_REWRITE_TAC[LENGTH_MAP] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `source_instPisWith ds(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME ty` THEN
    ASM_REWRITE_TAC[SOURCE_LEVELS_MK_PIS;SOURCE_INSTANTIATELEVELS];
    ASM_MESON_TAC[SOURCE_NEST_INST_TYPE_SORT]]);;
let SOURCE_CONTAINER_INSTANCE_READING = prove
 (`!ctx env hi n us ds cv caps ps fs s ni ty S cval phi rho rho'.
   source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   Env_find env n=SOME(CIIndAll cv caps) /\
   cv_type cv=source_mkPis ps(source_mkPis fs(ESort s)) /\ LENGTH ps=LENGTH ds /\
   ALL(source_frame hi)ds /\ source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty) /\
   source_agreeOff(source_closedHoles hi(source_ctxNumParams ctx)hi)rho rho' ==>
   ni=LENGTH fs /\ source_teleEq S cval env(Level_substFn phi(cv_lparams cv)us)
    (source_groupKeyFrame S cval env phi hi ds rho)
    (source_groupKeyFrame S cval env phi hi ds rho')fs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`env:kenv`;`hi:num`;`n:kname`;`us:klevel list`;`ds:kexpr list`;
    `cv:constant_val`;`caps:ind_caps`;`ps:kexpr list`;`fs:kexpr list`;`s:klevel`;`ni:num`;`ty:kexpr`]
    SOURCE_CONTAINER_INSTANCE_ARITY) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `source_closedWithParams(cv_lparams cv)(cv_type cv)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SCOPE_DECLARATION;toConstantVal];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\a. source_fvarRange a<=hi /\ source_bvarBound a=0)ds` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `a:kexpr` THEN DISCH_TAC THEN
    SUBGOAL_THEN `source_frame hi a` ASSUME_TAC THENL [ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
    ASM_MESON_TAC[SOURCE_FRAME;SOURCE_WSCOPED_RANGE];ALL_TAC] THEN
  SUBGOAL_THEN `source_teleEq S cval env phi rho rho'(source_readCtorFields hi(LENGTH(fs:kexpr list))ty)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_INDEX_FRAMED_AGREEMENT THEN MAP_EVERY EXISTS_TAC
     [`ctx:source_nest_ctx`;`hi:num`;`SourceNestKey n us ds`] THEN
    ASM_REWRITE_TAC[SOURCE_KEYARGS] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`ds:kexpr list`;`cv_type cv`;`ps:kexpr list`;`fs:kexpr list`;`s:klevel`;`ty:kexpr`;`hi:num`;
    `cv_lparams cv`;`us:klevel list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `rho:num->V`;`rho':num->V`;`source_dropFrame hi rho`;`source_dropFrame hi rho'`]
    SOURCE_TELE_EQ_LEVEL_SPECIALIZED) THEN
  ASM_REWRITE_TAC[SOURCE_GROUP_KEY_FRAME]);;
let source_container_instance_reading_theorems=[
 "SOURCE_CONTAINER_INSTANCE_ARITY",SOURCE_CONTAINER_INSTANCE_ARITY;
 "SOURCE_CONTAINER_INSTANCE_READING",SOURCE_CONTAINER_INSTANCE_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER INSTANCE READING VERIFIED] %s\n%!" name)source_container_instance_reading_theorems;;
