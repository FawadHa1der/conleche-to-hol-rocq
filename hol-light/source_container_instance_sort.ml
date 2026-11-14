(* The source N2 sort comparison identifies the selected stored block's
   universe at the actual preserving instance, without a new positivity law. *)
open Con_leche;;
open Source_container_instance_reading;;
open Source_universe_telescope;;
open Source_result_parameter_syntax;;
let SOURCE_SPECIALIZED_SORT_TAIL = prove
 (`!args ps fs s ty. LENGTH ps=LENGTH args /\
   source_instPisWith args(source_mkPis ps(source_mkPis fs(ESort s)))=SOME ty ==>
   SND(source_piBinders ty)=ESort s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`args:kexpr list`;`ps:kexpr list`;`fs:kexpr list`;`ESort s`;`ty:kexpr`]
    SOURCE_SPECIALIZED_TELESCOPE_SYNTAX) THEN ASM_REWRITE_TAC[SOURCE_SPECIALIZE_RESULT_SORT] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[SOURCE_PI_BINDERS_MK_SORT;SND]);;
let SOURCE_CONTAINER_INSTANCE_SORT = prove
 (`!ctx env hi n us ds cv caps ps fs s ni ty.
   source_ctxFind ctx=Env_find env /\ Env_find env n=SOME(CIIndAll cv caps) /\
   source_closedWithParams(cv_lparams cv)(cv_type cv) /\
   cv_type cv=source_mkPis ps(source_mkPis fs(ESort s)) /\ LENGTH ps=LENGTH ds /\
   source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty) ==>
   !phi. Level_eval(Level_substFn phi(cv_lparams cv)us)s=Level_eval phi(source_ctxSort ctx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`env:kenv`;`hi:num`;`n:kname`;`us:klevel list`;`ds:kexpr list`;
   `cv:constant_val`;`caps:ind_caps`;`ps:kexpr list`;`fs:kexpr list`;`s:klevel`;`ni:num`;`ty:kexpr`]
    SOURCE_CONTAINER_INSTANCE_ARITY) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `SND(source_piBinders ty)=ESort(uc_subst(cv_lparams cv)us s)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_SPECIALIZED_SORT_TAIL THEN MAP_EVERY EXISTS_TAC
     [`ds:kexpr list`;`MAP(source_instantiateLevels(cv_lparams cv)us)ps`;`MAP(source_instantiateLevels(cv_lparams cv)us)fs`] THEN
    ASM_REWRITE_TAC[LENGTH_MAP] THEN
    ASM_MESON_TAC[SOURCE_LEVELS_MK_PIS;SOURCE_INSTANTIATELEVELS];ALL_TAC] THEN
  SUBGOAL_THEN `source_levelParams(cv_lparams cv)s` ASSUME_TAC THENL
   [UNDISCH_TAC `source_closedWithParams(cv_lparams cv)(cv_type cv)` THEN
    ASM_REWRITE_TAC[SOURCE_CLOSED_WITH_PARAMS;SOURCE_MK_PIS_PARAMS;SOURCE_EXPR_PARAMS] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`hi:num`;`SourceNestKey n us ds`;`ni:num`;`ty:kexpr`;
    `uc_subst(cv_lparams cv)us s`]SOURCE_NEST_INST_TYPE_UNIVERSE) THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[SOURCE_LEVEL_SUBST_LEGACY;LEVEL_EVAL_SUBST]);;
let SOURCE_LFP_INSTANCE_SORT = prove
 (`!D m n cv caps ctx env hi us ds ni ty.
   source_lfpFormerEntry D env m n cv caps /\ source_ctxFind ctx=Env_find env /\
   LENGTH ds=LENGTH(source_lfpParams D) /\ source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty) ==>
   !phi. source_lfpLevel D(Level_substFn phi(cv_lparams cv)us)=Level_eval phi(source_ctxSort ctx)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_FORMER_ENTRY] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`env:kenv`;`hi:num`;`n:kname`;`us:klevel list`;`ds:kexpr list`;
   `cv:constant_val`;`caps:ind_caps`;`source_lfpOwnParams D m`;`source_lfpIndices D m`;
   `source_formerSort cv`;`ni:num`;`ty:kexpr`]SOURCE_CONTAINER_INSTANCE_SORT) THEN
  ASM_REWRITE_TAC[]);;
let source_container_instance_sort_theorems=[
 "SOURCE_SPECIALIZED_SORT_TAIL",SOURCE_SPECIALIZED_SORT_TAIL;
 "SOURCE_CONTAINER_INSTANCE_SORT",SOURCE_CONTAINER_INSTANCE_SORT;
 "SOURCE_LFP_INSTANCE_SORT",SOURCE_LFP_INSTANCE_SORT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER INSTANCE SORT VERIFIED] %s\n%!" name)source_container_instance_sort_theorems;;
