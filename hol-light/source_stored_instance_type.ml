(* Reading the actual source-instantiated group type at the precise stored
   raw telescope and preserving universe assignment. *)
open Con_leche;;
open Source_instance_type_reading;;
open Source_stored_index_agreement;;
let SOURCE_LFP_INSTANCE_TYPE_READING = prove
 (`!S D env cval m n cv caps ctx hi us ds ni ty phi rho.
   source_lfpFormerEntry D env m n cv caps /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_ctxFind ctx=Env_find env /\ LENGTH ds=LENGTH(source_lfpParams D) /\
   ALL(\a. source_fvarRange a<=hi /\ source_bvarBound a=0)ds /\
   source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty) ==>
   interp S cval env(source_readAt hi ty)phi rho=
    interp S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)
     (source_mkPis(source_lfpIndices D m)(ESort(source_formerSort cv)))
     (Level_substFn phi(cv_lparams cv)us)(source_groupKeyFrame S cval env phi hi ds rho)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_FORMER_ENTRY] THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH us=LENGTH(cv_lparams cv) /\
   source_instPisWith ds(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME ty` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_INDEX_INSTANCE THEN MAP_EVERY EXISTS_TAC
     [`ctx:source_nest_ctx`;`hi:num`;`n:kname`;`caps:ind_caps`;`ni:num`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`ds:kexpr list`;`cv_type cv`;`source_lfpOwnParams D m`;
    `source_mkPis(source_lfpIndices D m)(ESort(source_formerSort cv))`;`ty:kexpr`;`hi:num`;
    `cv_lparams cv`;`us:klevel list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `rho:num->V`;`source_dropFrame hi rho`]SOURCE_INST_PIS_LEVEL_READING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  SUBGOAL_THEN `source_constsResolve(source_lfpFrozenEnv D)
    (source_mkPis(source_lfpIndices D m)(ESort(source_formerSort cv)))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_MK_PIS_RESOLVES];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_GROUP_KEY_FRAME] THEN MATCH_MP_TAC SOURCE_RESOLVED_INTERP THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[]);;
let source_stored_instance_type_theorems=[
 "SOURCE_LFP_INSTANCE_TYPE_READING",SOURCE_LFP_INSTANCE_TYPE_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED INSTANCE TYPE VERIFIED] %s\n%!" name)source_stored_instance_type_theorems;;
