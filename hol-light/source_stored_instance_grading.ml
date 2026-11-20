(* Each actual mutual member instance is a graded type under the common
   parameter fit derived from the head application. *)
open Con_leche;;
open Source_named_instance_type;;
open Source_stored_parameter_fits;;
let SOURCE_LFP_INSTANCE_GRADED_TYPE = prove
 (`!S D env cval m n cv caps ctx hi us ds ni ty phi rho.
   GradedEnvModel S env cval /\ source_lfpFormerEntry D env m n cv caps /\
   source_lfpParameterCoherence S D /\ source_nthOption(source_lfpNames D)m=SOME n /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_ctxFind ctx=Env_find env /\ LENGTH ds=LENGTH(source_lfpParams D) /\
   ALL(\a. source_fvarRange a<=hi /\ source_bvarBound a=0)ds /\
   ALL(\a. GradedDenoted S cval env(source_readAt hi a)phi rho)ds /\
   source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty) /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(cv_lparams cv)us)
    rho(source_lfpParams D)(MAP(\a. interp S cval env(source_readAt hi a)phi rho)ds) ==>
   source_gradedTy S cval env phi rho(source_readAt hi ty)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH us=LENGTH(cv_lparams cv) /\
    source_instPisWith ds(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME ty` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_INDEX_INSTANCE THEN MAP_EVERY EXISTS_TAC
     [`ctx:source_nest_ctx`;`hi:num`;`n:kname`;`caps:ind_caps`;`ni:num`] THEN
    ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`n:kname`;`CIIndAll cv caps`;
    `cv_lparams cv`;`us:klevel list`;`source_lfpOwnParams D m`;
    `source_mkPis(source_lfpIndices D m)(ESort(source_formerSort cv))`;`ds:kexpr list`;`ty:kexpr`;
    `hi:num`;`phi:kname->num`;`rho:num->V`]SOURCE_NAMED_INSTANCE_TYPED) THEN
  REWRITE_TAC[toConstantVal] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN `source_spineFit S cval env(Level_substFn phi(cv_lparams cv)us)rho(source_lfpOwnParams D m)
    (MAP(\a. interp S cval env(source_readAt hi a)phi rho)ds)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_MEMBER_CURRENT_PARAMETERS THEN MAP_EVERY EXISTS_TAC[`n:kname`;`cv:constant_val`;`caps:ind_caps`] THEN
    ASM_REWRITE_TAC[];ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY]]);;
let source_stored_instance_grading_theorems=[
 "SOURCE_LFP_INSTANCE_GRADED_TYPE",SOURCE_LFP_INSTANCE_GRADED_TYPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED INSTANCE GRADING VERIFIED] %s\n%!" name)source_stored_instance_grading_theorems;;
