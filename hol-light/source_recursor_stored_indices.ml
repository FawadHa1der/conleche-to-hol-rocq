(* The actual generated index spine fits the stored frozen raw telescope.
   Metadata and retained name support supply the transfer; no domain
   equality or global support assumption on constant values is supplied. *)
open Con_leche;;
open Source_recursor_instance_fit;;
open Source_stored_index_agreement;;
open Source_stored_lfp_signature;;
open Source_resolution_fields;;
let SOURCE_GENERATED_STORED_INDEX_FIT = prove
 (`!g c fvs major D m n cv caps S cval env phi rho base indices.
   source_generationReady g /\ source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\
   source_lfpFormerEntry D env m n cv caps /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   LENGTH(cv_lparams cv)=LENGTH(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)) /\
   source_getDefault(source_genFormerTys g)c(EBVar 0)=source_instantiateLevels(cv_lparams cv)
     (source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor))(cv_type cv) /\
   LENGTH(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))=LENGTH(source_lfpParams D) /\
   source_majorNumIndices(source_getDefault(source_genClasses g)c source_defaultMajor)=LENGTH(source_lfpIndices D m) ==>
   (source_spineFit S cval env phi rho
     (source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs))indices <=>
    source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)
     (Level_substFn phi(cv_lparams cv)(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)))
     (source_consValues(MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g))a)phi rho)
       (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)))base)(source_lfpIndices D m)indices)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_FORMER_ENTRY] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(\a. source_fvarRange a<=LENGTH(source_genPrefix g) /\ source_bvarBound a=0)
    (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_READY_CLASS_ARGUMENT_BOUNDS];ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`LENGTH(source_genPrefix g)`;`fvs:kexpr list`;`major:kexpr`;
   `cv_type cv`;`source_lfpOwnParams D m`;`source_lfpIndices D m`;`source_formerSort cv`;`cv_lparams cv`;
   `source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)`;`S:st_ops`;
   `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`base:num->V`;`indices:V list`]
   SOURCE_GENERATED_INSTANCE_INDEX_FIT) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ALL(source_constsResolve(source_lfpFrozenEnv D))(source_lfpIndices D m)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_MK_PIS_RESOLVES];ALL_TAC] THEN
  MP_TAC(SPECL[`source_lfpIndices D m`;`S:st_ops`;`source_lfpFrozenValues D`;`source_lfpFrozenEnv D`;
   `cval:kname->(kname->num)->V`;`env:kenv`;
   `Level_substFn phi(cv_lparams cv)(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor))`;
   `source_consValues(MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g))a)phi rho)
     (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)))base`;
   `indices:V list`]SOURCE_RESOLVED_SPINE_FIT) THEN ASM_REWRITE_TAC[]);;
let source_recursor_stored_indices_theorems=[
 "SOURCE_GENERATED_STORED_INDEX_FIT",SOURCE_GENERATED_STORED_INDEX_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECURSOR STORED INDICES VERIFIED] %s\n%!" name)source_recursor_stored_indices_theorems;;
