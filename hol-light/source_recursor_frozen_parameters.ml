(* Actual typed generated parameters fit the frozen original parameter
   telescope using the stored declared-name support. *)
open Con_leche;;
open Source_recursor_parameter_fit;;
open Source_stored_lfp_signature;;
open Source_stored_index_agreement;;
open Source_resolution_fields;;
let SOURCE_GENERATED_STORED_PARAMETER_FIT = prove
 (`!g c d fvs major S cval env phi rho indices base D m cv caps.
   SetTheory S /\ EnvModel_pred S env cval /\ source_generationReady g /\ d=LENGTH(source_genPrefix g) /\
   source_genMajor g c d=SOME(fvs,major) /\ LENGTH(indices:V list)=LENGTH fvs /\
   source_lfpFormerEntry D env m(source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor))cv caps /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   LENGTH(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor))=LENGTH(cv_lparams cv) /\
   LENGTH(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))=LENGTH(source_lfpParams D) /\
   GradedDenoted S cval env(source_readAt(d+LENGTH fvs)major)phi(source_consValues indices rho) /\
   ~(interp S cval env(source_readAt(d+LENGTH fvs)major)phi(source_consValues indices rho)=st_pt S) ==>
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)
    (Level_substFn phi(cv_lparams cv)(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)))base
    (source_lfpOwnParams D m)
     (MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `Env_find env(source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor))=SOME(CIIndAll cv caps) /\
    LENGTH(source_lfpOwnParams D m)=LENGTH(source_lfpParams D) /\
    source_mkPis(source_lfpOwnParams D m)(source_mkPis(source_lfpIndices D m)(ESort(source_formerSort cv)))=cv_type cv /\
    source_constsResolve(source_lfpFrozenEnv D)(cv_type cv)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_constsResolve(source_lfpFrozenEnv D))(source_lfpOwnParams D m)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_MK_PIS_RESOLVES];ALL_TAC] THEN
  MP_TAC(SPECL[`source_lfpOwnParams D m`;`S:st_ops`;`source_lfpFrozenValues D`;`source_lfpFrozenEnv D`;
    `cval:kname->(kname->num)->V`;`env:kenv`;
    `Level_substFn phi(cv_lparams cv)(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor))`;
    `base:num->V`;`MAP(\a. interp S cval env(source_readAt d a)phi rho)
      (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))`]SOURCE_RESOLVED_SPINE_FIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC SOURCE_GENERATED_PARAMETER_FIT THEN
  MAP_EVERY EXISTS_TAC[`fvs:kexpr list`;`major:kexpr`;`indices:V list`;`caps:ind_caps`;
    `source_mkPis(source_lfpIndices D m)(ESort(source_formerSort cv))`] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_recursor_frozen_parameters_theorems=[
 "SOURCE_GENERATED_STORED_PARAMETER_FIT",SOURCE_GENERATED_STORED_PARAMETER_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECURSOR FROZEN PARAMETERS VERIFIED] %s\n%!" name)source_recursor_frozen_parameters_theorems;;
