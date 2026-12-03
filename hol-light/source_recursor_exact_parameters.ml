(* The fitted generated telescope determines the exact common parameter
   values over the empty base, not merely an existential ParamSat witness. *)
open Con_leche;;
open Source_recursor_major_grading;;
open Source_recursor_frozen_parameters;;
open Source_stored_lfp_parameters;;
let SOURCE_READY_RECURSOR_EXACT_PARAMETERS = prove
 (`!g c slot fvs major ty S cval env phi rho prefix indices D m cv caps.
   SetTheory S /\ EnvModel_pred S env cval /\ source_lfpParameterCoherence S D /\
   source_generationReady g /\ source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME slot /\
   source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\ source_classGenRecTy g c=SOME ty /\
   source_lfpFormerEntry D env m(source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor))cv caps /\
   source_nthOption(source_lfpNames D)m=SOME(source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor)) /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   LENGTH(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor))=LENGTH(cv_lparams cv) /\
   LENGTH(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))=LENGTH(source_lfpParams D) /\
   GradedDenoted S cval env(source_readAt 0 ty)phi rho /\
   source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix /\
   source_spineFit S cval env phi(source_consValues prefix rho)
    (source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs))indices ==>
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)
    (Level_substFn phi(cv_lparams cv)(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)))
    (\i. st_empty S)(source_lfpParams D)
    (MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g))a)phi(source_consValues prefix rho))
      (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_READY_RECURSOR_MAJOR_GRADED)))SOURCE_READY_RECURSOR_MAJOR_GRADED) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[SOURCE_GRADEDTY] THEN STRIP_TAC] THEN
  SUBGOAL_THEN `LENGTH(indices:V list)=LENGTH(fvs:kexpr list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SPINE_FIT_LENGTH;SOURCE_READ_FIELDS_LENGTH;LENGTH_MAP];ALL_TAC] THEN
  SUBGOAL_THEN `source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)
    (Level_substFn phi(cv_lparams cv)(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)))
    (\i. st_empty S)(source_lfpOwnParams D m)
    (MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g))a)phi(source_consValues prefix rho))
      (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GENERATED_STORED_PARAMETER_FIT THEN
    MAP_EVERY EXISTS_TAC[`fvs:kexpr list`;`major:kexpr`;`indices:V list`;`caps:ind_caps`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[st_IsTy];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_LFP_PARAMETER_COHERENCE]);;
let source_recursor_exact_parameters_theorems=["SOURCE_READY_RECURSOR_EXACT_PARAMETERS",SOURCE_READY_RECURSOR_EXACT_PARAMETERS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECURSOR EXACT PARAMETERS VERIFIED] %s\n%!" name)source_recursor_exact_parameters_theorems;;
