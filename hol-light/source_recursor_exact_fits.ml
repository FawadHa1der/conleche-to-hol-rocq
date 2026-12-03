(* Exact fitted caller parameters and indices are extracted together from
   the actual complete generated recursor input. *)
open Con_leche;;
open Source_recursor_fitted_domain;;
open Source_recursor_exact_parameters;;
let SOURCE_FITTING_RECURSOR_EXACT_FITS = prove
 (`!g c slot fvs major ty S cval env phi rho values D m cv caps.
   SetTheory S /\ source_lfpParameterCoherence S D /\ EnvModel_pred S env cval /\ source_generationReady g /\
   source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\
   source_lfpFormerEntry D env m(source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor))cv caps /\
   source_lfpFormerValues S D env cval /\ source_nthOption(source_lfpNames D)m=SOME(source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor)) /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   LENGTH(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor))=LENGTH(cv_lparams cv) /\
   source_getDefault(source_genFormerTys g)c(EBVar 0)=source_instantiateLevels(cv_lparams cv)(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor))(cv_type cv) /\
   LENGTH(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))=LENGTH(source_lfpParams D) /\
   source_majorNumIndices(source_getDefault(source_genClasses g)c source_defaultMajor)=LENGTH(source_lfpIndices D m) /\
   source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME slot /\ source_classGenRecTy g c=SOME ty /\
   GradedDenoted S cval env(source_readAt 0 ty)phi rho /\
   source_spineFit S cval env phi rho(source_recursorFields g fvs major)values ==>
   ?prefix indices v. values=APPEND prefix(APPEND indices[v]) /\
    LENGTH prefix=LENGTH(source_genPrefix g) /\ LENGTH indices=LENGTH fvs /\
    source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix /\
    source_spineFit S cval env phi(source_consValues prefix rho)(source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs))indices /\
    st_mem S v(st_app S(source_lfpCarrier S D(Level_substFn phi(cv_lparams cv)(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)))(source_consValues(MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g))a)phi(source_consValues prefix rho))(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)))(\i. st_empty S))m)
     (source_tupW S(source_lfpIndexLevel D(Level_substFn phi(cv_lparams cv)(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)))m)indices)) /\
    interp S cval env(source_recursorResult g c fvs major)phi(source_consValues values rho)=
     st_app S(spine_apps S(interp S cval env(source_readAt(LENGTH(source_genPrefix g))(source_motVar g c))phi(source_consValues prefix rho))indices)v /\
    source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(cv_lparams cv)(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)))
     (\i. st_empty S)(source_lfpParams D)
     (MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g))a)phi(source_consValues prefix rho))
       (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))) /\
    source_lfpParamSat S D(Level_substFn phi(cv_lparams cv)(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)))(source_consValues(MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g))a)phi(source_consValues prefix rho))(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)))(\i. st_empty S)) /\
    source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(cv_lparams cv)(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)))(source_consValues(MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g))a)phi(source_consValues prefix rho))(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)))(\i. st_empty S))(source_lfpIndices D m)indices`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_FITTING_RECURSOR_STORED_FITS)))SOURCE_FITTING_RECURSOR_STORED_FITS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `prefix:V list`(X_CHOOSE_THEN `indices:V list`(X_CHOOSE_THEN `v:V` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC[`prefix:V list`;`indices:V list`;`v:V`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_READY_RECURSOR_EXACT_PARAMETERS)))SOURCE_READY_RECURSOR_EXACT_PARAMETERS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN MATCH_ACCEPT_TAC]);;
let source_recursor_exact_fits_theorems=["SOURCE_FITTING_RECURSOR_EXACT_FITS",SOURCE_FITTING_RECURSOR_EXACT_FITS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECURSOR EXACT FITS VERIFIED] %s\n%!" name)source_recursor_exact_fits_theorems;;
