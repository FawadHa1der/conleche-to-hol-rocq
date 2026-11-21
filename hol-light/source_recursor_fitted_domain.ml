(* Every fitted complete generated recursor input determines a fitted
   stored parameter/index fibre. No semantic fit is supplied separately. *)
open Con_leche;;
open Source_recursor_major_grading;;
open Source_recursor_input_parts;;
open Source_recursor_leaf_values;;
open Source_recursor_stored_fit;;
let SOURCE_FITTING_RECURSOR_STORED_FITS = prove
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
    source_lfpParamSat S D(Level_substFn phi(cv_lparams cv)(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)))(source_consValues(MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g))a)phi(source_consValues prefix rho))(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)))(\i. st_empty S)) /\
    source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(cv_lparams cv)(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)))(source_consValues(MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g))a)phi(source_consValues prefix rho))(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)))(\i. st_empty S))(source_lfpIndices D m)indices`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`fvs:kexpr list`;`major:kexpr`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `phi:kname->num`;`rho:num->V`;`values:V list`]SOURCE_RECURSOR_INPUT_PARTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `prefix:V list`(X_CHOOSE_THEN `indices:V list`(X_CHOOSE_THEN `v:V` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`slot:num`;`fvs:kexpr list`;`major:kexpr`;`ty:kexpr`;
    `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`prefix:V list`;`indices:V list`]
    SOURCE_READY_RECURSOR_MAJOR_GRADED) THEN ASM_REWRITE_TAC[SOURCE_GRADEDTY] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`fvs:kexpr list`;`major:kexpr`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `phi:kname->num`;`source_consValues prefix rho`;`indices:V list`;`D:source_lfp_datum`;`m:num`;`cv:constant_val`;`caps:ind_caps`]
    SOURCE_TYPED_GENERATED_STORED_FITS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC[`prefix:V list`;`indices:V list`;`v:V`] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`fvs:kexpr list`;`major:kexpr`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
      `phi:kname->num`;`source_consValues prefix rho`;`indices:V list`;`D:source_lfp_datum`;`m:num`;`cv:constant_val`;`caps:ind_caps`;`v:V`]
      SOURCE_TYPED_GENERATED_CARRIER_MEMBER) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_READY_RECURSOR_RESULT_VALUES THEN EXISTS_TAC `slot:num` THEN ASM_REWRITE_TAC[]]);;
let source_recursor_fitted_domain_theorems=["SOURCE_FITTING_RECURSOR_STORED_FITS",SOURCE_FITTING_RECURSOR_STORED_FITS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECURSOR FITTED DOMAIN VERIFIED] %s\n%!" name)source_recursor_fitted_domain_theorems;;
