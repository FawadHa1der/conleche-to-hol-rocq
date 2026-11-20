(* The actual graded generated major determines its frozen parameter fit.
   Together with the generated index fit it reads the constructed fibre. *)
open Con_leche;;
open Source_recursor_frozen_parameters;;
open Source_recursor_stored_indices;;
open Source_recursor_former_value;;
open Source_stored_lfp_signature;;
let SOURCE_TYPED_GENERATED_CARRIER = prove
 (`!g c fvs major S cval env phi rho indices D m cv caps.
   SetTheory S /\ EnvModel_pred S env cval /\ source_generationReady g /\
   source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\ LENGTH(indices:V list)=LENGTH(fvs:kexpr list) /\
   source_lfpFormerEntry D env m(source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor))cv caps /\
   source_lfpFormerValues S D env cval /\ source_nthOption(source_lfpNames D)m=SOME(source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor)) /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   LENGTH(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor))=LENGTH(cv_lparams cv) /\
   source_getDefault(source_genFormerTys g)c(EBVar 0)=source_instantiateLevels(cv_lparams cv)(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor))(cv_type cv) /\
   LENGTH(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))=LENGTH(source_lfpParams D) /\
   source_majorNumIndices(source_getDefault(source_genClasses g)c source_defaultMajor)=LENGTH(source_lfpIndices D m) /\
   source_spineFit S cval env phi rho(source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs))indices /\
   GradedDenoted S cval env(source_readAt(LENGTH(source_genPrefix g)+LENGTH(fvs:kexpr list))major)phi(source_consValues indices rho) /\
   st_IsTy S(interp S cval env(source_readAt(LENGTH(source_genPrefix g)+LENGTH(fvs:kexpr list))major)phi(source_consValues indices rho)) ==>
   interp S cval env(source_readAt(LENGTH(source_genPrefix g)+LENGTH(fvs:kexpr list))major)phi(source_consValues indices rho)=
    st_app S(source_lfpCarrier S D(Level_substFn phi(cv_lparams cv)(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)))(source_consValues(MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g))a)phi rho)(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)))(\i. st_empty S))m)
     (source_tupW S(source_lfpIndexLevel D(Level_substFn phi(cv_lparams cv)(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)))m)indices)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(interp S cval env(source_readAt(LENGTH(source_genPrefix g)+LENGTH(fvs:kexpr list))major)phi(source_consValues indices rho)=st_pt S)` ASSUME_TAC THENL
   [ASM_MESON_TAC[st_IsTy];ALL_TAC] THEN
  SUBGOAL_THEN `Env_find env(source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor))=SOME(CIIndAll cv caps)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY];ALL_TAC] THEN
  SUBGOAL_THEN `source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(cv_lparams cv)(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)))
    (\i. st_empty S)(source_lfpOwnParams D m)(MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g))a)phi rho)(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GENERATED_STORED_PARAMETER_FIT THEN
    MAP_EVERY EXISTS_TAC[`fvs:kexpr list`;`major:kexpr`;`indices:V list`;`caps:ind_caps`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`fvs:kexpr list`;`major:kexpr`;`D:source_lfp_datum`;`m:num`;
    `source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor)`;`cv:constant_val`;`caps:ind_caps`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `phi:kname->num`;`rho:num->V`;`\i:num. st_empty S`;`indices:V list`]SOURCE_GENERATED_STORED_INDEX_FIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_GENERATED_STORED_MAJOR_VALUE THEN EXISTS_TAC `caps:ind_caps` THEN ASM_REWRITE_TAC[]);;
let SOURCE_TYPED_GENERATED_CARRIER_MEMBER = prove
 (`!g c fvs major S cval env phi rho indices D m cv caps v.
   SetTheory S /\ EnvModel_pred S env cval /\ source_generationReady g /\
   source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\ LENGTH(indices:V list)=LENGTH(fvs:kexpr list) /\
   source_lfpFormerEntry D env m(source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor))cv caps /\
   source_lfpFormerValues S D env cval /\ source_nthOption(source_lfpNames D)m=SOME(source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor)) /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   LENGTH(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor))=LENGTH(cv_lparams cv) /\
   source_getDefault(source_genFormerTys g)c(EBVar 0)=source_instantiateLevels(cv_lparams cv)(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor))(cv_type cv) /\
   LENGTH(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))=LENGTH(source_lfpParams D) /\
   source_majorNumIndices(source_getDefault(source_genClasses g)c source_defaultMajor)=LENGTH(source_lfpIndices D m) /\
   source_spineFit S cval env phi rho(source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs))indices /\
   GradedDenoted S cval env(source_readAt(LENGTH(source_genPrefix g)+LENGTH(fvs:kexpr list))major)phi(source_consValues indices rho) /\
   st_IsTy S(interp S cval env(source_readAt(LENGTH(source_genPrefix g)+LENGTH(fvs:kexpr list))major)phi(source_consValues indices rho)) /\
   st_mem S v(interp S cval env(source_readAt(LENGTH(source_genPrefix g)+LENGTH(fvs:kexpr list))major)phi(source_consValues indices rho)) ==>
   st_mem S v(st_app S(source_lfpCarrier S D(Level_substFn phi(cv_lparams cv)(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)))(source_consValues(MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g))a)phi rho)(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)))(\i. st_empty S))m)
     (source_tupW S(source_lfpIndexLevel D(Level_substFn phi(cv_lparams cv)(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)))m)indices))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`fvs:kexpr list`;`major:kexpr`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `phi:kname->num`;`rho:num->V`;`indices:V list`;`D:source_lfp_datum`;`m:num`;`cv:constant_val`;`caps:ind_caps`]
    SOURCE_TYPED_GENERATED_CARRIER) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_recursor_typed_carrier_theorems=[
 "SOURCE_TYPED_GENERATED_CARRIER",SOURCE_TYPED_GENERATED_CARRIER;
 "SOURCE_TYPED_GENERATED_CARRIER_MEMBER",SOURCE_TYPED_GENERATED_CARRIER_MEMBER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECURSOR TYPED CARRIER VERIFIED] %s\n%!" name)source_recursor_typed_carrier_theorems;;
