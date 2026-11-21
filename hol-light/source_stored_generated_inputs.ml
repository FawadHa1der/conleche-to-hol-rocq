(* Fitted stored graph inputs recover the actual generated index telescope
   and major reading. The correspondence follows the installed former value. *)
open Con_leche;;
open Source_stored_parameter_frame_fit;;
open Source_recursor_stored_indices;;
open Source_recursor_former_value;;
let SOURCE_STORED_GENERATED_INPUTS = prove
 (`!S g c fvs major D m cv caps cval env phi rho indices.
   let cls=source_getDefault(source_genClasses g)c source_defaultMajor in
   let levels=Level_substFn phi(cv_lparams cv)(source_majorLevels cls) in
   let values=MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g))a)phi rho)(source_majorArgs cls) in
   let params=source_consValues values(\i. st_empty S) in
   SetTheory S /\ source_generationReady g /\
   source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\
   source_lfpFormerEntry D env m(source_majorInd cls)cv caps /\
   source_lfpFormerValues S D env cval /\ source_lfpParameterCoherence S D /\
   source_nthOption(source_lfpNames D)m=SOME(source_majorInd cls) /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   LENGTH(source_majorLevels cls)=LENGTH(cv_lparams cv) /\
   source_getDefault(source_genFormerTys g)c(EBVar 0)=source_instantiateLevels(cv_lparams cv)(source_majorLevels cls)(cv_type cv) /\
   LENGTH(source_majorArgs cls)=LENGTH(source_lfpParams D) /\
   source_majorNumIndices cls=LENGTH(source_lfpIndices D m) /\
   source_lfpParamSat S D levels params /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)levels params(source_lfpIndices D m)indices ==>
   source_spineFit S cval env phi rho(source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs))indices /\
   interp S cval env(source_readAt(LENGTH(source_genPrefix g)+LENGTH fvs)major)phi(source_consValues indices rho)=
    st_app S(source_lfpCarrier S D levels params m)(source_tupW S(source_lfpIndexLevel D levels m)indices)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`fvs:kexpr list`;`major:kexpr`;`D:source_lfp_datum`;`m:num`;
    `source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor)`;`cv:constant_val`;`caps:ind_caps`;
    `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
    `\i:num. st_empty S`;`indices:V list`]SOURCE_GENERATED_STORED_INDEX_FIT) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)
    (Level_substFn phi(cv_lparams cv)(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)))
    (\i. st_empty S)(source_lfpParams D)
    (MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g))a)phi rho)
      (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_PARAMETER_FRAME_FIT THEN
    MAP_EVERY EXISTS_TAC[`env:kenv`;`m:num`;`source_majorInd(source_getDefault(source_genClasses g)c source_defaultMajor)`;
      `cv:constant_val`;`caps:ind_caps`] THEN ASM_REWRITE_TAC[LENGTH_MAP];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_GENERATED_STORED_MAJOR_VALUE THEN EXISTS_TAC `caps:ind_caps` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_SPINE_FIT_LENGTH;SOURCE_READ_FIELDS_LENGTH;LENGTH_MAP];
    ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY];
    ASM_MESON_TAC[SOURCE_LFP_PARAMETER_COHERENCE]]);;
let source_stored_generated_inputs_theorems=["SOURCE_STORED_GENERATED_INPUTS",SOURCE_STORED_GENERATED_INPUTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED GENERATED INPUTS VERIFIED] %s\n%!" name)source_stored_generated_inputs_theorems;;
