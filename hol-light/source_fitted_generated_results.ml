(* The fitted decoded domain determines the actual generated return vector;
   all parameter fits and field counts are recovered from its stored row. *)
open Con_leche;;
open Source_fitted_decoded_fields;;
open Source_stored_parameter_frame_fit;;
open Source_class_stored_result_values;;
open Source_stored_ctor_field_length;;
open Source_decoded_result_values;;
let SOURCE_FITTED_GENERATED_RESULTS = prove
 (`!S count data levels params member u k j xs D m r env p tys rd ms c ca x cval phi rho d fvs result n cv caps.
   let us=source_targetCtorLevels(source_getDefault ms c source_defaultMajor)(FST(ca:constant_val#num)) in
   let values=MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_majorArgs(source_getDefault ms c source_defaultMajor)) in
   SetTheory S /\ st_mem S u(source_fittedClassUnion S count data levels params member) /\
   source_classDecoded S count data levels params member u(k,(j,xs)) /\
   data k=D /\ levels k=Level_substFn phi(source_lfpLparams D)us /\
   params k=source_consValues values(\i. st_empty S) /\ member k=m /\
   source_lfpFormerRecord S D env cval /\ source_lfpFormerEntry D env m n cv caps /\
   source_nthOption(source_lfpNames D)m=SOME n /\
   source_classCtorOf r env p tys rd ms c ca=INR x /\
   source_lfpCtorDomain S D m j(FST ca)(SND ca) /\ source_lfpCtorRawSyntax(FST ca) /\
   source_lfpCtorUniform D(FST ca) /\ source_lfpCtorCanonicalSupport D(FST ca) /\
   source_lfpCtorResult D m j(FST ca)(SND ca) /\ source_lfpCtorReturnGuard D m(FST ca)(SND ca) /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_nameNodup(source_lfpLparams D) /\ LENGTH(source_lfpLparams D)=LENGTH(cv_lparams(FST ca)) /\
   LENGTH us=LENGTH(source_lfpLparams D) /\
   source_majorNumParams(source_getDefault ms c source_defaultMajor)=LENGTH(source_lfpParams D) /\
   LENGTH(source_majorArgs(source_getDefault ms c source_defaultMajor))=LENGTH(source_lfpParams D) /\
   ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)(source_majorArgs(source_getDefault ms c source_defaultMajor)) /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)d=SOME(fvs,result) ==>
   MAP(\a. interp S cval env(source_readAt(d+source_ctorNumFields x)a)phi(source_consValues xs rho))
    (source_drop(source_majorNumParams(source_getDefault ms c source_defaultMajor))(getAppArgs result))=
   source_classResultValues S data levels params member k j xs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`count:num`;`data:num->source_lfp_datum`;`levels:num->kname->num`;
    `params:num->num->V`;`member:num->num`;`u:V`;`k:num`;`j:num`;`xs:V list`]SOURCE_FITTED_DECODED_PARAMETERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`count:num`;`data:num->source_lfp_datum`;`levels:num->kname->num`;
    `params:num->num->V`;`member:num->num`;`u:V`;`k:num`;`j:num`;`xs:V list`]SOURCE_DECODED_STORED_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `fs:kexpr list` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)
    (Level_substFn phi(source_lfpLparams D)(source_targetCtorLevels(source_getDefault ms c source_defaultMajor)(FST(ca:constant_val#num))))
    (\i. st_empty S)(source_lfpParams D)
    (MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_majorArgs(source_getDefault ms c source_defaultMajor)))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_PARAMETER_FRAME_FIT THEN
    MAP_EVERY EXISTS_TAC[`env:kenv`;`m:num`;`n:kname`;`cv:constant_val`;`caps:ind_caps`] THEN
    ASM_REWRITE_TAC[LENGTH_MAP] THEN ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(fs:kexpr list)=SND(ca:constant_val#num)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_CTOR_FIELDS_LENGTH THEN
    MAP_EVERY EXISTS_TAC[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`j:num`;`FST(ca:constant_val#num)`;
      `(levels:num->kname->num)k`;`(params:num->num->V)k`;
      `source_lfpCarrier S D((levels:num->kname->num)k)((params:num->num->V)k)`] THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[SOURCE_LFP_CARRIER_TYPED];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(xs:V list)=source_ctorNumFields x` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SPINE_FIT_LENGTH;SOURCE_CLASS_CTOR_FIELDS];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`rd:source_class_read`;
    `ms:source_target_major list`;`c:num`;`ca:constant_val#num`;`x:source_class_ctor`;`S:st_ops`;`D:source_lfp_datum`;
    `m:num`;`j:num`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`rho:num->V`;`d:num`;
    `fvs:kexpr list`;`result:kexpr`;`xs:V list`]SOURCE_CLASS_STORED_RESULT_VALUES) THEN
  ASM_REWRITE_TAC[SOURCE_CLASS_RESULT_VALUES]);;
let source_fitted_generated_results_theorems=["SOURCE_FITTED_GENERATED_RESULTS",SOURCE_FITTED_GENERATED_RESULTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FITTED GENERATED RESULTS VERIFIED] %s\n%!" name)source_fitted_generated_results_theorems;;
