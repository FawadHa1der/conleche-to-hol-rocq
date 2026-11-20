(* Actual generated constructor fields fit precisely the persisted field
   row at the installed carrier. All raw telescope witnesses are recovered
   from the accepted stored opening, rather than supplied as assumptions. *)
open Con_leche;;
open Source_class_stored_telescope;;
open Source_stored_raw_field_fit;;
let SOURCE_CLASS_STORED_FIELD_FIT = prove
 (`!r env p tys rd ms c ca out S D m j cval phi rho d fvs result fs xs.
   SetTheory S /\ source_lfpFormerRecord S D env cval /\
   source_classCtorOf r env p tys rd ms c ca=INR out /\
   source_lfpCtorDomain S D m j(FST ca)(SND ca) /\ source_lfpCtorRawSyntax(FST ca) /\
   source_lfpCtorUniform D(FST ca) /\ source_lfpCtorCanonicalSupport D(FST ca) /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_nameNodup(source_lfpLparams D) /\ LENGTH(source_lfpLparams D)=LENGTH(cv_lparams(FST ca)) /\
   LENGTH(source_targetCtorLevels(source_getDefault ms c source_defaultMajor)(FST(ca:constant_val#num)))=LENGTH(source_lfpLparams D) /\
   LENGTH(source_majorArgs(source_getDefault ms c source_defaultMajor))=LENGTH(source_lfpParams D) /\
   ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)(source_majorArgs(source_getDefault ms c source_defaultMajor)) /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)(source_targetCtorLevels(source_getDefault ms c source_defaultMajor)(FST(ca:constant_val#num))))
    (\i. st_empty S)(source_lfpParams D)(MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_majorArgs(source_getDefault ms c source_defaultMajor))) /\
   source_openPisAtFvars(source_ctorNumFields out)(source_ctorDeclared out)d=SOME(fvs,result) /\
   source_nthOption(source_lfpFields D m)j=SOME fs ==>
   (source_spineFit S cval env phi rho(source_readFields d(MAP source_fvarTypeD fvs))xs <=>
    source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)(source_targetCtorLevels(source_getDefault ms c source_defaultMajor)(FST(ca:constant_val#num))))
     (source_lfpFrame S D(Level_substFn phi(source_lfpLparams D)(source_targetCtorLevels(source_getDefault ms c source_defaultMajor)(FST(ca:constant_val#num))))(source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_majorArgs(source_getDefault ms c source_defaultMajor)))(\i. st_empty S))(source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)(source_targetCtorLevels(source_getDefault ms c source_defaultMajor)(FST(ca:constant_val#num))))(source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_majorArgs(source_getDefault ms c source_defaultMajor)))(\i. st_empty S))))fs xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`rd:source_class_read`;
    `ms:source_target_major list`;`c:num`;`ca:constant_val#num`;`out:source_class_ctor`]SOURCE_CLASS_CTOR_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`rd:source_class_read`;
    `ms:source_target_major list`;`c:num`;`ca:constant_val#num`;`out:source_class_ctor`;`S:st_ops`;`D:source_lfp_datum`;
    `m:num`;`j:num`]SOURCE_CLASS_STORED_TELESCOPE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ps:kexpr list`(X_CHOOSE_THEN `raw:kexpr`(X_CHOOSE_THEN `fields:kexpr list`
    (X_CHOOSE_THEN `body:kexpr`(X_CHOOSE_THEN `canonical:kexpr` STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN `source_fvarRange(cv_type(FST(ca:constant_val#num)))=0 /\ source_bvarBound(cv_type(FST ca))=0`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_LFP_CTOR_RAW_SYNTAX;SOURCE_CLOSED_WITH_PARAMS];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`rd:source_class_read`;
    `ms:source_target_major list`;`c:num`;`ca:constant_val#num`;`out:source_class_ctor`;
    `ps:kexpr list`;`raw:kexpr`;`fields:kexpr list`;`body:kexpr`;`canonical:kexpr`;`d:num`;
    `fvs:kexpr list`;`result:kexpr`;`S:st_ops`;`cval:kname->(kname->num)->V`;`phi:kname->num`;
    `rho:num->V`;`\i:num. st_empty S`;`xs:V list`]SOURCE_CLASS_CANONICAL_FIELD_FIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`j:num`;`FST(ca:constant_val#num)`;`SND(ca:constant_val#num)`;
    `source_targetCtorLevels(source_getDefault ms c source_defaultMajor)(FST(ca:constant_val#num))`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_majorArgs(source_getDefault ms c source_defaultMajor))`;
    `canonical:kexpr`;`fs:kexpr list`;`xs:V list`]SOURCE_LFP_STORED_RAW_FIELD_FIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_TARGET_CTOR_INSTANCE];
    ASM_MESON_TAC[]]);;
let source_class_stored_field_fit_theorems=["SOURCE_CLASS_STORED_FIELD_FIT",SOURCE_CLASS_STORED_FIELD_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CLASS STORED FIELD FIT VERIFIED] %s\n%!" name)source_class_stored_field_fit_theorems;;
