(* Generated class return indices are precisely the stored result row.
   All original telescopes, heads and prefixes come from the executed
   class constructor and its persistent checked return guard. *)
open Con_leche;;
open Source_class_stored_field_fit;;
open Source_class_return_indices;;
open Source_canonical_result_values;;
open Source_stored_raw_result_values;;
let SOURCE_CLASS_STORED_RESULT_VALUES = prove
 (`!r env p tys rd ms c ca out S D m j cval phi rho d fvs result xs.
   SetTheory S /\ source_lfpFormerRecord S D env cval /\
   source_classCtorOf r env p tys rd ms c ca=INR out /\
   source_lfpCtorDomain S D m j(FST ca)(SND ca) /\ source_lfpCtorRawSyntax(FST ca) /\
   source_lfpCtorUniform D(FST ca) /\ source_lfpCtorCanonicalSupport D(FST ca) /\
   source_lfpCtorResult D m j(FST ca)(SND ca) /\ source_lfpCtorReturnGuard D m(FST ca)(SND ca) /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_nameNodup(source_lfpLparams D) /\ LENGTH(source_lfpLparams D)=LENGTH(cv_lparams(FST ca)) /\
   LENGTH(source_targetCtorLevels(source_getDefault ms c source_defaultMajor)(FST(ca:constant_val#num)))=LENGTH(source_lfpLparams D) /\
   source_majorNumParams(source_getDefault ms c source_defaultMajor)=LENGTH(source_lfpParams D) /\
   LENGTH(source_majorArgs(source_getDefault ms c source_defaultMajor))=LENGTH(source_lfpParams D) /\
   ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)(source_majorArgs(source_getDefault ms c source_defaultMajor)) /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)(source_targetCtorLevels(source_getDefault ms c source_defaultMajor)(FST(ca:constant_val#num))))
    (\i. st_empty S)(source_lfpParams D)(MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_majorArgs(source_getDefault ms c source_defaultMajor))) /\
   source_openPisAtFvars(source_ctorNumFields out)(source_ctorDeclared out)d=SOME(fvs,result) /\ LENGTH(xs:V list)=source_ctorNumFields out ==>
   MAP(\a. interp S cval env(source_readAt(d+source_ctorNumFields out)a)phi(source_consValues xs rho))
    (source_drop(source_majorNumParams(source_getDefault ms c source_defaultMajor))(getAppArgs result))=
   MAP(\a. interp S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)a
    (Level_substFn phi(source_lfpLparams D)(source_targetCtorLevels(source_getDefault ms c source_defaultMajor)(FST(ca:constant_val#num))))
    (source_consValues xs(source_lfpFrame S D(Level_substFn phi(source_lfpLparams D)(source_targetCtorLevels(source_getDefault ms c source_defaultMajor)(FST(ca:constant_val#num))))
      (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_majorArgs(source_getDefault ms c source_defaultMajor)))(\i. st_empty S))
      (source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)(source_targetCtorLevels(source_getDefault ms c source_defaultMajor)(FST(ca:constant_val#num))))
       (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_majorArgs(source_getDefault ms c source_defaultMajor)))(\i. st_empty S))))))
    (source_getDefault(source_lfpResults D m)j[])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`rd:source_class_read`;
    `ms:source_target_major list`;`c:num`;`ca:constant_val#num`;`out:source_class_ctor`]SOURCE_CLASS_CTOR_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ASSUME `source_lfpCtorReturnGuard D m(FST(ca:constant_val#num))(SND ca)`) THEN
  REWRITE_TAC[SOURCE_LFP_CTOR_RETURN_GUARD] THEN
  DISCH_THEN(CONJUNCTS_THEN2(K ALL_TAC)(X_CHOOSE_THEN `support:kenv`(X_CHOOSE_THEN `name:kname`
    (X_CHOOSE_THEN `ni:num` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `source_fvarRange(cv_type(FST(ca:constant_val#num)))=0 /\ source_bvarBound(cv_type(FST ca))=0 /\
    source_nameNodup(cv_lparams(FST ca))` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_CTOR_RAW_SYNTAX;SOURCE_CLOSED_WITH_PARAMS];ALL_TAC] THEN
  MP_TAC(SPECL[`support:kenv`;`name:kname`;`LENGTH(source_lfpParams D)`;`ni:num`;`FST(ca:constant_val#num)`;`SND(ca:constant_val#num)`;
    `source_targetCtorLevels(source_getDefault ms c source_defaultMajor)(FST(ca:constant_val#num))`]SOURCE_INSTANTIATED_CTOR_INDEX_PARTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ps:kexpr list`(X_CHOOSE_THEN `raw:kexpr`(X_CHOOSE_THEN `fields:kexpr list`
    (X_CHOOSE_THEN `body:kexpr`(X_CHOOSE_THEN `canonical:kexpr`(X_CHOOSE_THEN `cfs:kexpr list`
      (X_CHOOSE_THEN `cbody:kexpr` STRIP_ASSUME_TAC))))))) THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`rd:source_class_read`;
    `ms:source_target_major list`;`c:num`;`ca:constant_val#num`;`out:source_class_ctor`;
    `ps:kexpr list`;`raw:kexpr`;`fields:kexpr list`;`body:kexpr`;`d:num`;`fvs:kexpr list`;`result:kexpr`;
    `name:kname`;`source_targetCtorLevels(source_getDefault ms c source_defaultMajor)(FST(ca:constant_val#num))`;
    `S:st_ops`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`rho:num->V`;`\i:num. st_empty S`;`xs:V list`]
    SOURCE_CLASS_DECLARED_RETURN_INDICES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[SOURCE_TARGET_CTOR_INSTANCE];DISCH_TAC] THEN
  MP_TAC(SPECL[`source_targetCtorAt(source_getDefault ms c source_defaultMajor)(FST(ca:constant_val#num))`;
    `LENGTH(source_lfpParams D)`;`ps:kexpr list`;`raw:kexpr`;`SND(ca:constant_val#num)`;`fields:kexpr list`;`body:kexpr`;
    `canonical:kexpr`;`name:kname`;`source_targetCtorLevels(source_getDefault ms c source_defaultMajor)(FST(ca:constant_val#num))`;
    `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_majorArgs(source_getDefault ms c source_defaultMajor)))(\i. st_empty S)`;
    `xs:V list`]SOURCE_CANONICAL_RAW_INDEX_VALUES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[SOURCE_TARGET_CTOR_INSTANCE;SOURCE_LEVELS_RANGE;SOURCE_LEVELS_BOUND];DISCH_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`j:num`;`FST(ca:constant_val#num)`;`SND(ca:constant_val#num)`;
    `source_targetCtorLevels(source_getDefault ms c source_defaultMajor)(FST(ca:constant_val#num))`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `phi:kname->num`;`MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_majorArgs(source_getDefault ms c source_defaultMajor))`;
    `canonical:kexpr`;`xs:V list`]SOURCE_LFP_STORED_RAW_RESULT_VALUES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;
let source_class_stored_result_values_theorems=["SOURCE_CLASS_STORED_RESULT_VALUES",SOURCE_CLASS_STORED_RESULT_VALUES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CLASS STORED RESULT VALUES VERIFIED] %s\n%!" name)source_class_stored_result_values_theorems;;
