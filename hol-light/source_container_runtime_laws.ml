(* The actually looked-up runtime constructor is the exact generated row;
   all its stored semantic companions are inherited in the final model. *)
open Con_leche;;
open Source_container_selected_laws;;
open Source_stored_lfp_signature;;
open Source_declaration_checks;;
open Source_resolution_reading;;
open Source_selected_ctor_laws;;
let SOURCE_PASS_CONTAINER_RUNTIME_CTOR_LAWS = prove
 (`!S priorval priorBlocks cval env blocks current r fe p isRec q tys g rd k j x np next out actual count fields.
   let cv=source_ctorVal x in let nf=source_ctorNumFields x in
   let major=source_storedClassMajor g rd k in
   let D=source_storedClassData blocks g rd k in let m=source_storedClassMember blocks g rd k in
   env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval priorBlocks /\ source_lfpShapeCoverage priorBlocks /\
   blocks=APPEND priorBlocks[current] /\ source_lfpNames current=source_memberNames(source_passShape q) /\
   source_checkBlockPass r fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
   source_classesNfs r env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_callClass rd k<LENGTH(source_genClasses g) /\
   source_lfpContainerSupportedState S env cval blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\
   source_classesCtors r env(source_passShape q)tys rd(source_genClasses g)0(source_genClasses g)=INR(source_genCtors g) /\
   source_nthOption(source_getDefault(source_genCtors g)(source_callClass rd k)[])j=SOME x /\
   source_lfpCtorValueCoverage S cval env blocks /\ source_lfpCtorParameterCoverage S cval env blocks /\
   source_lfpCtorResultCoverage env blocks /\ source_lfpCtorReturnArityCoverage env blocks /\
   GradedTransfer S cval env next out /\ source_retainedNames cval env next out /\
   Env_find out(cv_name cv)=SOME(CICtor actual count fields) ==>
   ?fs former caps.
    actual=cv /\ count=LENGTH(source_lfpParams D) /\ fields=nf /\
    MEM D blocks /\ m<source_lfpMembers D /\
    source_lfpFormerRecord S D out next /\ source_lfpFormerEntry D out m(source_majorInd major)former caps /\
    source_nthOption(source_lfpNames D)m=SOME(source_majorInd major) /\
    source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)next out /\
    source_nthOption(source_lfpFields D m)j=SOME fs /\
    source_nthOption(source_lfpCtorNames D m)j=SOME(cv_name cv) /\
    Env_find out(cv_name cv)=SOME(CICtor cv(LENGTH(source_lfpParams D))nf) /\
    source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\
    source_lfpCtorUniform D cv /\ source_lfpCtorCanonicalSupport D cv /\
    cv_lparams cv=source_lfpLparams D /\ source_nameNodup(source_lfpLparams D) /\
    source_lfpCtorValues S D next out /\ source_lfpCtorParamLaw S D cv next out /\
    source_lfpCtorResult D m j cv nf /\ source_lfpCtorReturnArity D m cv nf`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_PASS_CONTAINER_GENERATED_CTOR_LAWS)))SOURCE_PASS_CONTAINER_GENERATED_CTOR_LAWS) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `fs:kexpr list`(X_CHOOSE_THEN `former:constant_val`(X_CHOOSE_THEN `caps:ind_caps` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `!n ci. Env_find env n=SOME ci ==> Env_find out n=SOME ci` ASSUME_TAC THENL
   [UNDISCH_TAC `source_retainedNames cval env next out` THEN
    REWRITE_TAC[SOURCE_RETAINED_NAMES;SOURCE_RESOLVED] THEN MESON_TAC[distinctness "option"];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`source_storedClassData blocks g rd k`;`source_ctorVal x`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`next:kname->(kname->num)->V`;`out:kenv`]SOURCE_RETAINED_RUNTIME_CTOR_LAWS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  SUBGOAL_THEN `Env_find out(cv_name(source_ctorVal x))=
    SOME(CICtor(source_ctorVal x)(LENGTH(source_lfpParams(source_storedClassData blocks g rd k)))(source_ctorNumFields x))`
    ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `actual=source_ctorVal x /\ count=LENGTH(source_lfpParams(source_storedClassData blocks g rd k)) /\
    fields=source_ctorNumFields x` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[injectivity "option";injectivity "constant_info"];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`fs:kexpr list`;`former:constant_val`;`caps:ind_caps`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_MP_TAC SOURCE_LFP_FORMER_ENTRY_EXTEND THEN EXISTS_TAC `env:kenv` THEN ASM_REWRITE_TAC[]);;
let source_container_runtime_laws_theorems=["SOURCE_PASS_CONTAINER_RUNTIME_CTOR_LAWS",SOURCE_PASS_CONTAINER_RUNTIME_CTOR_LAWS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED RUNTIME LAWS VERIFIED] %s\n%!" name)source_container_runtime_laws_theorems;;
