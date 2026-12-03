(* Actual decoded source constructors carry every persistent companion needed for erased-payload recovery. *)
open Con_leche;;
open Source_container_decoded_value_record;;
open Source_fitted_decoded_fields;;
open Source_stored_ctor_return_guards;;
open Source_container_lfp_state;;

open Source_generated_decoded_value_record;;
open Source_stored_ctor_results;;
let SOURCE_PASS_CONTAINER_DECODED_RECOVERY_RECORD = prove
 (`!S priorval priorBlocks cval env blocks current r fe p isRec q tys g rd k j u xs phi rho prefix np.
   let major=source_storedClassMajor g rd k in
   let D=source_storedClassData blocks g rd k in let m=source_storedClassMember blocks g rd k in
   env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval priorBlocks /\ source_lfpShapeCoverage priorBlocks /\
   blocks=APPEND priorBlocks[current] /\ source_lfpNames current=source_memberNames(source_passShape q) /\
   source_checkBlockPass r fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
   source_classesNfs r env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_classesCtors r env(source_passShape q)tys rd(source_genClasses g)0(source_genClasses g)=INR(source_genCtors g) /\
   source_callClass rd k<LENGTH(source_genClasses g) /\
   source_lfpContainerSupportedState S env cval blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\
   source_lfpCtorResultCoverage env blocks /\
   source_classDecoded S(LENGTH(source_readClasses rd))(source_storedClassData blocks g rd)
    (source_storedClassLevels blocks g rd phi)(source_storedClassParams S cval env phi rho prefix g rd)
    (source_storedClassMember blocks g rd)u(k,(j,xs)) ==>
   ?former caps cv nf.
    source_lfpFormerRecord S D env cval /\ source_lfpFormerEntry D env m(source_majorInd major)former caps /\
    source_nthOption(source_lfpNames D)m=SOME(source_majorInd major) /\
    source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
    source_nthOption(source_majorCtors major)j=SOME(cv,nf) /\
    source_classCtorOf r env(source_passShape q)tys rd(source_genClasses g)(source_callClass rd k)(cv,nf)=
     INR(source_callCtor g rd k j) /\
    source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\
    source_lfpCtorUniform D cv /\ source_lfpCtorCanonicalSupport D cv /\
    source_lfpCtorResult D m j cv nf /\ source_lfpCtorReturnGuard D m cv nf /\
    source_targetCtorLevels major cv=source_majorLevels major /\
    cv_lparams cv=source_lfpLparams D /\ source_nameNodup(source_lfpLparams D) /\
    MEM D blocks /\ m<source_lfpMembers D /\
    source_nthOption(source_lfpCtorNames D m)j=SOME(cv_name cv) /\
    Env_find env(cv_name cv)=SOME(CICtor cv(LENGTH(source_lfpParams D))nf)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL SOURCE_PASS_CONTAINER_DECODED_CTOR_VALUE_RECORD) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `former:constant_val`(X_CHOOSE_THEN `caps:ind_caps`
    (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `nf:num` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPECL[`S:st_ops`;`LENGTH(source_readClasses rd)`;`source_storedClassData blocks g rd`;
    `source_storedClassLevels blocks g rd phi`;`source_storedClassParams S cval env phi rho prefix g rd`;
    `source_storedClassMember blocks g rd`;`u:V`;`k:num`;`j:num`;`xs:V list`]SOURCE_DECODED_STORED_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `fs:kexpr list` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `source_lfpCtorResults(source_storedClassData blocks g rd k)env /\
    source_lfpCtorReturnGuards(source_storedClassData blocks g rd k)env` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_CTOR_RESULT_COVERAGE;SOURCE_LFP_CTOR_RETURN_GUARD_COVERAGE];ALL_TAC] THEN
  MAP_EVERY(fun th -> MP_TAC th THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC])
   [SPECL[`source_storedClassData blocks g rd k`;`env:kenv`;`source_storedClassMember blocks g rd k`;`j:num`;
      `fs:kexpr list`;`cv_name cv`;`cv:constant_val`;`LENGTH(source_lfpParams(source_storedClassData blocks g rd k))`;`nf:num`]
      SOURCE_LFP_CTOR_RESULTS_LOOKUP;
    SPECL[`source_storedClassData blocks g rd k`;`env:kenv`;`source_storedClassMember blocks g rd k`;`j:num`;
      `fs:kexpr list`;`cv_name cv`;`cv:constant_val`;`LENGTH(source_lfpParams(source_storedClassData blocks g rd k))`;`nf:num`]
      SOURCE_LFP_CTOR_RETURN_GUARDS_LOOKUP] THEN
  UNDISCH_TAC `env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q))` THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `(blocks:source_lfp_datum list)=APPEND priorBlocks[current]` THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  MAP_EVERY EXISTS_TAC[`former:constant_val`;`caps:ind_caps`;`cv:constant_val`;`nf:num`] THEN ASM_REWRITE_TAC[]);;
let source_container_decoded_recovery_theorems=[
 "SOURCE_PASS_CONTAINER_DECODED_RECOVERY_RECORD",SOURCE_PASS_CONTAINER_DECODED_RECOVERY_RECORD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER DECODED VERIFIED] %s\n%!" name)source_container_decoded_recovery_theorems;;
