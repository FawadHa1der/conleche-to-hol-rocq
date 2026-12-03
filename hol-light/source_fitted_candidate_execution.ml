(* Arbitrary compatible candidate fits retain the exact stored field row,
   constructor companions and executed generated rule. No carrier decoding. *)
open Con_leche;;
open Source_fitted_compatible_candidate_call;;
open Source_fitted_candidate_rule_run;;
open Source_fitted_candidate_ctor_record;;
open Source_class_frame_compatibility;;
open Source_stored_ctor_return_guards;;
open Source_stored_ctor_results;;
open Source_stored_ctor_field_length;;
open Source_stored_lfp_data;;
open Source_ctor_access;;
open Source_generated_stored_maps;;
let SOURCE_FITTED_CANDIDATE_EXECUTION = prove
 (`!S priorval priorBlocks cval env blocks current r fe p isRec q tys g rd k j xs psi candidate X idx np phi graphParams D m trueFrame recK stream gens envR rules.
   let major=source_storedClassMajor g rd k in
   env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval priorBlocks /\ source_lfpShapeCoverage priorBlocks /\
   blocks=APPEND priorBlocks[current] /\ source_lfpNames current=source_memberNames(source_passShape q) /\
   source_checkBlockPass r fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
   source_classesNfs r env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_classesCtors r env(source_passShape q)tys rd(source_genClasses g)0(source_genClasses g)=INR(source_genCtors g) /\
   rd=source_passReading q /\
   source_classCompatible(LENGTH(source_readClasses rd))(source_storedClassData blocks g rd)
    (source_storedClassLevels blocks g rd phi)graphParams(source_storedClassMember blocks g rd)D psi trueFrame m k /\
   source_lfpContainerSupportedState S env cval blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\
   source_lfpCtorResultCoverage env blocks /\
   source_classRecTysOk r env g recK(source_bs_recs(source_passShape q))stream(source_readClasses rd)=INR gens /\
   source_classRecsRulesOk r env envR g(source_classRecOf(source_readClasses rd)gens)
    gens(source_readClasses rd)=INR rules /\
   source_lfpFit S D psi candidate X m idx j xs /\
   source_lfpParamSat S D psi candidate /\
   c_inTupleSpace(st_core S)(source_lfpLevel D psi)(source_lfpWidth D)(source_lfpIndexSpace S D psi candidate)X ==>
   ?former caps cv nf fs rhs.
    source_lfpFormerRecord S D env cval /\ source_lfpFormerEntry D env m(source_majorInd major)former caps /\
    source_nthOption(source_lfpNames D)m=SOME(source_majorInd major) /\
    source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
    source_nthOption(source_majorCtors major)j=SOME(cv,nf) /\
    source_classCtorOf r env(source_passShape q)tys rd(source_genClasses g)(source_callClass rd k)(cv,nf)=
     INR(source_callCtor g rd k j) /\
    source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\
    source_lfpCtorUniform D cv /\ source_lfpCtorCanonicalSupport D cv /\
    source_targetCtorLevels major cv=source_majorLevels major /\
    cv_lparams cv=source_lfpLparams D /\ source_nameNodup(source_lfpLparams D) /\
    MEM D blocks /\ m<source_lfpMembers D /\
    source_nthOption(source_lfpCtorNames D m)j=SOME(cv_name cv) /\
    Env_find env(cv_name cv)=SOME(CICtor cv(LENGTH(source_lfpParams D))nf) /\
    LENGTH xs=nf /\ LENGTH xs=source_ctorNumFields(source_callCtor g rd k j) /\
    source_nthOption(source_lfpFields D m)j=SOME fs /\ LENGTH fs=nf /\
    source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)psi
     (source_lfpFrame S D psi candidate X)fs xs /\
    source_lfpCtorReturnGuard D m cv nf /\ source_lfpCtorResult D m j cv nf /\
    source_classGenRule g(source_classRecOf(source_readClasses rd)gens)
     (MAP LParam(cv_lparams(EL k gens)))(source_callClass rd k)(source_callCtor g rd k j)=SOME rhs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF]
   (SPECL(fst(strip_forall(concl SOURCE_FITTED_COMPATIBLE_CANDIDATE_CALL)))
    SOURCE_FITTED_COMPATIBLE_CANDIDATE_CALL)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   DISCH_THEN(X_CHOOSE_THEN `former:constant_val`(X_CHOOSE_THEN `caps:ind_caps`
    (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `nf:num` STRIP_ASSUME_TAC))))] THEN
  MP_TAC(REWRITE_RULE[SOURCE_LFP_FIT;SOURCE_CTOR_FITS_AT]
   (ASSUME `source_lfpFit S D psi candidate X m idx j xs`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `fs:kexpr list` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `source_lfpCtorReturnGuards D env /\ source_lfpCtorResults D env` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC(SPEC `D:source_lfp_datum`(REWRITE_RULE[SOURCE_LFP_CTOR_RETURN_GUARD_COVERAGE]
       (ASSUME `source_lfpCtorReturnGuardCoverage env blocks`))) THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC(SPEC `D:source_lfp_datum`(REWRITE_RULE[SOURCE_LFP_CTOR_RESULT_COVERAGE]
       (ASSUME `source_lfpCtorResultCoverage env blocks`))) THEN FIRST_ASSUM ACCEPT_TAC];ALL_TAC] THEN
  MP_TAC(SPECL[`D:source_lfp_datum`;`env:kenv`;`m:num`;`j:num`;`fs:kexpr list`;`cv_name cv`;
   `cv:constant_val`;`LENGTH(source_lfpParams D)`;`nf:num`]SOURCE_LFP_CTOR_RETURN_GUARDS_LOOKUP) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(SPECL[`D:source_lfp_datum`;`env:kenv`;`m:num`;`j:num`;`fs:kexpr list`;`cv_name cv`;
   `cv:constant_val`;`LENGTH(source_lfpParams D)`;`nf:num`]SOURCE_LFP_CTOR_RESULTS_LOOKUP) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`;
   `psi:kname->num`;`candidate:num->V`;`X:num->V`;`fs:kexpr list`]SOURCE_LFP_CTOR_FIELDS_LENGTH) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  SUBGOAL_THEN `k<LENGTH(source_readClasses rd)` ASSUME_TAC THENL
   [ACCEPT_TAC(CONJUNCT1(REWRITE_RULE[SOURCE_CLASS_COMPATIBLE]
     (ASSUME `source_classCompatible(LENGTH(source_readClasses rd))(source_storedClassData blocks g rd)
      (source_storedClassLevels blocks g rd phi)graphParams(source_storedClassMember blocks g rd)D psi trueFrame m k`)));ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
   `env:kenv`;`tys:kexpr list`;`g:source_class_gen`;`rd:source_class_read`;`k:num`;`j:num`;
   `(cv:constant_val,nf:num)`;`recK:num`;`stream:constant_val list`;`gens:constant_val list`;`envR:kenv`;
   `rules:(constant_val#source_target_major#kexpr list)list`]SOURCE_FITTED_CANDIDATE_RULE_RUN) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[GSYM SOURCE_STORED_CLASS_MAJOR] THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(X_CHOOSE_TAC `rhs:kexpr`)] THEN
  MAP_EVERY EXISTS_TAC[`former:constant_val`;`caps:ind_caps`;`cv:constant_val`;`nf:num`;`fs:kexpr list`;`rhs:kexpr`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_fitted_candidate_execution_theorems=["SOURCE_FITTED_CANDIDATE_EXECUTION",SOURCE_FITTED_CANDIDATE_EXECUTION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FITTED CANDIDATE EXECUTION VERIFIED] %s\n%!" name)source_fitted_candidate_execution_theorems;;
