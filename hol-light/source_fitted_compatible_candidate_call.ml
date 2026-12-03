(* A checked semantic class tag selects the executed constructor without
   replacing the arbitrary candidate frame by the class's true parameter frame. *)
open Con_leche;;
open Source_fitted_candidate_call_record;;
open Source_class_frame_compatibility;;
open Source_generated_class_bounds;;
let SOURCE_FITTED_COMPATIBLE_CANDIDATE_CALL = prove
 (`!S priorval priorBlocks cval env blocks current r fe p isRec q tys g rd k j xs psi candidate X idx np phi graphParams D m trueFrame.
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
   source_lfpFit S D psi candidate X m idx j xs /\
   source_lfpParamSat S D psi candidate /\
   c_inTupleSpace(st_core S)(source_lfpLevel D psi)(source_lfpWidth D)(source_lfpIndexSpace S D psi candidate)X ==>
   ?former caps cv nf.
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
    LENGTH xs=nf /\ LENGTH xs=source_ctorNumFields(source_callCtor g rd k j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;SOURCE_CLASS_COMPATIBLE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_callClass rd k<LENGTH(source_genClasses g)` ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[GSYM(ASSUME `rd=source_passReading q`)]
     (SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
      `env:kenv`;`tys:kexpr list`;`g:source_class_gen`;`k:num`]SOURCE_PASS_CALL_CLASS_BOUND)) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[LET_DEF;LET_END_DEF;
   ASSUME `source_storedClassData blocks g rd k=D`;
   ASSUME `source_storedClassMember blocks g rd k=m`]
   (SPECL[`S:st_ops`;`priorval:kname->(kname->num)->V`;`priorBlocks:source_lfp_datum list`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`blocks:source_lfp_datum list`;`current:source_lfp_datum`;
    `r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;`tys:kexpr list`;
    `g:source_class_gen`;`rd:source_class_read`;`k:num`;`j:num`;`xs:V list`;`psi:kname->num`;`candidate:num->V`;
    `X:num->V`;`idx:V`;`np:num`]SOURCE_FITTED_CANDIDATE_CALL_RECORD)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]);;
let source_fitted_compatible_candidate_call_theorems=[
 "SOURCE_FITTED_COMPATIBLE_CANDIDATE_CALL",SOURCE_FITTED_COMPATIBLE_CANDIDATE_CALL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FITTED COMPATIBLE CANDIDATE CALL VERIFIED] %s\n%!" name)source_fitted_compatible_candidate_call_theorems;;
