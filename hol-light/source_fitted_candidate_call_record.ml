(* The actual generated constructor at a local candidate fit is selected
   before true-carrier decoding. Candidate frames and valuations stay exact. *)
open Con_leche;;
open Source_block_telescope;;
open Source_class_ctor_levels;;
open Source_fitted_candidate_ctor_record;;
open Source_class_fields;;
open Source_stored_lfp_domain_state;;
open Source_stored_ctor_syntax_state;;
open Source_container_generated_record;;
open Source_generated_stored_maps;;
open Source_major_ctor_source;;
open Source_nest_context;;
open Source_pass_ctor_metadata;;
open Source_positive_major_stored_position;;
open Source_stored_ctor_return_guards;;
open Source_stored_lfp_shape;;
open Source_stored_lfp_signature;;
open Source_container_lfp_state;;

open Source_generated_stored_record;;
open Source_major_stored_position;;
open Source_generated_ctor_position;;
let SOURCE_FITTED_CANDIDATE_CALL_RECORD = prove
 (`!S priorval priorBlocks cval env blocks current r fe p isRec q tys g rd k j xs psi candidate X idx np.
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
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`priorval:kname->(kname->num)->V`;`priorBlocks:source_lfp_datum list`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`blocks:source_lfp_datum list`;`current:source_lfp_datum`;
    `r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;`tys:kexpr list`;
    `g:source_class_gen`;`rd:source_class_read`;`k:num`;`np:num`]SOURCE_PASS_CONTAINER_GENERATED_STORED_RECORD) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `former:constant_val`(X_CHOOSE_THEN `caps:ind_caps` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_lfpConstructorDomains S(source_storedClassData blocks g rd k)env /\
   source_lfpCtorSyntax(source_storedClassData blocks g rd k)env` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_CONTAINER_SUPPORTED_STATE;SOURCE_LFP_CONTAINER_READING_STATE;
     SOURCE_LFP_CONSTRUCTOR_COVERAGE;SOURCE_LFP_CTOR_SYNTAX_COVERAGE];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`source_storedClassData blocks g rd k`;`env:kenv`;`psi:kname->num`;
   `candidate:num->V`;`X:num->V`;`source_storedClassMember blocks g rd k`;`idx:V`;`j:num`;`xs:V list`]
   SOURCE_LFP_TYPED_CANDIDATE_CTOR_RECORD) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `fs:kexpr list`(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `nf:num` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `source_lfpTableShape(source_storedClassData blocks g rd k) /\
    source_lfpCtorReturnGuards(source_storedClassData blocks g rd k)env` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_SHAPE_COVERAGE;SOURCE_LFP_CTOR_RETURN_GUARD_COVERAGE];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `env:kenv`;`tys:kexpr list`;`source_genClasses g`]SOURCE_BLOCK_PASS_CTOR_SOURCE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)
    (source_storedClassMajor g rd k)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_STORED_CLASS_MAJOR;SOURCE_GET_DEFAULT] THEN ASM_MESON_TAC[ALL_EL];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`priorval:kname->(kname->num)->V`;`priorBlocks:source_lfp_datum list`;
    `r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `source_storedClassMajor g rd k`;`np:num`;`source_storedClassData blocks g rd k`;`source_storedClassMember blocks g rd k`;
    `former:constant_val`;`caps:ind_caps`;`j:num`;`cv:constant_val`;`nf:num`]SOURCE_PASS_POSITIVE_MAJOR_STORED_POSITION) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];DISCH_TAC] THEN
  SUBGOAL_THEN `source_classCtorOf r env(source_passShape q)tys rd(source_genClasses g)(source_callClass rd k)(cv,nf)=
    INR(source_callCtor g rd k j)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GENERATED_CALL_CTOR_RUN THEN ASM_REWRITE_TAC[GSYM SOURCE_STORED_CLASS_MAJOR] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`source_storedClassData blocks g rd k`;`env:kenv`;`source_storedClassMember blocks g rd k`;`j:num`;
    `fs:kexpr list`;`cv_name cv`;`cv:constant_val`;`LENGTH(source_lfpParams(source_storedClassData blocks g rd k))`;`nf:num`]
    SOURCE_LFP_CTOR_RETURN_GUARDS_LOOKUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];DISCH_TAC] THEN
  SUBGOAL_THEN `ALL source_majorCtorLevels(source_genClasses g)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_PASS_GENERATED_CTOR_LEVELS THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
      `env:kenv`;`tys:kexpr list`] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_targetCtorLevels(source_storedClassMajor g rd k)cv=source_majorLevels(source_storedClassMajor g rd k)`
    ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_genClasses g`;`source_callClass rd k`;`(cv:constant_val,nf:num)`]SOURCE_DEFAULT_CLASS_CTOR_LEVELS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[GSYM SOURCE_STORED_CLASS_MAJOR] THEN ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL];
     REWRITE_TAC[FST;GSYM SOURCE_STORED_CLASS_MAJOR]];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`source_passShape q`;`tys:kexpr list`;`rd:source_class_read`;
   `source_genClasses g`;`source_callClass rd k`;`(cv:constant_val,nf:num)`;`source_callCtor g rd k j`]
   SOURCE_CLASS_CTOR_FIELDS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[FST;SND] THEN STRIP_TAC] THEN
  MAP_EVERY EXISTS_TAC[`former:constant_val`;`caps:ind_caps`;`cv:constant_val`;`nf:num`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_CTOR_RETURN_GUARD;SOURCE_LFP_FORMER_ENTRY]);;
let source_fitted_candidate_call_record_theorems=[
 "SOURCE_FITTED_CANDIDATE_CALL_RECORD",SOURCE_FITTED_CANDIDATE_CALL_RECORD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FITTED CANDIDATE CALL RECORD VERIFIED] %s\n%!" name)source_fitted_candidate_call_record_theorems;;
