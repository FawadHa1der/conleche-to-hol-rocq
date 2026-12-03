(* Arbitrary-fuel block completion with actual mixed-prefix provenance.
   Original fixed-fuel sources remain unchanged. Generic native and LFP
   constructions are reused; no fuel bound or semantic callback is added. *)
open Con_leche;;
open Source_anyfuel_container_generated_arities;;
open Source_anyfuel_prefix;;
open Source_container_decoded_fields;;
open Source_container_decoded_value_record;;
open Source_container_lfp_state;;
open Source_fitted_decoded_fields;;
open Source_fitted_generated_results;;
open Source_generated_stored_maps;;
open Source_major_arity_run;;
open Source_nest_context;;
open Source_pass_decoded_fields;;
open Source_stored_ctor_results;;
open Source_stored_ctor_return_guards;;

let SOURCE_ANYFUEL_CONTAINER_CORE_DECODED_RESULTS = prove
 (`!S priorval priorBlocks cval env blocks current mode anyFuel fe p isRec q tys g rd k j u xs phi rho prefix np fvs result.
   let major=source_storedClassMajor g rd k in let D=source_storedClassData blocks g rd k in
   let x=source_callCtor g rd k j in
   env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_lfpContainerReadingState S(source_flattenEnv fe)priorval priorBlocks /\ source_lfpShapeCoverage priorBlocks /\
   blocks=APPEND priorBlocks[current] /\ source_lfpNames current=source_memberNames(source_passShape q) /\
   source_checkBlockPass(source_pureKnot mode anyFuel)fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
   source_classesNfs(source_pureKnot mode anyFuel)env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_classesCtors(source_pureKnot mode anyFuel)env(source_passShape q)tys rd(source_genClasses g)0(source_genClasses g)=INR(source_genCtors g) /\
   source_callClass rd k<LENGTH(source_genClasses g) /\
   source_lfpContainerSupportedState S env cval blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\
   source_lfpCtorResultCoverage env blocks /\
   source_classDecoded S(LENGTH(source_readClasses rd))(source_storedClassData blocks g rd)
    (source_storedClassLevels blocks g rd phi)(source_storedClassParams S cval env phi rho prefix g rd)
    (source_storedClassMember blocks g rd)u(k,(j,xs)) /\
   SetTheory S /\ source_generationReady g /\
   st_mem S u(source_fittedClassUnion S(LENGTH(source_readClasses rd))(source_storedClassData blocks g rd)
    (source_storedClassLevels blocks g rd phi)(source_storedClassParams S cval env phi rho prefix g rd)
    (source_storedClassMember blocks g rd)) /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,result) ==>
   MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g)+source_ctorNumFields x)a)phi
    (source_consValues xs(source_consValues prefix rho)))
    (source_drop(source_majorNumParams major)(getAppArgs result))=
   source_classResultValues S(source_storedClassData blocks g rd)(source_storedClassLevels blocks g rd phi)
    (source_storedClassParams S cval env phi rho prefix g rd)(source_storedClassMember blocks g rd)k j xs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_ANYFUEL_PASS_CONTAINER_GENERATED_STORED_ARITIES)))SOURCE_ANYFUEL_PASS_CONTAINER_GENERATED_STORED_ARITIES) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  MP_TAC(INST [`source_pureKnot mode anyFuel`,`r:source_calls`]
    (SPECL(fst(strip_forall(concl SOURCE_PASS_CONTAINER_DECODED_CTOR_VALUE_RECORD)))SOURCE_PASS_CONTAINER_DECODED_CTOR_VALUE_RECORD)) THEN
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
  SUBGOAL_THEN `source_majorNumParams(source_storedClassMajor g rd k)=
    LENGTH(source_lfpParams(source_storedClassData blocks g rd k))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
      `env:kenv`;`tys:kexpr list`;`source_genClasses g`]SOURCE_PASS_CLASSES_ARITY_RUN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `source_majorArityRun(source_flattenEnv(source_passEnv q))(source_passShape q)
      (source_storedClassMajor g rd k)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[SOURCE_STORED_CLASS_MAJOR;SOURCE_GET_DEFAULT] THEN ASM_MESON_TAC[ALL_EL];
      ASM_MESON_TAC[SOURCE_MAJOR_ARITY_RUN]];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`LENGTH(source_readClasses rd)`;`source_storedClassData blocks g rd`;
    `source_storedClassLevels blocks g rd phi`;`source_storedClassParams S cval env phi rho prefix g rd`;
    `source_storedClassMember blocks g rd`;`u:V`;`k:num`;`j:num`;`xs:V list`;
    `source_storedClassData blocks g rd k`;`source_storedClassMember blocks g rd k`;`source_pureKnot mode anyFuel`;`env:kenv`;
    `source_passShape q`;`tys:kexpr list`;`rd:source_class_read`;`source_genClasses g`;`source_callClass rd k`;
    `(cv:constant_val,nf:num)`;`source_callCtor g rd k j`;`cval:kname->(kname->num)->V`;`phi:kname->num`;
    `source_consValues prefix rho`;`LENGTH(source_genPrefix g)`;`fvs:kexpr list`;`result:kexpr`;
    `source_majorInd(source_storedClassMajor g rd k)`;`former:constant_val`;`caps:ind_caps`]SOURCE_FITTED_GENERATED_RESULTS) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF;FST;SND;GSYM SOURCE_STORED_CLASS_MAJOR] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_STORED_CLASS_LEVELS;SOURCE_STORED_CLASS_PARAMS] THEN
    MP_TAC(SPECL[`g:source_class_gen`;`source_callClass rd k`]SOURCE_READY_MAJOR_PREFIX_BOUNDS) THEN
    ASM_REWRITE_TAC[GSYM SOURCE_STORED_CLASS_MAJOR] THEN ASM_MESON_TAC[];
    ASM_REWRITE_TAC[]]);;
let source_anyfuel_container_core_decoded_results_theorems=[
 "SOURCE_ANYFUEL_CONTAINER_CORE_DECODED_RESULTS",SOURCE_ANYFUEL_CONTAINER_CORE_DECODED_RESULTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL BLOCK VERIFIED] %s\n%!" name)source_anyfuel_container_core_decoded_results_theorems;;
