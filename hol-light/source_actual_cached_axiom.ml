(* ParsedC's literal axiom arm, including its index-based pin predicates.
   Quot.sound bypasses common inference; sorryAx runs it and pushes nothing.
   State remains justified at the pre-push environment until the next flush. *)
open Con_leche;;
open Source_actual_cached_decl_common;;
open Source_cached_calls;;
open Source_cached_control;;
open Source_cached_install_guards;;
open Source_cached_invariant;;
open Source_fueled_scopes;;
open Source_fuel_run_composition;;
open Source_indexed_env;;
open Source_indexed_lookup_v2;;
open Source_table_records;;
open Source_table_flatten;;
open Source_full_dispatch;;
open Source_axiom_stage;;
open Source_axiom_pins;;
open Source_trust_pins;;
open Source_quotient_stage;;
open Source_canon_info;;
open Source_inference;;
open Source_lambda;;
let SOURCE_INDEXED_STD_AXIOM_OK = new_definition
 `source_indexedStdAxiomOk fe cv <=> if cv_name cv=source_propextName then
   source_indexedFind fe eqName=SOME eqCI /\
   source_indPin(source_indexedFind fe source_iffName)(toConstantVal source_iffA) /\
   source_ctorPin(source_indexedFind fe source_iffIntroName)2 2(toConstantVal source_iffIntroA) /\
   source_recPin(source_indexedFind fe source_iffRecName)4 4(toConstantVal source_iffRecA) /\
   source_matchesPin cv source_propextA
   else if cv_name cv=source_choiceName then
   source_indPin(source_indexedFind fe source_nonemptyName)(toConstantVal source_nonemptyA) /\
   source_ctorPin(source_indexedFind fe source_nonemptyIntroName)1 1(toConstantVal source_nonemptyIntroA) /\
   source_recPin(source_indexedFind fe source_nonemptyRecName)3 3(toConstantVal source_nonemptyRecA) /\
   source_matchesPin cv source_choiceA else F`;;
let SOURCE_INDEXED_TRUST_COMPILER_OK = new_definition
 `source_indexedTrustCompilerOk fe cv <=>
   source_indPin(source_indexedFind fe source_trueName)source_trueCvA /\
   source_ctorPin(source_indexedFind fe source_trueIntroName)0 0 source_trueIntroCvA /\
   source_matchesPin cv source_trustCompilerA`;;
let SOURCE_INDEXED_REDUCE_STORED_OK = new_definition
 `source_indexedReduceStoredOk fe c <=> match source_indexedFind fe c with
   SOME(CIAxiom cv) -> source_matchesPin cv(source_reduceOpCvA c) | _ -> F`;;
let SOURCE_INDEXED_REDUCE_ELEM_OK = new_definition
 `source_indexedReduceElemOk fe c <=> if c=source_reduceNatName then
   source_indexedFind fe natName=SOME n_natRaw
   else source_indPin(source_indexedFind fe source_boolName)source_boolCvA`;;
let SOURCE_INDEXED_OF_REDUCE_AX_OK = new_definition
 `source_indexedOfReduceAxOk fe cv <=> let c=source_ofReduceOp(cv_name cv) in
   source_indexedFind fe eqName=SOME eqCI /\ source_indexedReduceElemOk fe c /\
   source_indexedReduceStoredOk fe c /\ source_matchesPin cv(source_ofReducePinA(cv_name cv))`;;
let SOURCE_INDEXED_AXIOM_GUARDS = prove
 (`!fe env. (!name.source_indexedFind fe name=Env_find env name) ==>
   (!cv.source_indexedStdAxiomOk fe cv=source_stdAxiomOk env cv) /\
   (!cv.source_indexedTrustCompilerOk fe cv=source_trustCompilerOk env cv) /\
   (!c.source_indexedReduceStoredOk fe c=source_reduceStoredOk env c) /\
   (!c.source_indexedReduceElemOk fe c=source_reduceElemOk env c) /\
   (!cv.source_indexedOfReduceAxOk fe cv=source_ofReduceAxOk env cv)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[SOURCE_INDEXED_STD_AXIOM_OK;SOURCE_STD_AXIOM_OK;SOURCE_EQ_PRESENT;
    SOURCE_INDEXED_TRUST_COMPILER_OK;SOURCE_TRUST_COMPILER_OK;
    SOURCE_INDEXED_REDUCE_STORED_OK;SOURCE_REDUCE_STORED_OK;
    SOURCE_INDEXED_REDUCE_ELEM_OK;SOURCE_REDUCE_ELEM_OK;
    SOURCE_INDEXED_OF_REDUCE_AX_OK;SOURCE_OF_REDUCE_AX_OK]);;
let SOURCE_ACTUAL_CACHED_AXIOM_AFTER = new_definition
 `source_actualCachedAxiomAfter fe cv=
   if source_indexedStdAxiomOk fe cv then source_cachedPure(source_indexedPush fe(CIAxiom cv))
   else if cv_name cv=source_trustCompilerName then
    if source_indexedTrustCompilerOk fe cv then source_cachedPure(source_indexedPush fe(CIAxiom cv))
    else source_cachedThrow(MK_source_error SourceUnsupported SourceCoreReductionUnsupported)
   else if cv_name cv=source_ofReduceNatName \/ cv_name cv=source_ofReduceBoolName then
    if source_indexedOfReduceAxOk fe cv then source_cachedPure(source_indexedPush fe(CIAxiom cv))
    else source_cachedThrow(MK_source_error SourceUnsupported SourceCoreReductionUnsupported)
   else if cv_name cv=source_propextName \/ cv_name cv=source_choiceName then
    source_cachedThrow(MK_source_error SourceUnsupported SourceCoreReductionUnsupported)
   else if cv_name cv=source_sorryAxName then source_cachedPure fe
   else source_cachedThrow(MK_source_error SourceUnsupported SourceCoreReductionUnsupported)`;;
let SOURCE_ACTUAL_CACHED_CHECK_AXIOM = new_definition
 `source_actualCachedCheckAxiom fuel mode exclusive key fe cv=
   if cv_name cv=quotSoundName then
    if source_canonInfoFast(CIAxiom cv)q_soundRaw then source_cachedPure fe
    else source_cachedThrow(MK_source_error SourceUnsupported SourceFormerTelescope)
   else source_cachedBind(source_actualCachedCheckConstant fuel mode exclusive key fe cv)
    (\unused.source_actualCachedAxiomAfter fe cv)`;;
let SOURCE_ACTUAL_CACHED_AXIOM_AFTER_REFINEMENT = prove
 (`!before cv st.source_actualCachedAxiomAfter(source_indexedMake before)cv st=
   source_cachedLift(source_bind(source_fullLift before(source_checkAxiomAfter(source_flattenEnv before)cv))
    (\after.INR(source_indexedMake after)))st`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL[`source_indexedMake before`;`source_flattenEnv before`] SOURCE_INDEXED_AXIOM_GUARDS) THEN
  REWRITE_TAC[SOURCE_INDEXED_MAKE_FIND;SOURCE_FLATTEN_FIND] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_ACTUAL_CACHED_AXIOM_AFTER;SOURCE_CHECK_AXIOM_AFTER] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[SOURCE_CACHED_PURE;SOURCE_CACHED_THROW;SOURCE_CACHED_LIFT;SOURCE_FULL_LIFT;
    SOURCE_BIND_INR;SOURCE_BIND_INL;SOURCE_FAIL;SOURCE_INDEXED_PUSH_MAKE;
    SOURCE_FLATTEN_ENV;env_consts;SOURCE_FULL_SET_CONSTS;SOURCE_FULL_ADD_CONST;
    SOURCE_FULL_ENV_REBUILD]);;
let SOURCE_ACTUAL_CACHED_AXIOM_SIMULATION = prove
 (`!fuel mode exclusive key before cv st out next pins.
   source_fueledPrefixShape before /\ source_cachedOK mode(source_flattenEnv before)st /\
   source_actualCachedCheckAxiom fuel mode exclusive key(source_indexedMake before)cv st=INR(out,next) ==>
   source_cachedOK mode(source_flattenEnv before)next /\ source_cachedResidue next /\
   ?after originalFuel.out=source_indexedMake after /\
    source_checkFullDecl(source_pureKnot mode originalFuel)pins before(DeclAxiom cv)=INR after`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_CHECK_AXIOM] THEN
  ASM_CASES_TAC `cv_name cv=quotSoundName` THENL
   [ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_CACHED_THROW;distinctness "sum"] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_OK_RESIDUE];ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC[`before:source_full_env`;`0`] THEN
    ASM_REWRITE_TAC[SOURCE_CHECK_FULL_DECL;SOURCE_CHECK_AXIOM_STAGE;SOURCE_CHECK_QUOTIENT_SOUND;
      SOURCE_FULL_LIFT;SOURCE_BIND_INR;SOURCE_FLATTEN_ENV;env_consts;SOURCE_FULL_SET_CONSTS;
      SOURCE_FULL_ENV_REBUILD];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_BIND_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?unit middle.
   source_actualCachedCheckConstant fuel mode exclusive key(source_indexedMake before)cv st=INR(unit,middle) /\
   source_actualCachedAxiomAfter(source_indexedMake before)cv middle=INR(out,next)`
   (X_CHOOSE_THEN `unit:bool`(X_CHOOSE_THEN `middle:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `unit=T /\ source_cachedOK mode(source_flattenEnv before)middle /\
   source_frame 0(cv_type cv) /\ source_splitInstallHeader(source_flattenEnv before)cv=INR T /\
   source_fuelRuns(\originalFuel.source_checkConstantVal(source_pureKnot mode originalFuel)
    (source_flattenEnv before)cv)T` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ACTUAL_CACHED_CONSTANT_SIMULATION THEN
    MAP_EVERY EXISTS_TAC[`fuel:num`;`exclusive:kexpr->bool`;`key:kexpr->num->num`;
      `source_indexedMake before`;`st:source_cached_state`] THEN
    ASM_REWRITE_TAC[SOURCE_INDEXED_MAKE_FIND;SOURCE_FLATTEN_FIND;
      SOURCE_INDEXED_FIND_PROJ;SOURCE_INDEXED_MAKE_TABLE;GSYM SOURCE_FULL_FIND_PROJ] THEN
    ASM_MESON_TAC[SOURCE_FUELED_PREFIX_SCOPES;SOURCE_FUELED_PREFIX_SHAPE;
      SOURCE_FULL_PROJECTION_REFINEMENT];ALL_TAC] THEN
  SUBGOAL_THEN `next=middle /\ ?after.out=source_indexedMake after /\
   source_fullLift before(source_checkAxiomAfter(source_flattenEnv before)cv)=INR after`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_AXIOM_AFTER_REFINEMENT;
      SOURCE_CACHED_LIFT_RUN;SOURCE_BIND_SUCCESS;injectivity "sum"];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_OK_RESIDUE];ALL_TAC] THEN
  UNDISCH_TAC `source_fuelRuns(\originalFuel.source_checkConstantVal(source_pureKnot mode originalFuel)
    (source_flattenEnv before)cv)T` THEN
  REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `originalFuel:num`) THEN
  MAP_EVERY EXISTS_TAC[`after:source_full_env`;`originalFuel:num`] THEN
  ASM_REWRITE_TAC[SOURCE_CHECK_FULL_DECL;SOURCE_CHECK_AXIOM_STAGE;SOURCE_BIND_INR]);;
let SOURCE_ACTUAL_CACHED_AXIOM_FLUSHED = prove
 (`!fuel mode exclusive key before cv st out next pins.
   source_fueledPrefixShape before /\ source_cachedResidue st /\
   source_cachedBind source_cachedFlush(\unused.
    source_actualCachedCheckAxiom fuel mode exclusive key(source_indexedMake before)cv)st=INR(out,next) ==>
   source_cachedResidue next /\ ?after originalFuel.out=source_indexedMake after /\
    source_checkFullDecl(source_pureKnot mode originalFuel)pins before(DeclAxiom cv)=INR after`,
  REWRITE_TAC[SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_FLUSH_RUN;PAIR_EQ;injectivity "sum"] THEN
  MESON_TAC[SOURCE_ACTUAL_CACHED_AXIOM_SIMULATION;SOURCE_CACHED_FLUSH_OK]);;
let source_actual_cached_axiom_theorems=[
 "SOURCE_INDEXED_AXIOM_GUARDS",SOURCE_INDEXED_AXIOM_GUARDS;
 "SOURCE_ACTUAL_CACHED_AXIOM_AFTER_REFINEMENT",SOURCE_ACTUAL_CACHED_AXIOM_AFTER_REFINEMENT;
 "SOURCE_ACTUAL_CACHED_AXIOM_SIMULATION",SOURCE_ACTUAL_CACHED_AXIOM_SIMULATION;
 "SOURCE_ACTUAL_CACHED_AXIOM_FLUSHED",SOURCE_ACTUAL_CACHED_AXIOM_FLUSHED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED AXIOM VERIFIED] %s\n%!" name)source_actual_cached_axiom_theorems;;
