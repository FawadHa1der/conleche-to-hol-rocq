(* Compiler-trust opaque certificates run against the pre-push core and
   read the proposed stored declaration through an overlay. The index
   is pushed only after both actual equality calls have succeeded. *)
open Con_leche;;
open Source_actual_cached_knot;;
open Source_actual_cached_decl_common;;
open Source_actual_cached_axiom;;
open Source_cached_calls;;
open Source_cached_control;;
open Source_cached_comparison_lists;;
open Source_cached_inference_operations;;
open Source_cached_resolution_walk;;
open Source_cached_invariant;;
open Source_cached_key_depth;;
open Source_cached_memo_lanes;;
open Source_indexed_env;;
open Source_indexed_lookup_v2;;
open Source_fueled_scopes;;
open Source_fuel_run_composition;;
open Source_knot_fuel_monotone;;
open Source_table_records;;
open Source_table_flatten;;
open Source_full_dispatch;;
open Source_trust_pins;;
open Source_trust_stage;;
open Source_declaration_checks;;
open Source_syntax;;
open Source_io;;
open Source_inference;;
open Source_lambda;;
let SOURCE_INDEXED_ONE_OVERLAY_FIND = prove
 (`!before ci name.source_indexedFind(source_indexedOverlayWith(source_indexedMake before)[ci])name=
   Env_find(source_flattenEnv(source_fullAddConst ci before))name`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_INDEXED_FIND;SOURCE_INDEXED_OVERLAY_WITH;SOURCE_INDEXED_MAKE;
    SOURCE_INDEXED_OVERLAY;SOURCE_INDEXED_MAP;SOURCE_INDEXED_VISIBLE;SOURCE_INDEXED_BASE;
    SOURCE_INDEXED_EMPTY_BASE;APPEND;find_const;LENGTH;ADD_CLAUSES] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_FLATTEN_ADD_CONST;ENV_FIND;env_consts;find_const] THEN
  REWRITE_TAC[GSYM SOURCE_INDEX_READ] THEN
  SIMP_TAC[SOURCE_INDEX_READ_BUILD_FULL;ARITH_RULE `n<=n+1`;ARITH_RULE `n<=SUC n`;GSYM SOURCE_FULL_FIND;
    SOURCE_FLATTEN_FIND]);;
let SOURCE_INDEXED_REDUCE_PIN_GUARD = new_definition
 `source_indexedReducePinGuard fe c <=>
   source_bvarBound(source_reduceDeclPin c)=0 /\ ~source_hasFvar(source_reduceDeclPin c) /\
   source_exprParams [](source_reduceDeclPin c) /\ source_indexedConstsResolve fe(source_reduceDeclPin c)`;;
let SOURCE_ACTUAL_CACHED_REDUCE_PIN = new_definition
 `source_actualCachedReducePin fuel mode fe fe2 c value=
   source_cachedBind(source_cachedRequire(source_indexedReduceStoredOk fe2 c /\ source_indexedReduceElemOk fe c)
    SourceUnsupported SourceCoreReductionUnsupported)(\unused.
   source_cachedBind(source_cachedRequire(source_indexedReducePinGuard fe c)
    SourceUnsupported SourceUnresolvedConstant)(\unused.
   source_cachedBind(source_cachedCallDefeq(source_actualCachedKnot fuel mode fe)0 value(source_reduceDeclPin c))(\okPin.
   source_cachedBind(source_cachedRequire okPin SourceUnsupported SourceCoreReductionUnsupported)(\unused.
   source_cachedBind(source_cachedCallDefeq(source_actualCachedKnot fuel mode fe)1
    (EApp value(source_reduceCertVar c))(source_reduceCertVar c))(\ok.
    source_cachedRequire ok SourceInternal SourceCoreReductionUnsupported)))))`;;
let SOURCE_ACTUAL_CACHED_REDUCE_TRACE = prove
 (`!fuel mode fe fe2 c value st unit next.
   source_actualCachedReducePin fuel mode fe fe2 c value st=INR(unit,next) <=>
   unit=T /\ source_indexedReduceStoredOk fe2 c /\ source_indexedReduceElemOk fe c /\
   source_indexedReducePinGuard fe c /\ ?middle.
    source_cachedCallDefeq(source_actualCachedKnot fuel mode fe)0 value(source_reduceDeclPin c)st=INR(T,middle) /\
    source_cachedCallDefeq(source_actualCachedKnot fuel mode fe)1
     (EApp value(source_reduceCertVar c))(source_reduceCertVar c)middle=INR(T,next)`,
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_REDUCE_PIN;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_REQUIRE_RUN] THEN
  MESON_TAC[]);;
let SOURCE_ACTUAL_REDUCE_INPUT_FRAMES = prove
 (`!c value.source_frame 0 value ==>
   source_frame 0(source_reduceDeclPin c) /\
   source_frame 1(EApp value(source_reduceCertVar c)) /\ source_frame 1(source_reduceCertVar c)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_frame 1 value` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_KEY_FRAME_MONO;ARITH_RULE `0<=1`];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_REDUCE_DECL_PIN;SOURCE_REDUCE_CERT_VAR;SOURCE_REDUCE_ELEM_TY] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_FRAME_APP;SOURCE_FRAME;SOURCE_WSCOPED;
    SOURCE_BVARBOUND;SOURCE_LEAVES_BOUNDED;SOURCE_FVARLEAVES;MEM;MEM_APPEND;PAIR_EQ] THEN
  CONV_TAC NUM_REDUCE_CONV);;
let SOURCE_ACTUAL_CACHED_REDUCE_SIMULATION = prove
 (`!fuel mode env env2 fe fe2 c value st unit next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   (!name.source_indexedFind fe2 name=Env_find env2 name) /\
   source_cachedOK mode env st /\ source_frame 0 value /\
   source_actualCachedReducePin fuel mode fe fe2 c value st=INR(unit,next) ==>
   unit=T /\ source_cachedOK mode env next /\
   source_fuelRuns(\originalFuel.source_checkReducePin(source_pureKnot mode originalFuel)env env2 c value)T`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_REDUCE_TRACE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame 0(source_reduceDeclPin c) /\
   source_frame 1(EApp value(source_reduceCertVar c)) /\ source_frame 1(source_reduceCertVar c)`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_REDUCE_INPUT_FRAMES];ALL_TAC] THEN
  SUBGOAL_THEN `source_reduceStoredOk env2 c /\ source_reduceElemOk env c /\ source_reducePinGuard env c`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_INDEXED_AXIOM_GUARDS;SOURCE_INDEXED_REDUCE_PIN_GUARD;
      SOURCE_REDUCE_PIN_GUARD;SOURCE_INDEXED_CONSTS_RESOLVE_EQ];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env middle /\
   source_fuelRuns(\originalFuel.source_call_defeq(source_pureKnot mode originalFuel)env 0
    value(source_reduceDeclPin c))T` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_KNOT_SIMULATION;SOURCE_CACHED_DEFEQ_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
   source_fuelRuns(\originalFuel.source_call_defeq(source_pureKnot mode originalFuel)env 1
    (EApp value(source_reduceCertVar c))(source_reduceCertVar c))T` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_KNOT_SIMULATION;SOURCE_CACHED_DEFEQ_RUN_LOCAL];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?originalFuel.
   source_call_defeq(source_pureKnot mode originalFuel)env 0 value(source_reduceDeclPin c)=INR T /\
   source_call_defeq(source_pureKnot mode originalFuel)env 1
    (EApp value(source_reduceCertVar c))(source_reduceCertVar c)=INR T` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN ASM_MESON_TAC[SOURCE_KNOT_BINARY_FAMILY_MONOTONE];
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN ASM_MESON_TAC[SOURCE_CHECK_REDUCE_CERTIFICATES]]);;
let SOURCE_ACTUAL_OPAQUE_COMMON_FUEL = prove
 (`!f1 f2 f3 mode env env2 cv value.
   source_checkConstantVal(source_pureKnot mode f1)env cv=INR T /\
   source_checkValue(source_pureKnot mode f2)env cv value=INR T /\
   source_checkReducePin(source_pureKnot mode f3)env env2(cv_name cv)value=INR T ==>
   ?fuel.source_checkConstantVal(source_pureKnot mode fuel)env cv=INR T /\
    source_checkValue(source_pureKnot mode fuel)env cv value=INR T /\
    source_checkReducePin(source_pureKnot mode fuel)env env2(cv_name cv)value=INR T`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CHECK_CONSTANT_RUN;SOURCE_CHECK_VALUE_RUN;SOURCE_CHECK_REDUCE_CERTIFICATES] THEN
  STRIP_TAC THEN EXISTS_TAC `f1+f2+f3:num` THEN
  ASM_MESON_TAC[REWRITE_RULE[SOURCE_CACHED_UNARY_PURE]
    (SPEC `SourceMemoInfer` SOURCE_KNOT_UNARY_FUEL_MONO);
    SOURCE_KNOT_ENSURE_SORT_FUEL_MONO;SOURCE_KNOT_BINARY_FUEL_MONO;
    ARITH_RULE `f1<=f1+f2+f3`;ARITH_RULE `f2<=f1+f2+f3`;ARITH_RULE `f3<=f1+f2+f3`]);;
let SOURCE_ACTUAL_CACHED_CHECK_NATIVE_OPAQUE = new_definition
 `source_actualCachedCheckNativeOpaque fuel mode exclusive key fe cv value=
   source_cachedBind(source_actualCachedCheckConstant fuel mode exclusive key fe cv)(\unused.
   if MEM(cv_name cv)source_reduceOpNames then
    source_cachedBind(source_actualCachedCheckOpaqueCI fuel mode exclusive key fe cv value)(\ci.
    source_cachedBind(source_actualCachedReducePin fuel mode fe(source_indexedOverlayWith fe[ci])(cv_name cv)value)
     (\unused.source_cachedPure(source_indexedPush fe ci)))
   else source_cachedThrow(MK_source_error SourceInternal SourceCoreReductionUnsupported))`;;
let SOURCE_ACTUAL_CACHED_NATIVE_OPAQUE_SIMULATION = prove
 (`!fuel mode exclusive key before cv value st out next pins.
   source_fueledPrefixShape before /\ source_cachedOK mode(source_flattenEnv before)st /\
   source_actualCachedCheckNativeOpaque fuel mode exclusive key(source_indexedMake before)cv value st=INR(out,next) ==>
   out=source_indexedMake(source_fullAddConst(CIAxiom cv)before) /\
   source_cachedOK mode(source_flattenEnv before)next /\ source_cachedResidue next /\
   ?originalFuel.source_checkFullDecl(source_pureKnot mode originalFuel)pins before(DeclOpaque cv value)=
    INR(source_fullAddConst(CIAxiom cv)before)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_CHECK_NATIVE_OPAQUE;SOURCE_CACHED_BIND_RUN] THEN
  ASM_CASES_TAC `MEM(cv_name cv)source_reduceOpNames` THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_THROW_NO_RUN;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `?unit s1 ci s2 reduceUnit.
   source_actualCachedCheckConstant fuel mode exclusive key(source_indexedMake before)cv st=INR(unit,s1) /\
   source_actualCachedCheckOpaqueCI fuel mode exclusive key(source_indexedMake before)cv value s1=INR(ci,s2) /\
   source_actualCachedReducePin fuel mode(source_indexedMake before)
     (source_indexedOverlayWith(source_indexedMake before)[ci])(cv_name cv)value s2=INR(reduceUnit,next) /\
   out=source_indexedPush(source_indexedMake before)ci`
   (X_CHOOSE_THEN `unit:bool`(X_CHOOSE_THEN `s1:source_cached_state`
    (X_CHOOSE_THEN `ci:constant_info`(X_CHOOSE_THEN `s2:source_cached_state`
     (X_CHOOSE_THEN `reduceUnit:bool` STRIP_ASSUME_TAC))))) THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_envScoped(source_flattenEnv before) /\ source_rulesScoped(source_flattenEnv before) /\
   source_ruleRhsScoped(source_flattenEnv before) /\ source_projectionScoped(source_flattenEnv before) /\
   (!name.source_indexedFind(source_indexedMake before)name=Env_find(source_flattenEnv before)name) /\
   (!name field.source_indexedFindProj(source_indexedMake before)name field=
     Env_findProj(source_flattenEnv before)name field)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_INDEXED_MAKE_FIND;SOURCE_FLATTEN_FIND;SOURCE_INDEXED_FIND_PROJ;
      SOURCE_INDEXED_MAKE_TABLE;GSYM SOURCE_FULL_FIND_PROJ] THEN
    ASM_MESON_TAC[SOURCE_FUELED_PREFIX_SCOPES;SOURCE_FUELED_PREFIX_SHAPE;
      SOURCE_FULL_PROJECTION_REFINEMENT];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode(source_flattenEnv before)s1 /\ source_frame 0(cv_type cv) /\
   source_fuelRuns(\f.source_checkConstantVal(source_pureKnot mode f)(source_flattenEnv before)cv)T`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_CONSTANT_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `ci=CIAxiom cv /\ source_cachedOK mode(source_flattenEnv before)s2 /\ source_frame 0 value /\
   source_fuelRuns(\f.source_checkValue(source_pureKnot mode f)(source_flattenEnv before)cv value)T`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_OPAQUE_CI_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode(source_flattenEnv before)next /\
   source_fuelRuns(\f.source_checkReducePin(source_pureKnot mode f)(source_flattenEnv before)
    (source_flattenEnv(source_fullAddConst(CIAxiom cv)before))(cv_name cv)value)T`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_REDUCE_SIMULATION;SOURCE_INDEXED_ONE_OVERLAY_FIND];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_INDEXED_PUSH_MAKE] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_OK_RESIDUE];ALL_TAC] THEN
  SUBGOAL_THEN `?originalFuel.
   source_checkConstantVal(source_pureKnot mode originalFuel)(source_flattenEnv before)cv=INR T /\
   source_checkValue(source_pureKnot mode originalFuel)(source_flattenEnv before)cv value=INR T /\
   source_checkReducePin(source_pureKnot mode originalFuel)(source_flattenEnv before)
    (source_flattenEnv(source_fullAddConst(CIAxiom cv)before))(cv_name cv)value=INR T`
   (X_CHOOSE_TAC `originalFuel:num`) THENL
   [ASM_MESON_TAC[SOURCE_FUEL_RUNS;SOURCE_ACTUAL_OPAQUE_COMMON_FUEL];ALL_TAC] THEN
  EXISTS_TAC `originalFuel:num` THEN
  ASM_REWRITE_TAC[SOURCE_CHECK_FULL_DECL;SOURCE_CHECK_OPAQUE_STAGE;SOURCE_CHECK_OPAQUE_VALUE;
    SOURCE_FULL_LIFT;SOURCE_BIND_INR;GSYM SOURCE_FLATTEN_ADD_CONST;SOURCE_FULL_SET_CONSTS;
    SOURCE_FLATTEN_ENV;env_consts;SOURCE_FULL_ADD_CONST;SOURCE_FULL_CONSTS;SOURCE_FULL_TABLES]);;
let source_actual_cached_reduce_pin_theorems=[
 "SOURCE_INDEXED_ONE_OVERLAY_FIND",SOURCE_INDEXED_ONE_OVERLAY_FIND;
 "SOURCE_ACTUAL_CACHED_REDUCE_TRACE",SOURCE_ACTUAL_CACHED_REDUCE_TRACE;
 "SOURCE_ACTUAL_REDUCE_INPUT_FRAMES",SOURCE_ACTUAL_REDUCE_INPUT_FRAMES;
 "SOURCE_ACTUAL_CACHED_REDUCE_SIMULATION",SOURCE_ACTUAL_CACHED_REDUCE_SIMULATION;
 "SOURCE_ACTUAL_OPAQUE_COMMON_FUEL",SOURCE_ACTUAL_OPAQUE_COMMON_FUEL;
 "SOURCE_ACTUAL_CACHED_NATIVE_OPAQUE_SIMULATION",SOURCE_ACTUAL_CACHED_NATIVE_OPAQUE_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED REDUCE PIN VERIFIED] %s\n%!" name)source_actual_cached_reduce_pin_theorems;;
