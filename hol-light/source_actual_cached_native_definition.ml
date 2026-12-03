(* The ordinary native-definition arm: check the header and value before
   insertion, read the proposed record through the actual overlay, run
   structural then WF certification, and push only after both succeed. *)
open Con_leche;;
open Source_actual_cached_knot;;
open Source_actual_cached_decl_common;;
open Source_actual_cached_nat_equations;;
open Source_actual_cached_wf_variants;;
open Source_actual_cached_reduce_pin;;
open Source_cached_calls;;
open Source_cached_invariant;;
open Source_cached_memo_lanes;;
open Source_indexed_env;;
open Source_indexed_lookup_v2;;
open Source_fueled_scopes;;
open Source_fuel_run_composition;;
open Source_knot_fuel_monotone;;
open Source_table_records;;
open Source_table_flatten;;
open Source_full_dispatch;;
open Source_declaration_checks;;
open Source_trust_stage;;
open Source_nat_pins;;
open Source_nat_structural;;
open Source_nat_definition_stage;;
open Source_nat_wf_checks;;
open Source_inference;;
open Source_lambda;;
let SOURCE_ORIGINAL_STORED_WF_PIN_MONOTONE = prove
 (`!mode pins env env2 c cv value hint.
   Env_find env2 c=SOME(CIDefn cv value hint) ==>
   source_fuelMonotone(\fuel.source_checkDivModPin(source_pureKnot mode fuel)pins env env2 c)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_WF_CHECK_PIN] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_ORIGINAL_WF_PIN_LOOP_MONOTONE;
   SOURCE_FAIL;SOURCE_FUEL_MONOTONE_THROW]);;
let SOURCE_ACTUAL_NATIVE_DEFN_COMMON_FUEL = prove
 (`!f1 f2 f3 f4 mode pins env env2 cv value hint.
   Env_find env2(cv_name cv)=SOME(CIDefn cv value hint) /\
   source_checkConstantVal(source_pureKnot mode f1)env cv=INR T /\
   source_checkValue(source_pureKnot mode f2)env cv value=INR T /\
   source_checkStructural(source_pureKnot mode f3)env env2(cv_name cv)=INR T /\
   (if MEM(cv_name cv)source_natWfNames then
     source_checkDivModPin(source_pureKnot mode f4)pins env env2(cv_name cv) else INR T)=INR T ==>
   ?fuel.source_checkConstantVal(source_pureKnot mode fuel)env cv=INR T /\
    source_checkValue(source_pureKnot mode fuel)env cv value=INR T /\
    source_checkStructural(source_pureKnot mode fuel)env env2(cv_name cv)=INR T /\
    (if MEM(cv_name cv)source_natWfNames then
      source_checkDivModPin(source_pureKnot mode fuel)pins env env2(cv_name cv) else INR T)=INR T`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `f1+f2+f3+f4:num` THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_CHECK_CONSTANT_RUN] THEN
    ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_RUN;
     REWRITE_RULE[SOURCE_CACHED_UNARY_PURE](SPEC `SourceMemoInfer` SOURCE_KNOT_UNARY_FUEL_MONO);
     SOURCE_KNOT_ENSURE_SORT_FUEL_MONO;ARITH_RULE `f1<=f1+f2+f3+f4`];
    REWRITE_TAC[SOURCE_CHECK_VALUE_RUN] THEN
    ASM_MESON_TAC[SOURCE_CHECK_VALUE_RUN;
     REWRITE_RULE[SOURCE_CACHED_UNARY_PURE](SPEC `SourceMemoInfer` SOURCE_KNOT_UNARY_FUEL_MONO);
     SOURCE_KNOT_BINARY_FUEL_MONO;ARITH_RULE `f2<=f1+f2+f3+f4`];
    REWRITE_TAC[SOURCE_STRUCTURAL_RUN;GSYM ALL_MEM] THEN
    ASM_MESON_TAC[SOURCE_STRUCTURAL_RUN;GSYM ALL_MEM;SOURCE_KNOT_BINARY_FUEL_MONO;
     ARITH_RULE `f3<=f1+f2+f3+f4`];
    ASM_CASES_TAC `MEM(cv_name cv)source_natWfNames` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_ORIGINAL_STORED_WF_PIN_MONOTONE;SOURCE_FUEL_MONOTONE;
     ARITH_RULE `f4<=f1+f2+f3+f4`]]);;
let SOURCE_ACTUAL_CACHED_CHECK_NATIVE_DEFN = new_definition
 `source_actualCachedCheckNativeDefn fuel mode exclusive key pins fe cv value hint=
   source_cachedBind(source_actualCachedCheckConstant fuel mode exclusive key fe cv)(\unused.
   if MEM(cv_name cv)source_natOpNames \/ MEM(cv_name cv)source_natWfNames then
    source_cachedBind(source_actualCachedCheckDefnCI fuel mode exclusive key fe cv value hint)(\ci.
    source_cachedBind(source_actualCachedStructuralNat fuel mode fe
      (source_indexedOverlayWith fe[ci])(cv_name cv))(\unused.
    source_cachedBind(if MEM(cv_name cv)source_natWfNames then
      source_actualCachedWfPin fuel mode pins fe(source_indexedOverlayWith fe[ci])(cv_name cv)
      else source_cachedPure T)(\unused.source_cachedPure(source_indexedPush fe ci))))
   else source_cachedThrow(MK_source_error SourceInternal SourceNativeNatUnsupported))`;;
let SOURCE_ACTUAL_CACHED_NATIVE_DEFN_SIMULATION = prove
 (`!fuel mode exclusive key pins before cv value hint st out next.
   source_fueledPrefixShape before /\ source_cachedOK mode(source_flattenEnv before)st /\
   source_actualCachedCheckNativeDefn fuel mode exclusive key pins(source_indexedMake before)
    cv value hint st=INR(out,next) ==>
   out=source_indexedMake(source_fullAddConst(CIDefn cv value hint)before) /\
   source_cachedOK mode(source_flattenEnv before)next /\ source_cachedResidue next /\
   ?originalFuel.source_checkFullDecl(source_pureKnot mode originalFuel)pins before(DeclDefn cv value hint)=
    INR(source_fullAddConst(CIDefn cv value hint)before)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_CHECK_NATIVE_DEFN;SOURCE_CACHED_BIND_RUN] THEN
  ASM_CASES_TAC `MEM(cv_name cv)source_natOpNames \/ MEM(cv_name cv)source_natWfNames` THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_THROW_NO_RUN;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `?header s1 ci s2 structural s3 wf.
   source_actualCachedCheckConstant fuel mode exclusive key(source_indexedMake before)cv st=INR(header,s1) /\
   source_actualCachedCheckDefnCI fuel mode exclusive key(source_indexedMake before)cv value hint s1=INR(ci,s2) /\
   source_actualCachedStructuralNat fuel mode(source_indexedMake before)
    (source_indexedOverlayWith(source_indexedMake before)[ci])(cv_name cv)s2=INR(structural,s3) /\
   (if MEM(cv_name cv)source_natWfNames then
     source_actualCachedWfPin fuel mode pins(source_indexedMake before)
      (source_indexedOverlayWith(source_indexedMake before)[ci])(cv_name cv)
     else source_cachedPure T)s3=INR(wf,next) /\
   out=source_indexedPush(source_indexedMake before)ci`
   (X_CHOOSE_THEN `header:bool`(X_CHOOSE_THEN `s1:source_cached_state`
    (X_CHOOSE_THEN `ci:constant_info`(X_CHOOSE_THEN `s2:source_cached_state`
     (X_CHOOSE_THEN `structural:bool`(X_CHOOSE_THEN `s3:source_cached_state`
      (X_CHOOSE_THEN `wf:bool` STRIP_ASSUME_TAC))))))) THENL [ASM_MESON_TAC[];ALL_TAC] THEN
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
  SUBGOAL_THEN `ci=CIDefn cv value hint /\ source_cachedOK mode(source_flattenEnv before)s2 /\
   source_frame 0 value /\ source_fuelRuns
    (\f.source_checkValue(source_pureKnot mode f)(source_flattenEnv before)cv value)T`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_DEFN_CI_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `(!name.source_indexedFind(source_indexedOverlayWith(source_indexedMake before)[ci])name=
     Env_find(source_flattenEnv(source_fullAddConst(CIDefn cv value hint)before))name) /\
   source_indexedFind(source_indexedOverlayWith(source_indexedMake before)[ci])(cv_name cv)=
    SOME(CIDefn cv value hint) /\
   Env_find(source_flattenEnv(source_fullAddConst(CIDefn cv value hint)before))(cv_name cv)=
    SOME(CIDefn cv value hint)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_INDEXED_ONE_OVERLAY_FIND;SOURCE_FLATTEN_ADD_CONST;
     ENV_FIND;env_consts;find_const;toConstantVal];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode(source_flattenEnv before)s3 /\ source_fuelRuns
   (\f.source_checkStructural(source_pureKnot mode f)(source_flattenEnv before)
     (source_flattenEnv(source_fullAddConst(CIDefn cv value hint)before))(cv_name cv))T`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_STRUCTURAL_NAT_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode(source_flattenEnv before)next /\ source_fuelRuns
   (\f.if MEM(cv_name cv)source_natWfNames then
     source_checkDivModPin(source_pureKnot mode f)pins(source_flattenEnv before)
      (source_flattenEnv(source_fullAddConst(CIDefn cv value hint)before))(cv_name cv) else INR T)T`
   STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `MEM(cv_name cv)source_natWfNames` THENL
     [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_WF_PIN_SIMULATION];
      ASM_REWRITE_TAC[SOURCE_FUEL_RUNS_PURE] THEN ASM_MESON_TAC[SOURCE_CACHED_PURE_RUN]];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_INDEXED_PUSH_MAKE] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_OK_RESIDUE];ALL_TAC] THEN
  SUBGOAL_THEN `?f.
   source_checkConstantVal(source_pureKnot mode f)(source_flattenEnv before)cv=INR T /\
   source_checkValue(source_pureKnot mode f)(source_flattenEnv before)cv value=INR T /\
   source_checkStructural(source_pureKnot mode f)(source_flattenEnv before)
    (source_flattenEnv(source_fullAddConst(CIDefn cv value hint)before))(cv_name cv)=INR T /\
   (if MEM(cv_name cv)source_natWfNames then
     source_checkDivModPin(source_pureKnot mode f)pins(source_flattenEnv before)
      (source_flattenEnv(source_fullAddConst(CIDefn cv value hint)before))(cv_name cv) else INR T)=INR T`
   (X_CHOOSE_TAC `f:num`) THENL
   [ASM_MESON_TAC[SOURCE_FUEL_RUNS;SOURCE_ACTUAL_NATIVE_DEFN_COMMON_FUEL];ALL_TAC] THEN
  EXISTS_TAC `f:num` THEN
  ASM_REWRITE_TAC[SOURCE_CHECK_FULL_DECL;SOURCE_CHECK_DEFN_NATIVE;SOURCE_CHECK_DEFN_STRUCTURAL;
    SOURCE_CHECK_DEFN_VALUE;SOURCE_FULL_LIFT;SOURCE_BIND_INR;
    GSYM SOURCE_FLATTEN_ADD_CONST;SOURCE_FULL_SET_CONSTS;SOURCE_FLATTEN_ENV;
    env_consts;SOURCE_FULL_ADD_CONST;SOURCE_FULL_CONSTS;SOURCE_FULL_TABLES]);;
let source_actual_cached_native_definition_theorems=[
 "SOURCE_ORIGINAL_STORED_WF_PIN_MONOTONE",SOURCE_ORIGINAL_STORED_WF_PIN_MONOTONE;
 "SOURCE_ACTUAL_NATIVE_DEFN_COMMON_FUEL",SOURCE_ACTUAL_NATIVE_DEFN_COMMON_FUEL;
 "SOURCE_ACTUAL_CACHED_NATIVE_DEFN_SIMULATION",SOURCE_ACTUAL_CACHED_NATIVE_DEFN_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED NATIVE DEFINITION VERIFIED] %s\n%!" name)source_actual_cached_native_definition_theorems;;
