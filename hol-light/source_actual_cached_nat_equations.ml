(* Native recurrence certification keeps its ordered false/true outcomes,
   actual intermediate caches, and the original pre-insertion core. *)
open Con_leche;;
open Source_actual_cached_knot;;
open Source_cached_calls;;
open Source_cached_control;;
open Source_cached_inference_operations;;
open Source_cached_comparison_lists;;
open Source_cached_invariant;;
open Source_cached_key_depth;;
open Source_indexed_env;;
open Source_indexed_literal_guards;;
open Source_fuel_run_composition;;
open Source_inference;;
open Source_lambda;;
open Source_native;;
open Source_nat_pins;;
open Source_nat_equations;;
open Source_nat_structural;;
open Source_nat_fragment;;
open Source_nat_substitution;;
open Source_declaration_checks;;
let SOURCE_ACTUAL_CACHED_NAT_EQUATIONS = new_recursive_definition list_RECURSION
 `(!fuel mode fe.source_actualCachedNatEquations [] fuel mode fe=source_cachedPure T) /\
  (!eq rest fuel mode fe.source_actualCachedNatEquations(CONS eq rest)fuel mode fe=
   source_cachedBind(source_cachedCallDefeq(source_actualCachedKnot fuel mode fe)2(FST eq)(SND eq))(\ok.
    if ok then source_actualCachedNatEquations rest fuel mode fe else source_cachedPure F))`;;
let SOURCE_ORIGINAL_NAT_EQUATIONS_MONOTONE = prove
 (`!eqs mode env.source_fuelMonotone(\fuel.source_certifyNatEqs(source_pureKnot mode fuel)env eqs)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CERTIFY_NAT_EQUATIONS;SOURCE_FUEL_MONOTONE_PURE];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CERTIFY_NAT_EQUATIONS] THEN MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  CONJ_TAC THENL [MESON_TAC[SOURCE_KNOT_BINARY_FAMILY_MONOTONE];ALL_TAC] THEN
  X_GEN_TAC `ok:bool` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_FUEL_MONOTONE_PURE]);;
let SOURCE_ACTUAL_CACHED_NAT_EQUATIONS_SIMULATION = prove
 (`!eqs fuel mode env fe st value next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   ALL(\eq.source_frame 2(FST eq) /\ source_frame 2(SND eq))eqs /\
   source_cachedOK mode env st /\ source_actualCachedNatEquations eqs fuel mode fe st=INR(value,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\originalFuel.source_certifyNatEqs(source_pureKnot mode originalFuel)env eqs)value`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_NAT_EQUATIONS;SOURCE_CACHED_PURE_RUN;SOURCE_CERTIFY_NAT_EQUATIONS;
      SOURCE_FUEL_RUNS_PURE] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;SOURCE_ACTUAL_CACHED_NAT_EQUATIONS;SOURCE_CACHED_BIND_RUN] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `?ok middle.
   source_cachedCallDefeq(source_actualCachedKnot fuel mode fe)2(FST h)(SND h)st=INR(ok,middle) /\
   (if ok then source_actualCachedNatEquations t fuel mode fe else source_cachedPure F)middle=INR(value,next)`
   (X_CHOOSE_THEN `ok:bool`(X_CHOOSE_THEN `middle:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env middle /\
   source_fuelRuns(\originalFuel.source_call_defeq(source_pureKnot mode originalFuel)env 2(FST h)(SND h))ok`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_KNOT_SIMULATION;SOURCE_CACHED_DEFEQ_RUN_LOCAL];ALL_TAC] THEN
  ASM_CASES_TAC `ok:bool` THENL
   [SUBGOAL_THEN `source_actualCachedNatEquations t fuel mode fe middle=INR(value,next)`
     ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    SUBGOAL_THEN `source_cachedOK mode env next /\
     source_fuelRuns(\originalFuel.source_certifyNatEqs(source_pureKnot mode originalFuel)env t)value`
     STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `?originalFuel.
     source_call_defeq(source_pureKnot mode originalFuel)env 2(FST h)(SND h)=INR T /\
     source_certifyNatEqs(source_pureKnot mode originalFuel)env t=INR value` MP_TAC THENL
     [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
      ASM_MESON_TAC[SOURCE_KNOT_BINARY_FAMILY_MONOTONE;SOURCE_ORIGINAL_NAT_EQUATIONS_MONOTONE];
      REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_CERTIFY_NAT_EQUATIONS;SOURCE_BIND_SUCCESS] THEN MESON_TAC[]];
    SUBGOAL_THEN `value=F /\ next=middle` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_CACHED_PURE_RUN];ALL_TAC] THEN
    ASM_REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_CERTIFY_NAT_EQUATIONS;SOURCE_BIND_SUCCESS] THEN
    ASM_MESON_TAC[SOURCE_FUEL_RUNS]]);;
let SOURCE_ACTUAL_NAT_SUBSTITUTED_FRAMES = prove
 (`!c value.source_frame 0 value ==>
   ALL(\eq.source_frame 2(FST eq) /\ source_frame 2(SND eq))(source_natSubstitutedEquations c value)`,
  REWRITE_TAC[SOURCE_NAT_SUBSTITUTED_EQUATIONS;ALL_MAP;o_DEF;FST;SND;GSYM ALL_MEM] THEN
  MESON_TAC[SOURCE_NAT_EQUATION_SHAPES;SOURCE_SUBST_CONST0_FRAME;
    SOURCE_CACHED_KEY_FRAME_MONO;ARITH_RULE `0<=2`]);;
let SOURCE_INDEXED_NAT_MONO_DEF = new_definition
 `source_indexedNatMonoDef fe n <=> match source_indexedFind fe n with
   SOME(CIDefn cv value hint) -> cv_lparams cv=[] | _ -> F`;;
let SOURCE_INDEXED_NAT_GROUND_PIN = new_definition
 `source_indexedNatGroundPin fe n ty <=> match source_indexedFind fe n with SOME ci ->
   cv_lparams(toConstantVal ci)=[] /\ cv_type(toConstantVal ci)=ty | NONE -> F`;;
let SOURCE_INDEXED_NAT_OP_GUARD = new_definition
 `source_indexedNatOpGuard fe c <=> source_indexedNatSupported fe /\
   ALL(source_indexedNatMonoDef fe)(source_natOpDeps c) /\
   (if c=source_natBeqName \/ c=source_natBleName \/ MEM c source_natWfNames then
    source_indexedNatGroundPin fe source_boolTrueName(EConst source_boolName []) /\
    source_indexedNatGroundPin fe source_boolFalseName(EConst source_boolName []) else T)`;;
let SOURCE_INDEXED_NAT_OP_COD = new_definition
 `source_indexedNatOpCod fe c e <=> if c=source_natBeqName \/ c=source_natBleName then
   e=EConst source_boolName [] /\ source_indexedNatGroundPin fe source_boolName(ESort(LSucc LZero))
   else e=EConst natName []`;;
let SOURCE_INDEXED_NAT_OP_TYPE_PIN = new_definition
 `source_indexedNatOpTyPinned fe c ty <=> if c=source_natPredName then
   (match ty with EForall dom body -> dom=EConst natName [] /\ source_indexedNatOpCod fe c body | _ -> F)
   else(match ty with EForall dom(EForall dom2 body) -> dom=EConst natName [] /\
    dom2=EConst natName [] /\ source_indexedNatOpCod fe c body | _ -> F)`;;
let SOURCE_INDEXED_NAT_OP_STORED_OK = new_definition
 `source_indexedNatOpStoredOk fe c <=> match source_indexedFind fe c with
   SOME(CIDefn cv value hint) -> cv_lparams cv=[] /\ source_indexedNatOpTyPinned fe c(cv_type cv) | _ -> F`;;
let SOURCE_INDEXED_NAT_CERTIFICATE_GUARDS = prove
 (`!fe env.(!name.source_indexedFind fe name=Env_find env name) ==>
   (!n.source_indexedNatMonoDef fe n=source_natMonoDef env n) /\
   (!n ty.source_indexedNatGroundPin fe n ty=source_natGroundPin env n ty) /\
   (!c.source_indexedNatOpGuard fe c=source_natOpGuard env c) /\
   (!c e.source_indexedNatOpCod fe c e=source_natOpCod env c e) /\
   (!c ty.source_indexedNatOpTyPinned fe c ty=source_natOpTyPinned env c ty) /\
   (!c.source_indexedNatOpStoredOk fe c=source_natOpStoredOk env c)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_INDEXED_NAT_MONO_DEF;SOURCE_NAT_MONO_DEF;
    SOURCE_INDEXED_NAT_GROUND_PIN;SOURCE_NAT_GROUND_PIN;
    SOURCE_INDEXED_NAT_OP_GUARD;SOURCE_NAT_OP_GUARD;SOURCE_INDEXED_NAT_SUPPORTED_EQ;
    SOURCE_INDEXED_NAT_OP_COD;SOURCE_NAT_OP_COD;
    SOURCE_INDEXED_NAT_OP_TYPE_PIN;SOURCE_NAT_OP_TYPE_PIN;
    SOURCE_INDEXED_NAT_OP_STORED_OK;SOURCE_NAT_OP_STORED_OK]);;
let SOURCE_ACTUAL_CACHED_STRUCTURAL_NAT = new_definition
 `source_actualCachedStructuralNat fuel mode fe fe2 c=
   if MEM c source_natOpNames then
    source_cachedBind(source_cachedRequire(source_indexedNatOpGuard fe2 c /\
     ALL(source_indexedNatOpStoredOk fe2)(source_natOpDeps c))SourceUnsupported SourceNativeNatUnsupported)(\unused.
    match source_indexedFind fe2 c with SOME(CIDefn cv value hint) ->
     source_cachedBind(source_actualCachedNatEquations(source_natSubstitutedEquations c value)fuel mode fe)(\ok.
      source_cachedRequire ok SourceUnsupported SourceNativeNatUnsupported)
    | _ -> source_cachedThrow(MK_source_error SourceInternal SourceNativeNatUnsupported))
   else source_cachedPure T`;;
let SOURCE_ACTUAL_CACHED_STRUCTURAL_NAT_SIMULATION = prove
 (`!fuel mode env env2 fe fe2 c cv value hint st unit next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   (!name.source_indexedFind fe2 name=Env_find env2 name) /\
   source_indexedFind fe2 c=SOME(CIDefn cv value hint) /\ source_frame 0 value /\
   source_cachedOK mode env st /\
   source_actualCachedStructuralNat fuel mode fe fe2 c st=INR(unit,next) ==>
   unit=T /\ source_cachedOK mode env next /\
   source_fuelRuns(\originalFuel.source_checkStructural(source_pureKnot mode originalFuel)env env2 c)T`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_STRUCTURAL_NAT] THEN
  ASM_CASES_TAC `MEM c source_natOpNames` THENL
   [ASM_REWRITE_TAC[SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_REQUIRE_RUN] THEN STRIP_TAC THEN
    SUBGOAL_THEN `unit=T /\ source_indexedNatOpGuard fe2 c /\
     ALL(source_indexedNatOpStoredOk fe2)(source_natOpDeps c) /\
     source_actualCachedNatEquations(source_natSubstitutedEquations c value)fuel mode fe st=INR(T,next)`
     STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_REQUIRE_RUN];ALL_TAC] THEN
    SUBGOAL_THEN `source_cachedOK mode env next /\
     source_fuelRuns(\originalFuel.source_certifyNatEqs(source_pureKnot mode originalFuel)env
       (source_natSubstitutedEquations c value))T` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_NAT_EQUATIONS_SIMULATION;SOURCE_ACTUAL_NAT_SUBSTITUTED_FRAMES];ALL_TAC] THEN
    SUBGOAL_THEN `source_natOpGuard env2 c /\ ALL(source_natOpStoredOk env2)(source_natOpDeps c) /\
     Env_find env2 c=SOME(CIDefn cv value hint)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_INDEXED_NAT_CERTIFICATE_GUARDS;GSYM ALL_MEM];ALL_TAC] THEN
    ASM_REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_CHECK_STRUCTURAL;SOURCE_GUARD;SOURCE_BIND_INR] THEN
    ASM_MESON_TAC[SOURCE_FUEL_RUNS;SOURCE_BIND_INR;SOURCE_GUARD];
    ASM_REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_CHECK_STRUCTURAL;SOURCE_FUEL_RUNS_PURE] THEN MESON_TAC[]]);;
let source_actual_cached_nat_equations_theorems=[
 "SOURCE_ORIGINAL_NAT_EQUATIONS_MONOTONE",SOURCE_ORIGINAL_NAT_EQUATIONS_MONOTONE;
 "SOURCE_ACTUAL_CACHED_NAT_EQUATIONS_SIMULATION",SOURCE_ACTUAL_CACHED_NAT_EQUATIONS_SIMULATION;
 "SOURCE_ACTUAL_NAT_SUBSTITUTED_FRAMES",SOURCE_ACTUAL_NAT_SUBSTITUTED_FRAMES;
 "SOURCE_INDEXED_NAT_CERTIFICATE_GUARDS",SOURCE_INDEXED_NAT_CERTIFICATE_GUARDS;
 "SOURCE_ACTUAL_CACHED_STRUCTURAL_NAT_SIMULATION",SOURCE_ACTUAL_CACHED_STRUCTURAL_NAT_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED NAT EQUATIONS VERIFIED] %s\n%!" name)source_actual_cached_nat_equations_theorems;;
