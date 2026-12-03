(* Indexed div/mod guards and the stateful type-pin loop. A failed
   Boolean comparison retains the cache and stops this attempt; it does
   not become an exception or skip a comparison before it. *)
open Con_leche;;
open Source_actual_cached_knot;;
open Source_actual_cached_nat_equations;;
open Source_cached_calls;;
open Source_cached_control;;
open Source_cached_comparison_lists;;
open Source_cached_resolution_walk;;
open Source_cached_invariant;;
open Source_indexed_env;;
open Source_fuel_run_composition;;
open Source_nat_wf_pins;;
open Source_nat_wf_checks;;
open Source_nat_pins;;
open Source_constants;;
open Source_value_scope;;
open Source_syntax;;
open Source_defeq_body;;
open Source_declaration_checks;;
open Source_inference;;
open Source_lambda;;
let SOURCE_INDEXED_TYPE_PIN_STORED = new_definition
 `source_indexedTypePinStored fe n=match source_indexedFind fe n with
   SOME ci -> cv_type(toConstantVal ci) | NONE -> ESort LZero`;;
let SOURCE_INDEXED_WF_ENV_GUARD = new_definition
 `source_indexedDivModEnvGuard fe c <=>
   source_indexedNatOpGuard fe c /\ ALL(source_indexedNatOpStoredOk fe)(source_natOpDeps c) /\
   source_indexedFind fe eqName=SOME eqCI /\
   source_optGuard(\ci.cv_type(toConstantVal ci)=EConst source_boolName [])(source_indexedFind fe source_boolTrueName) /\
   source_optGuard(\ci.cv_type(toConstantVal ci)=EConst source_boolName [])(source_indexedFind fe source_boolFalseName)`;;
let SOURCE_INDEXED_WF_CERT_GUARD = new_definition
 `source_indexedDivModCertGuard fe c value hyps eqE proof <=>
   let p=source_substConstAll c value proof in
   source_bvarBound p=0 /\ ~source_hasFvar p /\ source_exprParams [] p /\ source_indexedConstsResolve fe p /\
   ALL(source_indexedConstsResolve fe)(MAP(source_substConst0 c value)hyps) /\
   source_indexedConstsResolve fe(source_substConst0 c value eqE)`;;
let SOURCE_INDEXED_WF_PIN_GUARD = new_definition
 `source_indexedDivModPinGuard ps fe c <=>
   source_bvarBound(source_divModDeclPin ps c)=0 /\ ~source_hasFvar(source_divModDeclPin ps c) /\
   source_exprParams [](source_divModDeclPin ps c) /\ source_indexedConstsResolve fe(source_divModDeclPin ps c) /\
   ALL(\p.~(source_indexedFind fe(FST p)=NONE) /\ ~source_hasFvar(source_indexedTypePinStored fe(FST p)) /\
    source_bvarBound(SND p)=0 /\ ~source_hasFvar(SND p) /\ source_indexedConstsResolve fe(SND p))
    (source_divModTypePins ps c)`;;
let SOURCE_INDEXED_WF_CERTS_GUARD = new_definition
 `source_indexedDivModCertsGuard ps fe c value <=>
   ALL(\p.source_indexedDivModCertGuard fe c value(FST(FST p))(SND(FST p))(SND p))
    (source_wfZip(source_divModCertStmts c)(source_divModCertProofs ps c))`;;
let SOURCE_INDEXED_WF_GUARDS = prove
 (`!fe env.(!name.source_indexedFind fe name=Env_find env name) ==>
   (!n.source_indexedTypePinStored fe n=source_typePinStored env n) /\
   (!c.source_indexedDivModEnvGuard fe c=source_divModEnvGuard env c) /\
   (!c value hyps eqE proof.source_indexedDivModCertGuard fe c value hyps eqE proof=
     source_divModCertGuard env c value hyps eqE proof) /\
   (!ps c.source_indexedDivModPinGuard ps fe c=source_divModPinGuard ps env c) /\
   (!ps c value.source_indexedDivModCertsGuard ps fe c value=source_divModCertsGuard ps env c value)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_INDEXED_TYPE_PIN_STORED;SOURCE_TYPE_PIN_STORED;
    SOURCE_INDEXED_WF_ENV_GUARD;SOURCE_WF_ENV_GUARD;SOURCE_INDEXED_NAT_CERTIFICATE_GUARDS;
    SOURCE_INDEXED_WF_CERT_GUARD;SOURCE_WF_CERT_GUARD;SOURCE_INDEXED_CONSTS_RESOLVE_EQ;
    SOURCE_INDEXED_WF_PIN_GUARD;SOURCE_WF_PIN_GUARD;
    SOURCE_INDEXED_WF_CERTS_GUARD;SOURCE_WF_CERTS_GUARD;GSYM ALL_MEM]);;
let SOURCE_INDEXED_TYPE_PIN_FRAME = prove
 (`!fe env n.source_envScoped env /\ (!name.source_indexedFind fe name=Env_find env name) ==>
   source_frame 0(source_indexedTypePinStored fe n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_INDEXED_TYPE_PIN_STORED] THEN
  STRUCT_CASES_TAC(ISPEC `Env_find env n`(cases "option")) THENL
   [REWRITE_TAC[SOURCE_FRAME;SOURCE_WSCOPED;SOURCE_BVARBOUND;SOURCE_LEAVES_BOUNDED;SOURCE_FVARLEAVES;MEM];
    ASM_MESON_TAC[SOURCE_ENV_SCOPED;SOURCE_CONSTANT_SCOPED;SOURCE_CLOSED_WITH_PARAMS;SOURCE_CLOSED_FRAME]]);;
let SOURCE_INDEXED_WF_PIN_FRAMES = prove
 (`!ps fe c.source_indexedDivModPinGuard ps fe c ==>
   source_frame 0(source_divModDeclPin ps c) /\
   ALL(\p.source_frame 0(SND p))(source_divModTypePins ps c)`,
  REWRITE_TAC[SOURCE_INDEXED_WF_PIN_GUARD;GSYM ALL_MEM;SOURCE_HAS_FVAR] THEN
  MESON_TAC[SOURCE_CLOSED_FRAME]);;
let SOURCE_ACTUAL_CACHED_TYPE_PINS = new_recursive_definition list_RECURSION
 `(!fuel mode fe.source_actualCachedTypePins [] fuel mode fe=source_cachedPure T) /\
  (!p rest fuel mode fe.source_actualCachedTypePins(CONS p rest)fuel mode fe=
   source_cachedBind(source_cachedCallDefeq(source_actualCachedKnot fuel mode fe)0
    (source_indexedTypePinStored fe(FST p))(SND p))(\ok.
    if ok then source_actualCachedTypePins rest fuel mode fe else source_cachedPure F))`;;
let SOURCE_ORIGINAL_TYPE_PINS_MONOTONE = prove
 (`!ps mode env.source_fuelMonotone(\fuel.source_checkTypePins(source_pureKnot mode fuel)env ps)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_WF_CHECK_TYPES;SOURCE_FUEL_MONOTONE_PURE];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_WF_CHECK_TYPES] THEN MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  CONJ_TAC THENL [MESON_TAC[SOURCE_KNOT_BINARY_FAMILY_MONOTONE];ALL_TAC] THEN
  X_GEN_TAC `ok:bool` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_FUEL_MONOTONE_PURE]);;
let SOURCE_ACTUAL_CACHED_TYPE_PINS_SIMULATION = prove
 (`!ps fuel mode env fe st value next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   ALL(\p.source_frame 0(SND p))ps /\ source_cachedOK mode env st /\
   source_actualCachedTypePins ps fuel mode fe st=INR(value,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\originalFuel.source_checkTypePins(source_pureKnot mode originalFuel)env ps)value`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_TYPE_PINS;SOURCE_CACHED_PURE_RUN;SOURCE_WF_CHECK_TYPES;
      SOURCE_FUEL_RUNS_PURE] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;SOURCE_ACTUAL_CACHED_TYPE_PINS;SOURCE_CACHED_BIND_RUN] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `?ok middle.
   source_cachedCallDefeq(source_actualCachedKnot fuel mode fe)0
    (source_indexedTypePinStored fe(FST h))(SND h)st=INR(ok,middle) /\
   (if ok then source_actualCachedTypePins t fuel mode fe else source_cachedPure F)middle=INR(value,next)`
   (X_CHOOSE_THEN `ok:bool`(X_CHOOSE_THEN `middle:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame 0(source_indexedTypePinStored fe(FST h)) /\
   source_indexedTypePinStored fe(FST h)=source_typePinStored env(FST h)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_INDEXED_TYPE_PIN_FRAME;SOURCE_INDEXED_WF_GUARDS];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env middle /\
   source_fuelRuns(\originalFuel.source_call_defeq(source_pureKnot mode originalFuel)env 0
    (source_typePinStored env(FST h))(SND h))ok` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_KNOT_SIMULATION;SOURCE_CACHED_DEFEQ_RUN_LOCAL];ALL_TAC] THEN
  ASM_CASES_TAC `ok:bool` THENL
   [SUBGOAL_THEN `source_actualCachedTypePins t fuel mode fe middle=INR(value,next)`
     ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    SUBGOAL_THEN `source_cachedOK mode env next /\
     source_fuelRuns(\originalFuel.source_checkTypePins(source_pureKnot mode originalFuel)env t)value`
     STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `?originalFuel.
     source_call_defeq(source_pureKnot mode originalFuel)env 0(source_typePinStored env(FST h))(SND h)=INR T /\
     source_checkTypePins(source_pureKnot mode originalFuel)env t=INR value` MP_TAC THENL
     [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
      ASM_MESON_TAC[SOURCE_KNOT_BINARY_FAMILY_MONOTONE;SOURCE_ORIGINAL_TYPE_PINS_MONOTONE];
      REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_WF_CHECK_TYPES;SOURCE_BIND_SUCCESS] THEN MESON_TAC[]];
    SUBGOAL_THEN `value=F /\ next=middle` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_CACHED_PURE_RUN];ALL_TAC] THEN
    ASM_REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_WF_CHECK_TYPES;SOURCE_BIND_SUCCESS] THEN
    ASM_MESON_TAC[SOURCE_FUEL_RUNS]]);;
let SOURCE_ACTUAL_CACHED_GUARDED_TYPE_PINS = prove
 (`!ps c fuel mode env fe st value next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_indexedDivModPinGuard ps fe c /\ source_cachedOK mode env st /\
   source_actualCachedTypePins(source_divModTypePins ps c)fuel mode fe st=INR(value,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\originalFuel.source_checkTypePins(source_pureKnot mode originalFuel)env
    (source_divModTypePins ps c))value`,
  MESON_TAC[SOURCE_ACTUAL_CACHED_TYPE_PINS_SIMULATION;SOURCE_INDEXED_WF_PIN_FRAMES]);;
let source_actual_cached_wf_types_theorems=[
 "SOURCE_INDEXED_WF_GUARDS",SOURCE_INDEXED_WF_GUARDS;
 "SOURCE_INDEXED_TYPE_PIN_FRAME",SOURCE_INDEXED_TYPE_PIN_FRAME;
 "SOURCE_INDEXED_WF_PIN_FRAMES",SOURCE_INDEXED_WF_PIN_FRAMES;
 "SOURCE_ORIGINAL_TYPE_PINS_MONOTONE",SOURCE_ORIGINAL_TYPE_PINS_MONOTONE;
 "SOURCE_ACTUAL_CACHED_TYPE_PINS_SIMULATION",SOURCE_ACTUAL_CACHED_TYPE_PINS_SIMULATION;
 "SOURCE_ACTUAL_CACHED_GUARDED_TYPE_PINS",SOURCE_ACTUAL_CACHED_GUARDED_TYPE_PINS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED WF TYPES VERIFIED] %s\n%!" name)source_actual_cached_wf_types_theorems;;
