(* Actual CoreC.whnfAppI. The induction retains an original head call
   producing the current value, so it never assumes core idempotence.
   Continuation correctness is a local proof predicate, consumed by the
   finite core-loop induction, and is absent from operational branches. *)
open Con_leche;;
open Source_inference;;
open Source_syntax;;
open Source_io;;
open Source_frame;;
open Source_nat_reduction;;
open Source_list_inst;;
open Source_bulk_instantiation;;
open Source_whnf_core;;
open Source_major;;
open Source_cached_calls;;
open Source_cached_memo_lanes;;
open Source_cached_effect_simulation;;
open Source_cached_beta_peel;;
open Source_cached_iota_run;;
open Source_beta_chained_normalization;;
open Source_fuel_run_composition;;
open Source_success_refinement;;
open Source_knot_fuel_monotone;;
open Source_refinement_major;;
let SOURCE_CACHED_STEP_FRAME = new_definition
 `source_cachedStepFrame d step <=> match step with
   SourceCachedWhnfDone v->source_frame d v | SourceCachedWhnfContinue e->source_frame d e`;;
let SOURCE_ORIGINAL_CORE_STEP_RESULT = new_definition
 `source_originalCoreStepResult mode env cheap d before step <=> match step with
   SourceCachedWhnfDone v->source_fuelRuns
    (\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d before)v
  | SourceCachedWhnfContinue after-> !value.
    source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d after)value ==>
    source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d before)value`;;
let SOURCE_CACHED_WHNF_APP = new_recursive_definition list_RECURSION
 `(!mode r fe d v.source_cachedWhnfApp [] mode r fe d v=source_cachedPure(SourceCachedWhnfDone v)) /\
  (!a rest mode r fe d v.source_cachedWhnfApp(CONS a rest)mode r fe d v=match v with
   ELam ty body->source_cachedBetaPeel rest body[a] | _->
    source_cachedBind(if source_cachedIotaArityOk fe(EApp v a) then source_cachedRunIota mode r fe d(EApp v a)
     else source_cachedPure NONE)(\step.match step with
      SOME reduct->source_cachedPure(SourceCachedWhnfContinue(mkAppN reduct rest))
     | NONE->source_cachedWhnfApp rest mode r fe d(EApp v a)))`;;
let SOURCE_CACHED_WHNF_APP_UNGUARDED = prove
 (`!a rest mode r fe d v.~(?ty body.v=ELam ty body) ==>
   source_cachedWhnfApp(CONS a rest)mode r fe d v=
    source_cachedBind(source_cachedRunIota mode r fe d(EApp v a))(\step.match step with
     SOME reduct->source_cachedPure(SourceCachedWhnfContinue(mkAppN reduct rest))
    | NONE->source_cachedWhnfApp rest mode r fe d(EApp v a))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN STRUCT_CASES_TAC(ISPEC `v:kexpr`(cases "kexpr")) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_WHNF_APP] THEN ASM_MESON_TAC[SOURCE_CACHED_IOTA_ARITY_DECLINE]);;
let SOURCE_KNOT_RUN_IOTA_MONOTONE = prove
 (`!mode env d e.source_fuelMonotone(\fuel.source_runIota mode(source_pureKnot mode fuel)env d e)`,
  REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN
  MESON_TAC[SOURCE_RUN_IOTA_REFINES;SOURCE_KNOT_FUEL_REFINES;SOURCE_RESULT_REFINES]);;
let SOURCE_CORE_LAM_PREFIX_EXPANSION = prove
 (`!mode env cheap d before ty body a.
   source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d before)(ELam ty body) ==>
   !value.source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d(source_inst1 a 0 body))value ==>
    source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d(EApp before a))value`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_CORE_APPLICATION_JOIN THEN EXISTS_TAC `ELam ty body` THEN
  ASM_REWRITE_TAC[SOURCE_WHNF_CORE_APP]);;
let SOURCE_CORE_IOTA_PREFIX_STUCK = prove
 (`!mode env cheap d before v a.
   ~(?ty body.v=ELam ty body) /\
   source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d before)v /\
   source_fuelRuns(\fuel.source_runIota mode(source_pureKnot mode fuel)env d(EApp v a))NONE ==>
   source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d(EApp before a))(EApp v a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_CORE_APPLICATION_JOIN THEN EXISTS_TAC `v:kexpr` THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `source_fuelRuns(\fuel.source_runIota mode(source_pureKnot mode fuel)env d(EApp v a))NONE` THEN
  REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN EXISTS_TAC `fuel:num` THEN
  STRUCT_CASES_TAC(ISPEC `v:kexpr`(cases "kexpr")) THEN
  ASM_REWRITE_TAC[SOURCE_WHNF_CORE_APP;SOURCE_BIND_INR] THEN ASM_MESON_TAC[]);;
let SOURCE_CORE_IOTA_PREFIX_EXPANSION = prove
 (`!mode env cheap d before v a reduct.
   ~(?ty body.v=ELam ty body) /\
   source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d before)v /\
   source_fuelRuns(\fuel.source_runIota mode(source_pureKnot mode fuel)env d(EApp v a))(SOME reduct) ==>
   !value.source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d reduct)value ==>
    source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d(EApp before a))value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_CORE_APPLICATION_JOIN THEN EXISTS_TAC `v:kexpr` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`\fuel.source_runIota mode(source_pureKnot mode fuel)env d(EApp v a)`;
    `\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d reduct`;
    `SOME reduct`;`value:kexpr`]SOURCE_FUEL_RUNS_COMMON) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_KNOT_RUN_IOTA_MONOTONE] THEN
    MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE];
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN EXISTS_TAC `fuel:num` THEN
    STRUCT_CASES_TAC(ISPEC `v:kexpr`(cases "kexpr")) THEN
    ASM_REWRITE_TAC[SOURCE_WHNF_CORE_APP;SOURCE_BIND_INR] THEN ASM_MESON_TAC[]]);;
let SOURCE_BETA_PEEL_TERM_FRAME = prove
 (`!args d term acc.source_frame d(source_instantiateList acc term 0) /\ ALL(source_frame d)args ==>
   source_frame d(source_betaPeelTerm args term acc)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_BETA_PEEL_TERM];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `?ty body.term=ELam ty body` THENL
   [UNDISCH_TAC `?ty body.term=ELam ty body` THEN
    DISCH_THEN(X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `body:kexpr` SUBST_ALL_TAC)) THEN
    ASM_REWRITE_TAC[SOURCE_BETA_PEEL_TERM] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[SOURCE_INSTANTIATE_LIST_CONS] THEN
    ASM_MESON_TAC[SOURCE_INSTANTIATE_LIST_LAM;SOURCE_FRAME_LAM;SOURCE_FRAME_INSTANTIATE;ALL;ONE];
    STRUCT_CASES_TAC(ISPEC `term:kexpr`(cases "kexpr")) THEN
    ASM_REWRITE_TAC[SOURCE_BETA_PEEL_TERM;SOURCE_FRAME_MKAPPN] THEN ASM_MESON_TAC[]]);;
let SOURCE_CACHED_WHNF_APP_SIMULATION = prove
 (`!args mode env fe r cheap d before v st step next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\
   source_frame d v /\ ALL(source_frame d)args /\
   source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d before)v /\
   source_cachedWhnfApp args mode r fe d v st=INR(step,next) ==>
   source_cachedOK mode env next /\ source_cachedStepFrame d step /\
   source_originalCoreStepResult mode env cheap d(mkAppN before args)step`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CACHED_WHNF_APP;SOURCE_CACHED_PURE_RUN;SOURCE_CACHED_STEP_FRAME;
     SOURCE_ORIGINAL_CORE_STEP_RESULT;mkAppN] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `?ty body.v=ELam ty body` THENL
   [UNDISCH_TAC `?ty body.v=ELam ty body` THEN
    DISCH_THEN(X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `body:kexpr` SUBST_ALL_TAC)) THEN
    SUBGOAL_THEN `step=SourceCachedWhnfContinue(source_betaPeelTerm t body[h]) /\ source_cachedOK mode env next`
     STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_CACHED_WHNF_APP;SOURCE_CACHED_BETA_PEEL_EXACT];ALL_TAC] THEN
    ASM_REWRITE_TAC[SOURCE_CACHED_STEP_FRAME;SOURCE_ORIGINAL_CORE_STEP_RESULT;mkAppN] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_BETA_PEEL_TERM_FRAME THEN REWRITE_TAC[SOURCE_INSTANTIATE_LIST_SINGLE] THEN
      ASM_MESON_TAC[SOURCE_FRAME_LAM;SOURCE_FRAME_INSTANTIATE;ALL];ALL_TAC] THEN
    X_GEN_TAC `out:kexpr` THEN DISCH_TAC THEN
    MATCH_MP_TAC SOURCE_CORE_SPINE_EXPANSION THEN EXISTS_TAC `source_inst1 h 0 body` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_CORE_LAM_PREFIX_EXPANSION];
      ASM_MESON_TAC[SOURCE_BETA_PEEL_ORIGINAL_CORE;SOURCE_INSTANTIATE_LIST_SINGLE]];ALL_TAC] THEN
  SUBGOAL_THEN `?reduced interim.source_cachedRunIota mode r fe d(EApp v h)st=INR(reduced,interim) /\
   (match reduced with SOME reduct->source_cachedPure(SourceCachedWhnfContinue(mkAppN reduct t))interim
    | NONE->source_cachedWhnfApp t mode r fe d(EApp v h)interim)=INR(step,next)`
   (X_CHOOSE_THEN `reduced:kexpr option`(X_CHOOSE_THEN `interim:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_CACHED_WHNF_APP_UNGUARDED;SOURCE_CACHED_BIND_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env interim /\ (!out.reduced=SOME out ==> source_frame d out) /\
   source_fuelRuns(\fuel.source_runIota mode(source_pureKnot mode fuel)env d(EApp v h))reduced`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_RUN_IOTA_SIMULATION;SOURCE_FRAME_APP;ALL];ALL_TAC] THEN
  DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `reduct:kexpr` ASSUME_TAC)
    (ISPEC `reduced:kexpr option`(cases "option")) THENL
   [SUBGOAL_THEN `source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d(EApp before h))(EApp v h)`
     ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CORE_IOTA_PREFIX_STUCK];ALL_TAC] THEN
    ASM_REWRITE_TAC[mkAppN] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[SOURCE_FRAME_APP;ALL];
    SUBGOAL_THEN `step=SourceCachedWhnfContinue(mkAppN reduct t) /\ next=interim` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_CACHED_PURE_RUN];ALL_TAC] THEN
    ASM_REWRITE_TAC[SOURCE_CACHED_STEP_FRAME;SOURCE_ORIGINAL_CORE_STEP_RESULT;SOURCE_FRAME_MKAPPN;mkAppN] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[ALL];ALL_TAC] THEN X_GEN_TAC `out:kexpr` THEN DISCH_TAC THEN
    MATCH_MP_TAC SOURCE_CORE_SPINE_EXPANSION THEN EXISTS_TAC `reduct:kexpr` THEN
    ASM_MESON_TAC[SOURCE_CORE_IOTA_PREFIX_EXPANSION]]);;
let source_cached_core_spine_theorems=[
 "SOURCE_CACHED_WHNF_APP_UNGUARDED",SOURCE_CACHED_WHNF_APP_UNGUARDED;
 "SOURCE_KNOT_RUN_IOTA_MONOTONE",SOURCE_KNOT_RUN_IOTA_MONOTONE;
 "SOURCE_CORE_LAM_PREFIX_EXPANSION",SOURCE_CORE_LAM_PREFIX_EXPANSION;
 "SOURCE_CORE_IOTA_PREFIX_STUCK",SOURCE_CORE_IOTA_PREFIX_STUCK;
 "SOURCE_CORE_IOTA_PREFIX_EXPANSION",SOURCE_CORE_IOTA_PREFIX_EXPANSION;
 "SOURCE_BETA_PEEL_TERM_FRAME",SOURCE_BETA_PEEL_TERM_FRAME;
 "SOURCE_CACHED_WHNF_APP_SIMULATION",SOURCE_CACHED_WHNF_APP_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED CORE SPINE VERIFIED] %s\n%!" name)source_cached_core_spine_theorems;;
