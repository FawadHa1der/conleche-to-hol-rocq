(* The real independent whnfCoreLoopI budget. Reduction is iteration;
   only the source head/scrutinee calls use the smaller recursive record.
   Its continuation contract is discharged by induction on this loop. *)
open Con_leche;;
open Source_inference;;
open Source_syntax;;
open Source_io;;
open Source_io_let;;
open Source_frame;;
open Source_nat_reduction;;
open Source_knot;;
open Source_whnf_core;;
open Source_whnf_loop;;
open Source_cached_calls;;
open Source_cached_effect_simulation;;
open Source_cached_memo_lanes;;
open Source_cached_memo_wrappers;;
open Source_cached_inference_operations;;
open Source_cached_beta_peel;;
open Source_cached_whnf_loop;;
open Source_cached_bulk_leaf_simulation;;
open Source_cached_bulk_step_joins;;
open Source_cached_core_spine;;
open Source_cached_projection_reduction;;
open Source_beta_chained_normalization;;
open Source_fuel_run_composition;;
open Source_success_refinement;;
open Source_knot_fuel_monotone;;
open Source_refinement_normalization;;
let SOURCE_CACHED_CORE_STEP = new_definition
 `source_cachedCoreStep mode r fe cheap d e=match e with
   EApp f a->source_cachedBind(source_cachedCallWhnfCore r cheap d(getAppFn e))
    (source_cachedWhnfApp(getAppArgs e)mode r fe d)
  | EProj sn i pe->source_cachedBind
    (if cheap then source_cachedCallWhnfCore r T d pe else source_cachedCallWhnf r d pe)(\c.
     source_cachedBind(source_cachedReduceProjection mode r fe d sn i c)(\answer.
      match answer with SOME reduct->source_cachedPure(SourceCachedWhnfContinue reduct)
       | NONE->source_cachedPure(SourceCachedWhnfDone e)))
  | ELet ty value body->source_cachedBind(source_cachedInstOne body value 0)
    (\reduct.source_cachedPure(SourceCachedWhnfContinue reduct))
  | EBVar i->source_cachedThrow(MK_source_error SourceUnsupported SourceCoreReductionUnsupported)
  | _->source_cachedPure(SourceCachedWhnfDone e)`;;
let SOURCE_CACHED_CORE_LOOP = new_recursive_definition num_RECURSION
 `(!mode r fe cheap d e.source_cachedCoreLoop 0 mode r fe cheap d e=
    source_cachedThrow(MK_source_error SourceInternal SourceCoreWhnfLoopFuel)) /\
  (!n mode r fe cheap d e.source_cachedCoreLoop(SUC n)mode r fe cheap d e=
    source_cachedBind(source_cachedCoreStep mode r fe cheap d e)(\step.match step with
     SourceCachedWhnfDone v->source_cachedPure v
    | SourceCachedWhnfContinue reduct->source_cachedCoreLoop n mode r fe cheap d reduct))`;;
let SOURCE_CACHED_CORE_BODY = new_definition
 `source_cachedCoreBody mode r fe cheap d e=source_cachedCoreLoop source_whnfCoreLoopFuel mode r fe cheap d e`;;
let SOURCE_KNOT_PROJECTION_PARTS_MONOTONE = prove
 (`(!mode env cheap d pe.source_fuelMonotone(\fuel.
    if cheap then source_call_whnfcore(source_pureKnot mode fuel)T env d pe
    else source_call_whnf(source_pureKnot mode fuel)env d pe)) /\
   (!mode env d sn i c.source_fuelMonotone
    (\fuel.source_reduceProjCore mode(source_pureKnot mode fuel)env d sn i c))`,
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN COND_CASES_TAC THEN
    ASM_MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE];
    REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN
    MESON_TAC[SOURCE_REDUCE_PROJ_CORE_REFINES;SOURCE_KNOT_FUEL_REFINES;SOURCE_RESULT_REFINES]]);;
let SOURCE_CORE_PROJECTION_MISS_FUEL = prove
 (`!mode env cheap d sn i pe c.
   source_fuelRuns(\fuel.if cheap then source_call_whnfcore(source_pureKnot mode fuel)T env d pe
    else source_call_whnf(source_pureKnot mode fuel)env d pe)c /\
   source_fuelRuns(\fuel.source_reduceProjCore mode(source_pureKnot mode fuel)env d sn i c)NONE ==>
   source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d(EProj sn i pe))(EProj sn i pe)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\fuel.if cheap then source_call_whnfcore(source_pureKnot mode fuel)T env d pe
    else source_call_whnf(source_pureKnot mode fuel)env d pe`;
    `\fuel.source_reduceProjCore mode(source_pureKnot mode fuel)env d sn i c`;
    `c:kexpr`;`NONE:kexpr option`]SOURCE_FUEL_RUNS_COMMON) THEN
  ASM_REWRITE_TAC[SOURCE_KNOT_PROJECTION_PARTS_MONOTONE] THEN
  DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `SUC fuel` THEN
  ASM_REWRITE_TAC[SOURCE_KNOT_CORE_SLOT;SOURCE_WHNF_CORE_BODY;SOURCE_BIND_INR]);;
let SOURCE_CORE_PROJECTION_CONTINUE_FUEL = prove
 (`!mode env cheap d sn i pe c reduct value.
   source_fuelRuns(\fuel.if cheap then source_call_whnfcore(source_pureKnot mode fuel)T env d pe
    else source_call_whnf(source_pureKnot mode fuel)env d pe)c /\
   source_fuelRuns(\fuel.source_reduceProjCore mode(source_pureKnot mode fuel)env d sn i c)(SOME reduct) /\
   source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d reduct)value ==>
   source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d(EProj sn i pe))value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\fuel.if cheap then source_call_whnfcore(source_pureKnot mode fuel)T env d pe
    else source_call_whnf(source_pureKnot mode fuel)env d pe`;
    `\fuel.source_reduceProjCore mode(source_pureKnot mode fuel)env d sn i c`;
    `\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d reduct`;
    `c:kexpr`;`SOME reduct`;`value:kexpr`]SOURCE_FUEL_RUNS_THREE) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_KNOT_PROJECTION_PARTS_MONOTONE] THEN
    MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE];
    DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `SUC fuel` THEN
    ASM_REWRITE_TAC[SOURCE_KNOT_CORE_SLOT;SOURCE_WHNF_CORE_BODY;SOURCE_BIND_INR]]);;
let SOURCE_CACHED_CORE_PROJECTION_STEP = prove
 (`!mode env fe r cheap d sn i pe st step next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_frame d(EProj sn i pe) /\
   source_cachedCoreStep mode r fe cheap d(EProj sn i pe)st=INR(step,next) ==>
   source_cachedOK mode env next /\ source_cachedStepFrame d step /\
   source_originalCoreStepResult mode env cheap d(EProj sn i pe)step`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame d pe` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME;SOURCE_WSCOPED;SOURCE_BVARBOUND;SOURCE_LEAVES_BOUNDED;SOURCE_FVARLEAVES];ALL_TAC] THEN
  SUBGOAL_THEN `?c afterScrutinee answer afterProjection.
   (if cheap then source_cachedCallWhnfCore r T d pe st else source_cachedCallWhnf r d pe st)=INR(c,afterScrutinee) /\
   source_cachedReduceProjection mode r fe d sn i c afterScrutinee=INR(answer,afterProjection) /\
   (match answer with SOME reduct->source_cachedPure(SourceCachedWhnfContinue reduct)afterProjection
    | NONE->source_cachedPure(SourceCachedWhnfDone(EProj sn i pe))afterProjection)=INR(step,next)`
   (X_CHOOSE_THEN `c:kexpr`(X_CHOOSE_THEN `afterScrutinee:source_cached_state`
    (X_CHOOSE_THEN `answer:kexpr option`(X_CHOOSE_THEN `afterProjection:source_cached_state` STRIP_ASSUME_TAC)))) THENL
   [ASM_MESON_TAC[SOURCE_CACHED_CORE_STEP;SOURCE_CACHED_BIND_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env afterScrutinee /\ source_frame d c /\
   source_fuelRuns(\fuel.if cheap then source_call_whnfcore(source_pureKnot mode fuel)T env d pe
     else source_call_whnf(source_pureKnot mode fuel)env d pe)c` STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `cheap:bool` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_CACHED_CORE_RUN_LOCAL;SOURCE_CACHED_WHNF_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env afterProjection /\
   source_fuelRuns(\fuel.source_reduceProjCore mode(source_pureKnot mode fuel)env d sn i c)answer /\
   (!out.answer=SOME out ==> source_frame d out)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_PROJECTION_SIMULATION;SOURCE_CACHED_PROJECTION_OUTPUT_FRAME];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `answer:kexpr option`(cases "option")) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_PURE_RUN]) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_STEP_FRAME;SOURCE_ORIGINAL_CORE_STEP_RESULT] THEN
  ASM_MESON_TAC[SOURCE_CORE_PROJECTION_MISS_FUEL;SOURCE_CORE_PROJECTION_CONTINUE_FUEL]);;
let SOURCE_CACHED_CORE_STEP_SIMULATION = prove
 (`!e mode env fe r cheap d st step next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_frame d e /\
   source_cachedCoreStep mode r fe cheap d e st=INR(step,next) ==>
   source_cachedOK mode env next /\ source_cachedStepFrame d step /\
   source_originalCoreStepResult mode env cheap d e step`,
  GEN_TAC THEN ASM_CASES_TAC `?f a.e=EApp f a` THENL
   [UNDISCH_TAC `?f a.e=EApp f a` THEN
    DISCH_THEN(X_CHOOSE_THEN `f:kexpr`(X_CHOOSE_THEN `a:kexpr` SUBST_ALL_TAC)) THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `source_frame d(getAppFn(EApp f a)) /\ ALL(source_frame d)(getAppArgs(EApp f a))`
     STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_FRAME_MKAPPN;MKAPPN_GETAPP];ALL_TAC] THEN
    SUBGOAL_THEN `?v interim.source_cachedCallWhnfCore r cheap d(getAppFn(EApp f a))st=INR(v,interim) /\
     source_cachedWhnfApp(getAppArgs(EApp f a))mode r fe d v interim=INR(step,next)`
     (X_CHOOSE_THEN `v:kexpr`(X_CHOOSE_THEN `interim:source_cached_state` STRIP_ASSUME_TAC)) THENL
     [ASM_MESON_TAC[SOURCE_CACHED_CORE_STEP;SOURCE_CACHED_BIND_RUN];ALL_TAC] THEN
    SUBGOAL_THEN `source_cachedOK mode env interim /\ source_frame d v /\
     source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d(getAppFn(EApp f a)))v`
     STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_CORE_RUN_LOCAL];ALL_TAC] THEN
    ASM_MESON_TAC[SOURCE_CACHED_WHNF_APP_SIMULATION;MKAPPN_GETAPP];ALL_TAC] THEN
  ASM_CASES_TAC `?sn i pe.e=EProj sn i pe` THENL
   [UNDISCH_TAC `?sn i pe.e=EProj sn i pe` THEN
    DISCH_THEN(X_CHOOSE_THEN `sn:kname`(X_CHOOSE_THEN `i:num`(X_CHOOSE_THEN `pe:kexpr` SUBST_ALL_TAC))) THEN
    MESON_TAC[SOURCE_CACHED_CORE_PROJECTION_STEP];ALL_TAC] THEN
  ASM_CASES_TAC `?A v body.e=ELet A v body` THENL
   [UNDISCH_TAC `?A v body.e=ELet A v body` THEN
    DISCH_THEN(X_CHOOSE_THEN `A:kexpr`(X_CHOOSE_THEN `v:kexpr`(X_CHOOSE_THEN `body:kexpr` SUBST_ALL_TAC))) THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_CORE_STEP;SOURCE_CACHED_INST_ONE;SOURCE_CACHED_BIND;
      SOURCE_CACHED_PURE;SOURCE_BIND_INR;FST;SND;injectivity "sum";PAIR_EQ] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[SOURCE_CACHED_STEP_FRAME;SOURCE_ORIGINAL_CORE_STEP_RESULT] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_FRAME_LET_PARTS;SOURCE_FRAME_INSTANTIATE];ALL_TAC] THEN
    X_GEN_TAC `out:kexpr` THEN REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN
    EXISTS_TAC `SUC fuel` THEN ASM_REWRITE_TAC[SOURCE_KNOT_CORE_SLOT;SOURCE_WHNF_CORE_BODY];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_CORE_STEP;SOURCE_CACHED_THROW;distinctness "sum";SOURCE_CACHED_PURE_RUN] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_CACHED_STEP_FRAME;SOURCE_ORIGINAL_CORE_STEP_RESULT;SOURCE_FUEL_RUNS] THEN
  EXISTS_TAC `SUC 0` THEN REWRITE_TAC[SOURCE_KNOT_CORE_SLOT;SOURCE_WHNF_CORE_BODY]);;
let SOURCE_CACHED_CORE_LOOP_SIMULATION = prove
 (`!n mode env fe r cheap d e st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_frame d e /\
   source_cachedCoreLoop n mode r fe cheap d e st=INR(value,next) ==>
   source_cachedOK mode env next /\ source_frame d value /\
   source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d e)value`,
  INDUCT_TAC THENL [REWRITE_TAC[SOURCE_CACHED_CORE_LOOP;SOURCE_CACHED_THROW;distinctness "sum"];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?step interim.source_cachedCoreStep mode r fe cheap d e st=INR(step,interim) /\
   (match step with SourceCachedWhnfDone v->source_cachedPure v interim
    | SourceCachedWhnfContinue reduct->source_cachedCoreLoop n mode r fe cheap d reduct interim)=INR(value,next)`
   (X_CHOOSE_THEN `step:source_cached_whnf_step`(X_CHOOSE_THEN `interim:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_CACHED_CORE_LOOP;SOURCE_CACHED_BIND_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env interim /\ source_cachedStepFrame d step /\
   source_originalCoreStepResult mode env cheap d e step` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_CORE_STEP_SIMULATION];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `step:source_cached_whnf_step`(cases "source_cached_whnf_step")) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_STEP_FRAME;SOURCE_ORIGINAL_CORE_STEP_RESULT;SOURCE_CACHED_PURE_RUN]) THEN
  ASM_MESON_TAC[]);;
let SOURCE_CACHED_CORE_BODY_SIMULATION = prove
 (`!mode env fe r cheap d e st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_frame d e /\
   source_cachedCoreBody mode r fe cheap d e st=INR(value,next) ==>
   source_cachedOK mode env next /\ source_frame d value /\
   ?fuel.source_whnfCoreBody mode(source_pureKnot mode fuel)env cheap d e=INR value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_CORE_BODY] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\ source_frame d value /\
   source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d e)value`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_CORE_LOOP_SIMULATION];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN UNDISCH_TAC
   `source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d e)value` THEN
  REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN
  MP_TAC(SPEC `fuel:num`num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC)) THEN
  ASM_MESON_TAC[SOURCE_KNOT_ZERO_NEVER_CORES;SOURCE_KNOT_CORE_SLOT]);;
let SOURCE_CACHED_MEMO_CORE = prove
 (`!mode env fe r cheap d e st value next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   source_cachedCallsSim mode env r(source_pureKnot mode) /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_cachedOK mode env st /\ source_frame d e /\
   source_cachedMemoUnary(SourceMemoCore cheap)(source_cachedCoreBody mode r fe cheap)d e st=INR(value,next) ==>
   source_cachedOK mode env next /\ source_frame d value /\
   ?fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d e=INR value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`SourceMemoCore cheap`;`mode:source_mode`;`env:kenv`;
    `source_cachedCoreBody mode r fe cheap`;`d:num`;`e:kexpr`;`st:source_cached_state`;
    `value:kexpr`;`next:source_cached_state`]SOURCE_CACHED_MEMO_UNARY_FROM_BODY) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_UNARY_PURE;SOURCE_CACHED_UNARY_BODY] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_CORE_BODY_SIMULATION];MESON_TAC[]]);;
let source_cached_core_loop_theorems=[
 "SOURCE_KNOT_PROJECTION_PARTS_MONOTONE",SOURCE_KNOT_PROJECTION_PARTS_MONOTONE;
 "SOURCE_CORE_PROJECTION_MISS_FUEL",SOURCE_CORE_PROJECTION_MISS_FUEL;
 "SOURCE_CORE_PROJECTION_CONTINUE_FUEL",SOURCE_CORE_PROJECTION_CONTINUE_FUEL;
 "SOURCE_CACHED_CORE_PROJECTION_STEP",SOURCE_CACHED_CORE_PROJECTION_STEP;
 "SOURCE_CACHED_CORE_STEP_SIMULATION",SOURCE_CACHED_CORE_STEP_SIMULATION;
 "SOURCE_CACHED_CORE_LOOP_SIMULATION",SOURCE_CACHED_CORE_LOOP_SIMULATION;
 "SOURCE_CACHED_CORE_BODY_SIMULATION",SOURCE_CACHED_CORE_BODY_SIMULATION;
 "SOURCE_CACHED_MEMO_CORE",SOURCE_CACHED_MEMO_CORE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED CORE LOOP VERIFIED] %s\n%!" name)source_cached_core_loop_theorems;;
