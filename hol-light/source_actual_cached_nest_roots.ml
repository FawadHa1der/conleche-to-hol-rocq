(* Root and class-seed traversal use the complete concrete cached walk.
   The source-derived positivity fuels are preserved independently of the
   common core fuel constructed for each successful original execution. *)
open Con_leche;;
open Source_actual_cached_knot;;
open Source_actual_cached_former_batch;;
open Source_actual_cached_nest_machine;;
open Source_actual_cached_nest_fields;;
open Source_actual_cached_nest_constructors;;
open Source_actual_cached_nest_containers;;
open Source_actual_cached_nest_walk;;
open Source_actual_nest_core_monotone;;
open Source_cached_calls;;
open Source_cached_invariant;;
open Source_cached_install_guards;;
open Source_fuel_run_composition;;
open Source_nest_root;;
open Source_nest_records;;
open Source_nest_context;;
open Source_nest_frames;;
open Source_normal_seed_state;;
open Source_inference;;
open Source_lambda;;
let SOURCE_ACTUAL_CACHED_NEST_ROOT = new_recursive_definition list_RECURSION
 `(!fuel mode fe ctx holes nest.source_actualCachedNestRoot [] fuel mode fe ctx holes nest=source_cachedPure([],nest)) /\
  (!cs css fuel mode fe ctx holes nest.source_actualCachedNestRoot(CONS cs css)fuel mode fe ctx holes nest=
   source_cachedBind(source_actualCachedNestCtors cs fuel mode fe ctx
    (\crest.source_actualCachedNestPos(source_whnfWalkFuel crest)fuel mode fe ctx)[]
    (source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)holes nest)(\q.
   source_cachedBind(source_actualCachedNestRoot css fuel mode fe ctx holes(SND q))(\qs.
    source_cachedPure(CONS(FST q)(FST qs),SND qs))))`;;
let SOURCE_ACTUAL_CACHED_NEST_SEEDS = new_recursive_definition list_RECURSION
 `(!fuel mode fe ctx nest.source_actualCachedNestSeeds [] fuel mode fe ctx nest=source_cachedPure nest) /\
  (!seed seeds fuel mode fe ctx nest.source_actualCachedNestSeeds(CONS seed seeds)fuel mode fe ctx nest=
   let key=FST seed in let np=SND seed in
   let walkFuel=source_seedFuelGo 1024(source_keyArgs key) in
   source_cachedBind(source_cachedLift(source_nestInstType ctx(source_hiAt ctx 0)key))(\q.
   source_cachedBind(source_actualCachedNestContKey fuel mode fe ctx
    (source_actualCachedNestPos walkFuel fuel mode fe ctx)[]0
    (source_keyName key)(source_keyLevels key)(source_keyArgs key)np(SND q)nest)(\res.
    source_actualCachedNestSeeds seeds fuel mode fe ctx(SND res))))`;;
let SOURCE_ORIGINAL_NEST_ROOT_MONOTONE = prove
 (`!css mode env ctx holes nest.source_fuelMonotone
   (\f.source_nestRoot(source_pureKnot mode f)env ctx holes css nest)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_NEST_ROOT;SOURCE_FUEL_MONOTONE_PURE];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_ROOT] THEN MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_CTORS_CORE_MONOTONE THEN REWRITE_TAC[SOURCE_ORIGINAL_NEST_POS_CORE_MONOTONE];
    GEN_TAC THEN MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN ASM_REWRITE_TAC[SOURCE_FUEL_MONOTONE_PURE]]);;
let SOURCE_ACTUAL_CACHED_NEST_ROOT_SIMULATION = prove
 (`!css fuel mode env fe ctx holes nest st outs nest' next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_ctxFind ctx=Env_find env /\ LENGTH(source_ctxNames ctx)=LENGTH holes /\
   ALL(source_frame(source_hiAt ctx 0))(APPEND(source_ctxParams ctx)holes) /\
   ALL(ALL(\c.source_fvarRange(cv_type(FST c))=0 /\ source_bvarBound(cv_type(FST c))=0))css /\
   source_cachedOK mode env st /\
   source_actualCachedNestRoot css fuel mode fe ctx holes nest st=INR((outs,nest'),next) ==>
   source_cachedOK mode env next /\
   ALL2(\cs os.LENGTH os=LENGTH cs)css outs /\
   ALL(ALL(\item.source_frame(source_hiAt ctx 0)(SND item)))outs /\
   source_fuelRuns(\f.source_nestRoot(source_pureKnot mode f)env ctx holes css nest)(outs,nest')`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_NEST_ROOT;SOURCE_CACHED_PURE_RUN;SOURCE_NEST_ROOT;
     SOURCE_FUEL_RUNS_PURE;PAIR_EQ;ALL2;ALL] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?row middleNest middleCache rest.
   source_actualCachedNestCtors h fuel mode fe ctx
    (\crest.source_actualCachedNestPos(source_whnfWalkFuel crest)fuel mode fe ctx)[]
    (source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)holes nest st=
    INR((row,middleNest),middleCache) /\
   source_actualCachedNestRoot t fuel mode fe ctx holes middleNest middleCache=INR((rest,nest'),next) /\
   outs=CONS row rest`
   (X_CHOOSE_THEN `row:(source_nest_kind list#kexpr)list`(X_CHOOSE_THEN `middleNest:source_nest_state`
    (X_CHOOSE_THEN `middleCache:source_cached_state`(X_CHOOSE_THEN `rest:((source_nest_kind list#kexpr)list)list`
     STRIP_ASSUME_TAC)))) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_NEST_ROOT;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN;PAIR;FST;SND];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env middleCache /\ LENGTH row=LENGTH h /\
   ALL(\item.source_frame(source_hiAt ctx 0)(SND item))row /\
   source_fuelRuns(\f.source_nestCtors ctx(source_pureKnot mode f)env
    (\crest.source_nestPos(source_pureKnot mode f)env ctx(source_whnfWalkFuel crest))[]
    (source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)holes h nest)
    (row,middleNest)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_NEST_CTORS_SIMULATION;SOURCE_CACHED_NEST_REC_SIM;
     SOURCE_ACTUAL_CACHED_NEST_POS_SIMULATION;SOURCE_ORIGINAL_NEST_POS_CORE_MONOTONE];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\ ALL2(\cs os.LENGTH os=LENGTH cs)t rest /\
   ALL(ALL(\item.source_frame(source_hiAt ctx 0)(SND item)))rest /\
   source_fuelRuns(\f.source_nestRoot(source_pureKnot mode f)env ctx holes t middleNest)(rest,nest')`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[ALL2;ALL] THEN
  SUBGOAL_THEN `?f.source_nestCtors ctx(source_pureKnot mode f)env
    (\crest.source_nestPos(source_pureKnot mode f)env ctx(source_whnfWalkFuel crest))[]
    (source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)holes h nest=
    INR(row,middleNest) /\
   source_nestRoot(source_pureKnot mode f)env ctx holes t middleNest=INR(rest,nest')` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
    ASM_SIMP_TAC[SOURCE_NEST_CTORS_CORE_MONOTONE;SOURCE_ORIGINAL_NEST_POS_CORE_MONOTONE;
     SOURCE_ORIGINAL_NEST_ROOT_MONOTONE];
    REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_NEST_ROOT;SOURCE_BIND_SUCCESS;FST;SND] THEN ASM_MESON_TAC[]]);;
let SOURCE_ORIGINAL_NEST_SEEDS_MONOTONE = prove
 (`!seeds mode env ctx nest.source_fuelMonotone
   (\f.source_nestSeeds(source_pureKnot mode f)env ctx seeds nest)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_NEST_SEEDS;SOURCE_FUEL_MONOTONE_PURE];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_SEEDS;LET_DEF;LET_END_DEF] THEN
  source_actual_constant_fuel_bind_tac THEN MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  ASM_SIMP_TAC[SOURCE_NEST_CONT_KEY_CORE_MONOTONE;SOURCE_ORIGINAL_NEST_POS_CORE_MONOTONE]);;
let SOURCE_ACTUAL_CACHED_NEST_SEEDS_SIMULATION = prove
 (`!seeds fuel mode env fe ctx nest st out next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_ctxFind ctx=Env_find env /\
   ALL(\seed.ALL(source_frame(source_hiAt ctx 0))(source_keyArgs(FST seed)))seeds /\
   source_cachedOK mode env st /\ source_actualCachedNestSeeds seeds fuel mode fe ctx nest st=INR(out,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\f.source_nestSeeds(source_pureKnot mode f)env ctx seeds nest)out`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_NEST_SEEDS;SOURCE_CACHED_PURE_RUN;SOURCE_NEST_SEEDS;
     SOURCE_FUEL_RUNS_PURE] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?ni cty kind middleNest middleCache.
   source_nestInstType ctx(source_hiAt ctx 0)(FST h)=INR(ni,cty) /\
   source_actualCachedNestContKey fuel mode fe ctx
    (source_actualCachedNestPos(source_seedFuelGo 1024(source_keyArgs(FST h)))fuel mode fe ctx)[]0
    (source_keyName(FST h))(source_keyLevels(FST h))(source_keyArgs(FST h))(SND h)cty nest st=
    INR((kind,middleNest),middleCache) /\
   source_actualCachedNestSeeds t fuel mode fe ctx middleNest middleCache=INR(out,next)`
   (X_CHOOSE_THEN `ni:num`(X_CHOOSE_THEN `cty:kexpr`(X_CHOOSE_THEN `kind:source_nest_kind`
    (X_CHOOSE_THEN `middleNest:source_nest_state`(X_CHOOSE_THEN `middleCache:source_cached_state` STRIP_ASSUME_TAC))))) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_NEST_SEEDS;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_LIFT_RUN;
     LET_DEF;LET_END_DEF;PAIR;FST;SND];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env middleCache /\
   source_fuelRuns(\f.source_nestContKey ctx(source_pureKnot mode f)env
    (source_nestPos(source_pureKnot mode f)env ctx(source_seedFuelGo 1024(source_keyArgs(FST h))))[]0
    (source_keyName(FST h))(source_keyLevels(FST h))(source_keyArgs(FST h))(SND h)cty nest)(kind,middleNest)`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_NEST_KEY_SIMULATION;SOURCE_CACHED_NEST_REC_SIM;
     SOURCE_ACTUAL_CACHED_NEST_POS_SIMULATION;SOURCE_ORIGINAL_NEST_POS_CORE_MONOTONE;
     LENGTH;SOURCE_NEST_KEY_REBUILD];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
   source_fuelRuns(\f.source_nestSeeds(source_pureKnot mode f)env ctx t middleNest)out`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?f.source_nestContKey ctx(source_pureKnot mode f)env
    (source_nestPos(source_pureKnot mode f)env ctx(source_seedFuelGo 1024(source_keyArgs(FST h))))[]0
    (source_keyName(FST h))(source_keyLevels(FST h))(source_keyArgs(FST h))(SND h)cty nest=INR(kind,middleNest) /\
   source_nestSeeds(source_pureKnot mode f)env ctx t middleNest=INR out` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
    ASM_SIMP_TAC[SOURCE_NEST_CONT_KEY_CORE_MONOTONE;SOURCE_ORIGINAL_NEST_POS_CORE_MONOTONE;
     SOURCE_ORIGINAL_NEST_SEEDS_MONOTONE];
    REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_NEST_SEEDS;SOURCE_BIND_SUCCESS;LET_DEF;LET_END_DEF;SND] THEN
    ASM_MESON_TAC[]]);;
let source_actual_cached_nest_roots_theorems=[
 "SOURCE_ORIGINAL_NEST_ROOT_MONOTONE",SOURCE_ORIGINAL_NEST_ROOT_MONOTONE;
 "SOURCE_ACTUAL_CACHED_NEST_ROOT_SIMULATION",SOURCE_ACTUAL_CACHED_NEST_ROOT_SIMULATION;
 "SOURCE_ORIGINAL_NEST_SEEDS_MONOTONE",SOURCE_ORIGINAL_NEST_SEEDS_MONOTONE;
 "SOURCE_ACTUAL_CACHED_NEST_SEEDS_SIMULATION",SOURCE_ACTUAL_CACHED_NEST_SEEDS_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED NEST ROOTS VERIFIED] %s\n%!" name)source_actual_cached_nest_roots_theorems;;
