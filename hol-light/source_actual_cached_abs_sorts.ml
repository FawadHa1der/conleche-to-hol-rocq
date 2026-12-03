(* Post-positivity universe checks run on the returned normal forms.
   Their field frames come from opening those actual framed results. *)
open Con_leche;;
open Source_actual_cached_field_sorts;;
open Source_actual_cached_former_batch;;
open Source_cached_calls;;
open Source_cached_invariant;;
open Source_cached_install_guards;;
open Source_cached_inference_operations;;
open Source_fuel_run_composition;;
open Source_nest_root;;
open Source_nest_records;;
open Source_block_constructors;;
open Source_declaration_checks;;
open Source_block_telescope;;
open Source_open_field_frames;;
open Source_inference;;
open Source_lambda;;
let SOURCE_ACTUAL_CACHED_ABS_SORTS = new_recursive_definition list_RECURSION
 `(!fuel mode fe ctx outs.source_actualCachedAbsSorts [] fuel mode fe ctx outs=source_cachedPure T) /\
  (!c cs fuel mode fe ctx outs.source_actualCachedAbsSorts(CONS c cs)fuel mode fe ctx outs=
   match outs with [] -> source_cachedPure T | CONS item os ->
   source_cachedBind(source_cachedRequire(source_exprParams(source_ctxLps ctx)(SND item))
    SourceInternal SourceUndeclaredLevel)(\unused.
   source_cachedBind(source_cachedLift(source_unwrap SourceInternal SourceCtorTelescope
    (source_openPisAtFvars(SND c)(SND item)(source_hiAt ctx 0))))(\xq.
   source_cachedBind(source_actualCachedFieldSorts(SND c)fuel mode fe
    (uc_equiv(source_ctxSort ctx)LZero=SOME T)F(source_ctxSort ctx)(source_hiAt ctx 0)(FST xq)[])(\unused.
    source_actualCachedAbsSorts cs fuel mode fe ctx os))))`;;
let SOURCE_ACTUAL_CACHED_ABS_SORTS_ALL = new_recursive_definition list_RECURSION
 `(!fuel mode fe ctx oss.source_actualCachedAbsSortsAll [] fuel mode fe ctx oss=source_cachedPure T) /\
  (!cs css fuel mode fe ctx oss.source_actualCachedAbsSortsAll(CONS cs css)fuel mode fe ctx oss=
   match oss with [] -> source_cachedPure T | CONS os rest ->
   source_cachedBind(source_actualCachedAbsSorts cs fuel mode fe ctx os)(\unused.
    source_actualCachedAbsSortsAll css fuel mode fe ctx rest))`;;
let SOURCE_ORIGINAL_ABS_SORTS_MONOTONE = prove
 (`!cs mode env ctx outs.source_fuelMonotone
   (\f.source_checkAbsCtorSorts(source_pureKnot mode f)env ctx cs outs)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CHECK_ABS_CTOR_SORTS;SOURCE_FUEL_MONOTONE_PURE];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `outs:(source_nest_kind list#kexpr)list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_CHECK_ABS_CTOR_SORTS;SOURCE_FUEL_MONOTONE_PURE] THEN
  source_actual_constant_fuel_bind_tac THEN source_actual_constant_fuel_bind_tac THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN ASM_REWRITE_TAC[SOURCE_ORIGINAL_FIELD_SORTS_MONOTONE]);;
let SOURCE_ACTUAL_CACHED_ABS_SORTS_SIMULATION = prove
 (`!cs fuel mode env fe ctx outs st result next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   ALL(\item.source_frame(source_hiAt ctx 0)(SND item))outs /\ source_cachedOK mode env st /\
   source_actualCachedAbsSorts cs fuel mode fe ctx outs st=INR(result,next) ==>
   source_cachedOK mode env next /\ result=T /\
   source_fuelRuns(\f.source_checkAbsCtorSorts(source_pureKnot mode f)env ctx cs outs)result`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_ABS_SORTS;SOURCE_CACHED_PURE_RUN;SOURCE_CHECK_ABS_CTOR_SORTS;
     SOURCE_FUEL_RUNS_PURE] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `outs:(source_nest_kind list#kexpr)list`(cases "list")) THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_ABS_SORTS;SOURCE_CACHED_PURE_RUN;SOURCE_CHECK_ABS_CTOR_SORTS;
     SOURCE_FUEL_RUNS_PURE] THEN MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?fvs body sorts middle.
   source_exprParams(source_ctxLps ctx)(SND h') /\
   source_openPisAtFvars(SND h)(SND h')(source_hiAt ctx 0)=SOME(fvs,body) /\
   source_actualCachedFieldSorts(SND h)fuel mode fe(uc_equiv(source_ctxSort ctx)LZero=SOME T)F
    (source_ctxSort ctx)(source_hiAt ctx 0)fvs[]st=INR(sorts,middle) /\
   source_actualCachedAbsSorts t fuel mode fe ctx t' middle=INR(result,next)`
   (X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `body:kexpr`(X_CHOOSE_THEN `sorts:klevel list`
    (X_CHOOSE_THEN `middle:source_cached_state` STRIP_ASSUME_TAC)))) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_ABS_SORTS;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_REQUIRE_RUN;
     SOURCE_CACHED_LIFT_RUN;SOURCE_UNWRAP_RUN;PAIR;FST;SND];ALL_TAC] THEN
  SUBGOAL_THEN `source_rawFieldFrames(source_hiAt ctx 0)(MAP source_fvarTypeD fvs)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_FIELD_FRAMES];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env middle /\
   source_fuelRuns(\f.source_checkStructFieldSortsI(source_pureKnot mode f)env
    (uc_equiv(source_ctxSort ctx)LZero=SOME T)F(source_ctxSort ctx)(source_hiAt ctx 0)fvs[](SND h))sorts`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_FIELD_SORTS_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\ result=T /\
   source_fuelRuns(\f.source_checkAbsCtorSorts(source_pureKnot mode f)env ctx t t')result`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?f.source_checkStructFieldSortsI(source_pureKnot mode f)env
    (uc_equiv(source_ctxSort ctx)LZero=SOME T)F(source_ctxSort ctx)(source_hiAt ctx 0)fvs[](SND h)=INR sorts /\
   source_checkAbsCtorSorts(source_pureKnot mode f)env ctx t t'=INR result` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
    ASM_REWRITE_TAC[SOURCE_ORIGINAL_FIELD_SORTS_MONOTONE;SOURCE_ORIGINAL_ABS_SORTS_MONOTONE];
    REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_CHECK_ABS_CTOR_SORTS;SOURCE_BIND_SUCCESS;
     SOURCE_GUARD_RUN;SOURCE_UNWRAP_RUN;FST;SND] THEN ASM_MESON_TAC[]]);;
let SOURCE_ORIGINAL_ABS_SORTS_ALL_MONOTONE = prove
 (`!css mode env ctx oss.source_fuelMonotone
   (\f.source_checkAbsCtorSortsAll(source_pureKnot mode f)env ctx css oss)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CHECK_ABS_CTOR_SORTS_ALL;SOURCE_FUEL_MONOTONE_PURE];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `oss:((source_nest_kind list#kexpr)list)list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_CHECK_ABS_CTOR_SORTS_ALL;SOURCE_FUEL_MONOTONE_PURE] THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN ASM_REWRITE_TAC[SOURCE_ORIGINAL_ABS_SORTS_MONOTONE]);;
let SOURCE_ACTUAL_CACHED_ABS_SORTS_ALL_SIMULATION = prove
 (`!css fuel mode env fe ctx oss st result next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   ALL(ALL(\item.source_frame(source_hiAt ctx 0)(SND item)))oss /\ source_cachedOK mode env st /\
   source_actualCachedAbsSortsAll css fuel mode fe ctx oss st=INR(result,next) ==>
   source_cachedOK mode env next /\ result=T /\
   source_fuelRuns(\f.source_checkAbsCtorSortsAll(source_pureKnot mode f)env ctx css oss)result`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_ABS_SORTS_ALL;SOURCE_CACHED_PURE_RUN;SOURCE_CHECK_ABS_CTOR_SORTS_ALL;
     SOURCE_FUEL_RUNS_PURE] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `oss:((source_nest_kind list#kexpr)list)list`(cases "list")) THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_ABS_SORTS_ALL;SOURCE_CACHED_PURE_RUN;SOURCE_CHECK_ABS_CTOR_SORTS_ALL;
     SOURCE_FUEL_RUNS_PURE] THEN MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[ALL;SOURCE_ACTUAL_CACHED_ABS_SORTS_ALL;SOURCE_CACHED_BIND_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_cachedOK mode env interim /\ middle=T /\
   source_fuelRuns(\f.source_checkAbsCtorSorts(source_pureKnot mode f)env ctx h h')middle`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_ABS_SORTS_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\ result=T /\
   source_fuelRuns(\f.source_checkAbsCtorSortsAll(source_pureKnot mode f)env ctx t t')result`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?f.source_checkAbsCtorSorts(source_pureKnot mode f)env ctx h h'=INR middle /\
   source_checkAbsCtorSortsAll(source_pureKnot mode f)env ctx t t'=INR result` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
    ASM_REWRITE_TAC[SOURCE_ORIGINAL_ABS_SORTS_MONOTONE;SOURCE_ORIGINAL_ABS_SORTS_ALL_MONOTONE];
    REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_CHECK_ABS_CTOR_SORTS_ALL;SOURCE_BIND_SUCCESS] THEN ASM_MESON_TAC[]]);;
let source_actual_cached_abs_sorts_theorems=[
 "SOURCE_ORIGINAL_ABS_SORTS_MONOTONE",SOURCE_ORIGINAL_ABS_SORTS_MONOTONE;
 "SOURCE_ACTUAL_CACHED_ABS_SORTS_SIMULATION",SOURCE_ACTUAL_CACHED_ABS_SORTS_SIMULATION;
 "SOURCE_ORIGINAL_ABS_SORTS_ALL_MONOTONE",SOURCE_ORIGINAL_ABS_SORTS_ALL_MONOTONE;
 "SOURCE_ACTUAL_CACHED_ABS_SORTS_ALL_SIMULATION",SOURCE_ACTUAL_CACHED_ABS_SORTS_ALL_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED ABS SORTS VERIFIED] %s\n%!" name)source_actual_cached_abs_sorts_theorems;;
