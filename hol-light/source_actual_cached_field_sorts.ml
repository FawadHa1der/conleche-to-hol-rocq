(* Actual descending constructor-field universe checks. The Prop/large
   branches are the source branches, including the result-index escape;
   no restriction to nonrecursive or non-Prop structures is imposed. *)
open Con_leche;;
open Source_actual_cached_knot;;
open Source_actual_cached_former_batch;;
open Source_cached_calls;;
open Source_cached_invariant;;
open Source_cached_install_guards;;
open Source_cached_call_composition;;
open Source_cached_bulk_step_joins;;
open Source_cached_memo_lanes;;
open Source_fuel_run_composition;;
open Source_block_telescope;;
open Source_block_constructors;;
open Source_field_frames;;
open Source_prefix_weakening;;
open Source_inference;;
open Source_lambda;;
let SOURCE_ACTUAL_FIELD_SORT_GUARD = new_definition
 `source_actualFieldSortGuard prop large s fv idxArgs u=
   if ~prop then source_bind(source_liftFueled SourceFieldUniverse(uc_leq u s))
     (\ok.source_guard ok SourceInvalid SourceFieldUniverse)
   else if large then source_guard(uc_equiv u LZero=SOME T \/ MEM fv idxArgs)
     SourceInvalid SourceLargePropElimination else INR T`;;
let SOURCE_ACTUAL_CACHED_FIELD_SORTS = new_recursive_definition num_RECURSION
 `(!fuel mode fe prop large s np fvs idxArgs.
   source_actualCachedFieldSorts 0 fuel mode fe prop large s np fvs idxArgs=source_cachedPure []) /\
  (!j fuel mode fe prop large s np fvs idxArgs.
   source_actualCachedFieldSorts(SUC j)fuel mode fe prop large s np fvs idxArgs=
   source_cachedBind(source_cachedLift(source_unwrap SourceInternal SourceFieldIndex(source_nthOption fvs j)))(\fv.
   source_cachedBind(source_cachedCallInfer(source_actualCachedKnot fuel mode fe)(np+j)(source_fvarTypeD fv))(\ty.
   source_cachedBind(source_cachedEnsureSort(source_actualCachedKnot fuel mode fe)(np+j)ty)(\u.
   source_cachedBind(source_cachedLift(source_actualFieldSortGuard prop large s fv idxArgs u))(\unused.
   source_cachedBind(source_actualCachedFieldSorts j fuel mode fe prop large s np fvs idxArgs)(\us.
    source_cachedPure(APPEND us[u])))))))`;;
let SOURCE_ORIGINAL_FIELD_SORTS_MONOTONE = prove
 (`!n mode env prop large s np fvs idxArgs.source_fuelMonotone
   (\fuel.source_checkStructFieldSortsI(source_pureKnot mode fuel)env prop large s np fvs idxArgs n)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CHECK_FIELD_SORTS;SOURCE_FUEL_MONOTONE_PURE];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CHECK_FIELD_SORTS] THEN source_actual_constant_fuel_bind_tac THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN CONJ_TAC THENL
   [MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE];ALL_TAC] THEN
  GEN_TAC THEN MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  REWRITE_TAC[SOURCE_KNOT_SORT_FAMILY_MONOTONE] THEN GEN_TAC THEN
  source_actual_constant_fuel_bind_tac THEN MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  ASM_REWRITE_TAC[SOURCE_FUEL_MONOTONE_PURE]);;
let SOURCE_ACTUAL_CACHED_FIELD_SORTS_STEP = prove
 (`!n fuel mode fe prop large s np fvs idxArgs st us next.
   source_actualCachedFieldSorts(SUC n)fuel mode fe prop large s np fvs idxArgs st=INR(us,next) <=>
   ?fv ty u s1 s2 guardUnit rest.
    source_nthOption fvs n=SOME fv /\
    source_cachedCallInfer(source_actualCachedKnot fuel mode fe)(np+n)(source_fvarTypeD fv)st=INR(ty,s1) /\
    source_cachedEnsureSort(source_actualCachedKnot fuel mode fe)(np+n)ty s1=INR(u,s2) /\
    source_actualFieldSortGuard prop large s fv idxArgs u=INR guardUnit /\
    source_actualCachedFieldSorts n fuel mode fe prop large s np fvs idxArgs s2=INR(rest,next) /\
    us=APPEND rest[u]`,
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_FIELD_SORTS;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_LIFT_RUN;
   SOURCE_UNWRAP_RUN;SOURCE_CACHED_PURE_RUN] THEN MESON_TAC[]);;
let SOURCE_ACTUAL_CACHED_FIELD_SORTS_SIMULATION = prove
 (`!n fuel mode env fe prop large s np fvs idxArgs st us next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_rawFieldFrames np(MAP source_fvarTypeD fvs) /\ source_cachedOK mode env st /\
   source_actualCachedFieldSorts n fuel mode fe prop large s np fvs idxArgs st=INR(us,next) ==>
   source_cachedOK mode env next /\ LENGTH us=n /\ source_fuelRuns
    (\f.source_checkStructFieldSortsI(source_pureKnot mode f)env prop large s np fvs idxArgs n)us`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_FIELD_SORTS;SOURCE_CACHED_PURE_RUN;
     SOURCE_CHECK_FIELD_SORTS;SOURCE_FUEL_RUNS_PURE] THEN MESON_TAC[LENGTH];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_FIELD_SORTS_STEP] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame(np+n)(source_fvarTypeD fv)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RAW_FIELD_FRAME_ENTRY;SOURCE_NTH_OPTION_RUN;LENGTH_MAP;EL_MAP];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s1 /\ source_frame(np+n)ty /\
   source_fuelRuns(\f.source_call_infer(source_pureKnot mode f)env(np+n)(source_fvarTypeD fv))ty`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_KNOT_SIMULATION;SOURCE_CACHED_INFER_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s2 /\
   source_fuelRuns(\f.source_ensureSort(source_pureKnot mode f)env(np+n)ty)u`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_KNOT_SIMULATION;SOURCE_CACHED_SORT_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\ LENGTH rest=n /\ source_fuelRuns
   (\f.source_checkStructFieldSortsI(source_pureKnot mode f)env prop large s np fvs idxArgs n)rest`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH;ADD_CLAUSES;ADD1] THEN
  SUBGOAL_THEN `?f.
   source_call_infer(source_pureKnot mode f)env(np+n)(source_fvarTypeD fv)=INR ty /\
   source_ensureSort(source_pureKnot mode f)env(np+n)ty=INR u /\
   source_checkStructFieldSortsI(source_pureKnot mode f)env prop large s np fvs idxArgs n=INR rest` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_FUEL_RUNS_THREE THEN
    ASM_MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE;
     SOURCE_KNOT_SORT_FAMILY_MONOTONE;SOURCE_ORIGINAL_FIELD_SORTS_MONOTONE];
    REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_CHECK_FIELD_SORTS;SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;
     GSYM SOURCE_ACTUAL_FIELD_SORT_GUARD] THEN ASM_MESON_TAC[]]);;
let source_actual_cached_field_sorts_theorems=[
 "SOURCE_ORIGINAL_FIELD_SORTS_MONOTONE",SOURCE_ORIGINAL_FIELD_SORTS_MONOTONE;
 "SOURCE_ACTUAL_CACHED_FIELD_SORTS_STEP",SOURCE_ACTUAL_CACHED_FIELD_SORTS_STEP;
 "SOURCE_ACTUAL_CACHED_FIELD_SORTS_SIMULATION",SOURCE_ACTUAL_CACHED_FIELD_SORTS_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED FIELD SORTS VERIFIED] %s\n%!" name)source_actual_cached_field_sorts_theorems;;
