(* The literal first stage of checkBlockTailS. Dropping the parameter
   prefix advances the dependent field frame by exactly its length. *)
open Con_leche;;
open Source_actual_cached_field_sorts;;
open Source_actual_cached_former_batch;;
open Source_cached_calls;;
open Source_cached_invariant;;
open Source_cached_install_guards;;
open Source_fuel_run_composition;;
open Source_block_shape;;
open Source_block_telescope;;
open Source_block_constructors;;
open Source_open_field_frames;;
open Source_field_frames;;
open Source_declaration_checks;;
open Source_lambda;;
let SOURCE_RAW_FIELD_FRAMES_DROP = prove
 (`!fs d n.source_rawFieldFrames d fs ==> source_rawFieldFrames(d+n)(source_drop n fs)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_DROP;SOURCE_RAW_FIELD_FRAMES];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(SPEC `n:num` num_CASES) THEN
  ASM_REWRITE_TAC[SOURCE_DROP;SOURCE_RAW_FIELD_FRAMES;ADD_CLAUSES;NOT_SUC;SUC_SUB1] THEN
  ASM_MESON_TAC[ADD_CLAUSES]);;
let SOURCE_MAP_FVAR_DROP = prove
 (`!xs n.MAP source_fvarTypeD(source_drop n xs)=source_drop n(MAP source_fvarTypeD xs)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[MAP;SOURCE_DROP];ALL_TAC] THEN
  GEN_TAC THEN STRUCT_CASES_TAC(SPEC `n:num` num_CASES) THEN
  ASM_REWRITE_TAC[MAP;SOURCE_DROP;NOT_SUC;SUC_SUB1]);;
let SOURCE_ACTUAL_CACHED_BLOCK_IDX_SORTS = new_recursive_definition list_RECURSION
 `(!fuel mode fe p.source_actualCachedBlockIdxSorts [] fuel mode fe p=source_cachedPure []) /\
  (!m members fuel mode fe p.source_actualCachedBlockIdxSorts(CONS m members)fuel mode fe p=
   source_cachedBind(source_cachedLift(source_unwrap SourceInternal SourceFormerTelescope
    (source_openPisAtFvars(source_bs_nP p+source_ms_nIdx(FST m))(cv_type(SND m))0)))(\tq.
   source_cachedBind(source_actualCachedFieldSorts(source_ms_nIdx(FST m))fuel mode fe T F(source_bs_resSort p)
    (source_bs_nP p)(source_drop(source_bs_nP p)(FST tq))[])(\sorts.
   source_cachedBind(source_actualCachedBlockIdxSorts members fuel mode fe p)(\rest.
    source_cachedPure(CONS sorts rest)))))`;;
let SOURCE_ORIGINAL_BLOCK_IDX_SORTS_MONOTONE = prove
 (`!members mode env p.source_fuelMonotone
   (\f.source_checkBlockIdxSorts(source_pureKnot mode f)env p members)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CHECK_BLOCK_IDX_SORTS;SOURCE_FUEL_MONOTONE_PURE];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CHECK_BLOCK_IDX_SORTS] THEN source_actual_constant_fuel_bind_tac THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN REWRITE_TAC[SOURCE_ORIGINAL_FIELD_SORTS_MONOTONE] THEN
  GEN_TAC THEN MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN ASM_REWRITE_TAC[SOURCE_FUEL_MONOTONE_PURE]);;
let SOURCE_ACTUAL_CACHED_BLOCK_IDX_SORTS_SIMULATION = prove
 (`!members fuel mode env fe p st sorts next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   ALL(\m.source_frame 0(cv_type(SND m)))members /\ source_cachedOK mode env st /\
   source_actualCachedBlockIdxSorts members fuel mode fe p st=INR(sorts,next) ==>
   source_cachedOK mode env next /\ LENGTH sorts=LENGTH members /\
   source_fuelRuns(\f.source_checkBlockIdxSorts(source_pureKnot mode f)env p members)sorts`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_BLOCK_IDX_SORTS;SOURCE_CACHED_PURE_RUN;
     SOURCE_CHECK_BLOCK_IDX_SORTS;SOURCE_FUEL_RUNS_PURE;LENGTH] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?tq us middle rest.
   source_openPisAtFvars(source_bs_nP p+source_ms_nIdx(FST h))(cv_type(SND h))0=SOME tq /\
   source_actualCachedFieldSorts(source_ms_nIdx(FST h))fuel mode fe T F(source_bs_resSort p)
    (source_bs_nP p)(source_drop(source_bs_nP p)(FST tq))[]st=INR(us,middle) /\
   source_actualCachedBlockIdxSorts t fuel mode fe p middle=INR(rest,next) /\ sorts=CONS us rest`
   (X_CHOOSE_THEN `tq:kexpr list#kexpr`(X_CHOOSE_THEN `us:klevel list`
    (X_CHOOSE_THEN `middle:source_cached_state`(X_CHOOSE_THEN `rest:(klevel list)list` STRIP_ASSUME_TAC)))) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_BLOCK_IDX_SORTS;SOURCE_CACHED_BIND_RUN;
     SOURCE_CACHED_LIFT_RUN;SOURCE_UNWRAP_RUN;SOURCE_CACHED_PURE_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_rawFieldFrames 0(MAP source_fvarTypeD(FST tq))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_FIELD_FRAMES;PAIR];ALL_TAC] THEN
  SUBGOAL_THEN `source_rawFieldFrames(source_bs_nP p)
   (MAP source_fvarTypeD(source_drop(source_bs_nP p)(FST tq)))` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_MAP_FVAR_DROP] THEN ASM_MESON_TAC[SOURCE_RAW_FIELD_FRAMES_DROP;ADD_CLAUSES];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env middle /\ source_fuelRuns
   (\f.source_checkStructFieldSortsI(source_pureKnot mode f)env T F(source_bs_resSort p)(source_bs_nP p)
     (source_drop(source_bs_nP p)(FST tq))[](source_ms_nIdx(FST h)))us`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_FIELD_SORTS_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\ LENGTH rest=LENGTH t /\
   source_fuelRuns(\f.source_checkBlockIdxSorts(source_pureKnot mode f)env p t)rest`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[LENGTH] THEN
  SUBGOAL_THEN `?f.source_checkStructFieldSortsI(source_pureKnot mode f)env T F(source_bs_resSort p)
    (source_bs_nP p)(source_drop(source_bs_nP p)(FST tq))[](source_ms_nIdx(FST h))=INR us /\
   source_checkBlockIdxSorts(source_pureKnot mode f)env p t=INR rest` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
    ASM_REWRITE_TAC[SOURCE_ORIGINAL_FIELD_SORTS_MONOTONE;SOURCE_ORIGINAL_BLOCK_IDX_SORTS_MONOTONE];
    REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_CHECK_BLOCK_IDX_SORTS;SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN] THEN
    ASM_MESON_TAC[]]);;
let source_actual_cached_index_sorts_theorems=[
 "SOURCE_RAW_FIELD_FRAMES_DROP",SOURCE_RAW_FIELD_FRAMES_DROP;
 "SOURCE_MAP_FVAR_DROP",SOURCE_MAP_FVAR_DROP;
 "SOURCE_ORIGINAL_BLOCK_IDX_SORTS_MONOTONE",SOURCE_ORIGINAL_BLOCK_IDX_SORTS_MONOTONE;
 "SOURCE_ACTUAL_CACHED_BLOCK_IDX_SORTS_SIMULATION",SOURCE_ACTUAL_CACHED_BLOCK_IDX_SORTS_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED INDEX SORTS VERIFIED] %s\n%!" name)source_actual_cached_index_sorts_theorems;;
