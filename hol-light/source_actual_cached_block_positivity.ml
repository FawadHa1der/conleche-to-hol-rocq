(* The block's actual positivity stage: context construction, uniformity,
   root normalization and field sorts, with the indexed lookup retained. *)
open Con_leche;;
open Source_actual_cached_nest_roots;;
open Source_actual_cached_abs_sorts;;
open Source_actual_cached_former_batch;;
open Source_actual_cached_classes;;
open Source_cached_calls;;
open Source_cached_invariant;;
open Source_cached_install_guards;;
open Source_fuel_run_composition;;
open Source_nest_root;;
open Source_nest_records;;
open Source_nest_context;;
open Source_block_bindings;;
open Source_block_crest;;
open Source_block_parameter_frames;;
open Source_hole_binding_scope;;
open Source_class_seed_frames;;
open Source_class_targets;;
open Source_declaration_checks;;
open Source_value_scope;;
open Source_constants;;
open Source_syntax;;
open Source_inference;;
open Source_lambda;;
let SOURCE_ACTUAL_BLOCK_CONTEXT_FRAMES = prove
 (`!env p cvs ctx holes.
   source_envScoped env /\ ALL(\cv.source_frame 0(cv_type cv))cvs /\
   source_blockNestCtx p cvs(Env_find env)=INR(ctx,holes) ==>
   source_ctxFind ctx=Env_find env /\ source_ctxNumParams ctx=source_bs_nP p /\
   LENGTH(source_ctxParams ctx)=source_bs_nP p /\ LENGTH(source_ctxNames ctx)=LENGTH holes /\
   ALL(source_frame(source_bs_nP p))(source_ctxParams ctx) /\
   ALL(source_frame(source_hiAt ctx 0))(APPEND(source_ctxParams ctx)holes)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(\cv.source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0)cvs`
   ASSUME_TAC THENL [ASM_MESON_TAC[ALL_MEM;SOURCE_FRAME;SOURCE_WSCOPED_RANGE;LE_0];ALL_TAC] THEN
  SUBGOAL_THEN `source_boundVariables(APPEND(source_ctxParams ctx)holes)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BLOCK_NEST_BINDINGS THEN
    MAP_EVERY EXISTS_TAC[`p:source_block_shape`;`cvs:constant_val list`;`Env_find env`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ALL_MEM;SOURCE_SCOPE_DECLARATION;
     SOURCE_CLOSED_WITH_PARAMS;toConstantVal];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(APPEND(source_ctxParams ctx)holes)=source_hiAt ctx 0 /\
   LENGTH holes=LENGTH(source_ctxNames ctx) /\ LENGTH(source_ctxParams ctx)=source_ctxNumParams ctx /\
   source_ctxNumParams ctx=source_bs_nP p /\ source_ctxFind ctx=Env_find env`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_CONTEXT_GEOMETRY;SOURCE_BLOCK_NEST_CONTEXT_RUN;
     SOURCE_CTXNUMPARAMS;SOURCE_CTXFIND];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_NEST_PARAMETER_FRAMES];
    REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[SOURCE_BOUND_VARIABLES_FRAME]]);;
let SOURCE_ACTUAL_CACHED_BLOCK_POSITIVITY = new_definition
 `source_actualCachedBlockPositivity fuel mode fe p cvs css=
   source_cachedBind(source_cachedLift(source_blockNestCtx p cvs(source_indexedFind fe)))(\q.
   source_cachedBind(source_cachedLift(source_nestUniform(FST q)css))(\unused.
   source_cachedBind(source_actualCachedNestRoot css fuel mode fe(FST q)(SND q)source_emptyNestState)(\res.
   source_cachedBind(source_actualCachedAbsSortsAll css fuel mode fe(FST q)(FST res))(\unused.
    source_cachedPure(MAP(MAP FST)(FST res),MAP(MAP SND)(FST res),SND res)))))`;;
let SOURCE_ORIGINAL_BLOCK_POSITIVITY_MONOTONE = prove
 (`!mode env find p cvs css.source_fuelMonotone
   (\f.source_checkBlockPositivity(source_pureKnot mode f)env find p cvs css)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_BLOCK_POSITIVITY] THEN
  source_actual_constant_fuel_bind_tac THEN source_actual_constant_fuel_bind_tac THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN REWRITE_TAC[SOURCE_ORIGINAL_NEST_ROOT_MONOTONE] THEN
  GEN_TAC THEN MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  REWRITE_TAC[SOURCE_ORIGINAL_ABS_SORTS_ALL_MONOTONE;SOURCE_FUEL_MONOTONE_PURE]);;
let SOURCE_ACTUAL_CACHED_BLOCK_POSITIVITY_SIMULATION = prove
 (`!fuel mode env fe p cvs css st kinds normals nest next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   ALL(\cv.source_frame 0(cv_type cv))cvs /\ ALL(ALL(\c.source_frame 0(cv_type(FST c))))css /\
   source_cachedOK mode env st /\
   source_actualCachedBlockPositivity fuel mode fe p cvs css st=INR((kinds,normals,nest),next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\f.source_checkBlockPositivity(source_pureKnot mode f)env(Env_find env)p cvs css)
    (kinds,normals,nest)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_indexedFind fe=Env_find env` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM];ALL_TAC] THEN
  SUBGOAL_THEN `?ctx holes outs middle unit.
   source_blockNestCtx p cvs(Env_find env)=INR(ctx,holes) /\ source_nestUniform ctx css=INR T /\
   source_actualCachedNestRoot css fuel mode fe ctx holes source_emptyNestState st=INR((outs,nest),middle) /\
   source_actualCachedAbsSortsAll css fuel mode fe ctx outs middle=INR(unit,next) /\
   kinds=MAP(MAP FST)outs /\ normals=MAP(MAP SND)outs`
   (X_CHOOSE_THEN `ctx:source_nest_ctx`(X_CHOOSE_THEN `holes:kexpr list`
    (X_CHOOSE_THEN `outs:((source_nest_kind list#kexpr)list)list`
     (X_CHOOSE_THEN `middle:source_cached_state`(X_CHOOSE_THEN `unit:bool` STRIP_ASSUME_TAC))))) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_BLOCK_POSITIVITY;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_LIFT_RUN;
     SOURCE_CACHED_PURE_RUN;SOURCE_NEST_UNIFORM;SOURCE_GUARD_RUN;PAIR;FST;SND];ALL_TAC] THEN
  SUBGOAL_THEN `source_ctxFind ctx=Env_find env /\ LENGTH(source_ctxNames ctx)=LENGTH holes /\
   ALL(source_frame(source_hiAt ctx 0))(APPEND(source_ctxParams ctx)holes)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_BLOCK_CONTEXT_FRAMES];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(ALL(\c.source_fvarRange(cv_type(FST c))=0 /\ source_bvarBound(cv_type(FST c))=0))css`
   ASSUME_TAC THENL [ASM_MESON_TAC[ALL_MEM;SOURCE_FRAME;SOURCE_WSCOPED_RANGE;LE_0];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env middle /\
   ALL(ALL(\item.source_frame(source_hiAt ctx 0)(SND item)))outs /\
   source_fuelRuns(\f.source_nestRoot(source_pureKnot mode f)env ctx holes css source_emptyNestState)(outs,nest)`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_NEST_ROOT_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\ unit=T /\
   source_fuelRuns(\f.source_checkAbsCtorSortsAll(source_pureKnot mode f)env ctx css outs)T`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_ABS_SORTS_ALL_SIMULATION];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?f.source_nestRoot(source_pureKnot mode f)env ctx holes css source_emptyNestState=INR(outs,nest) /\
   source_checkAbsCtorSortsAll(source_pureKnot mode f)env ctx css outs=INR T` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
    ASM_REWRITE_TAC[SOURCE_ORIGINAL_NEST_ROOT_MONOTONE;SOURCE_ORIGINAL_ABS_SORTS_ALL_MONOTONE];
    REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_CHECK_BLOCK_POSITIVITY;SOURCE_BIND_SUCCESS;FST;SND] THEN ASM_MESON_TAC[]]);;
let SOURCE_ACTUAL_CACHED_CLASS_SEEDS_SIMULATION = prove
 (`!fuel mode env fe p cvs css ctx holes st rd ms middle nest seedCache out next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   ALL(\cv.source_frame 0(cv_type cv))cvs /\ source_blockNestCtx p cvs(source_indexedFind fe)=INR(ctx,holes) /\
   source_cachedOK mode env st /\
   source_actualCachedCheckBlockClasses fuel mode fe p(source_ctxParams ctx)css st=INR((rd,ms),middle) /\
   source_cachedOK mode env seedCache /\
   source_actualCachedNestSeeds(source_classSeeds ctx holes ms)fuel mode fe ctx nest seedCache=INR(out,next) ==>
   source_cachedOK mode env next /\
   ?f.source_checkBlockClasses(source_pureKnot mode f)env p(source_ctxParams ctx)css=INR(rd,ms) /\
    source_nestSeeds(source_pureKnot mode f)env ctx(source_classSeeds ctx holes ms)nest=INR out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_blockNestCtx p cvs(Env_find env)=INR(ctx,holes)` ASSUME_TAC THENL
   [SUBGOAL_THEN `source_indexedFind fe=Env_find env` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[FUN_EQ_THM];ASM_MESON_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `source_ctxFind ctx=Env_find env /\ LENGTH(source_ctxParams ctx)=source_bs_nP p /\
   ALL(source_frame(source_bs_nP p))(source_ctxParams ctx)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_BLOCK_CONTEXT_FRAMES];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env middle /\
   source_fuelRuns(\f.source_checkBlockClasses(source_pureKnot mode f)env p(source_ctxParams ctx)css)(rd,ms)`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_BLOCK_CLASSES_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\seed.ALL(source_frame(source_hiAt ctx 0))(source_keyArgs(FST seed)))
   (source_classSeeds ctx holes ms)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_CLASS_SEEDS_FRAMED;SOURCE_FUEL_RUNS;ALL_MEM;
     SOURCE_FRAME;SOURCE_WSCOPED_RANGE;LE_0];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
   source_fuelRuns(\f.source_nestSeeds(source_pureKnot mode f)env ctx(source_classSeeds ctx holes ms)nest)out`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_NEST_SEEDS_SIMULATION];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
  ASM_REWRITE_TAC[SOURCE_ORIGINAL_BLOCK_CLASSES_MONOTONE;SOURCE_ORIGINAL_NEST_SEEDS_MONOTONE]);;
let source_actual_cached_block_positivity_theorems=[
 "SOURCE_ACTUAL_BLOCK_CONTEXT_FRAMES",SOURCE_ACTUAL_BLOCK_CONTEXT_FRAMES;
 "SOURCE_ORIGINAL_BLOCK_POSITIVITY_MONOTONE",SOURCE_ORIGINAL_BLOCK_POSITIVITY_MONOTONE;
 "SOURCE_ACTUAL_CACHED_BLOCK_POSITIVITY_SIMULATION",SOURCE_ACTUAL_CACHED_BLOCK_POSITIVITY_SIMULATION;
 "SOURCE_ACTUAL_CACHED_CLASS_SEEDS_SIMULATION",SOURCE_ACTUAL_CACHED_CLASS_SEEDS_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED BLOCK POSITIVITY VERIFIED] %s\n%!" name)source_actual_cached_block_positivity_theorems;;
