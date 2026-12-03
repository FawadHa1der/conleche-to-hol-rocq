(* Stateful constructor-list induction for the positivity walk. Every
   normalized record is appended after its actual field walk and guards.
   The recursive simulation hypotheses are internal smaller-walk facts. *)
open Con_leche;;
open Source_actual_cached_knot;;
open Source_actual_cached_nest_machine;;
open Source_actual_cached_nest_fields;;
open Source_actual_nest_core_monotone;;
open Source_cached_calls;;
open Source_cached_invariant;;
open Source_cached_call_composition;;
open Source_cached_install_guards;;
open Source_cached_inference_operations;;
open Source_cached_memo_lanes;;
open Source_fuel_run_composition;;
open Source_binder_chained_inference;;
open Source_nest_fields;;
open Source_nest_records;;
open Source_crest_image_frames;;
open Source_projection_run;;
open Source_telescope_read;;
open Source_declaration_checks;;
open Source_block_telescope;;
open Source_inference;;
open Source_lambda;;
let SOURCE_ACTUAL_CACHED_NEST_CTORS_STEP = prove
 (`!cv nf cs fuel mode fe ctx rec prog hi us ds names holes nest st outs nest' next.
   source_actualCachedNestCtors(CONS(cv,nf)cs)fuel mode fe ctx rec prog hi us ds names holes nest st=
    INR((outs,nest'),next) <=>
   source_nameNodup(cv_lparams cv) /\
   ?crest ty cache1 u cache2 ks nds cur nest0 cache3 rest.
    source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest /\
    source_cachedCallInfer(source_actualCachedKnot fuel mode fe)hi crest st=INR(ty,cache1) /\
    source_cachedEnsureSort(source_actualCachedKnot fuel mode fe)hi ty cache1=INR(u,cache2) /\
    source_actualCachedNestFields nf(rec crest)prog hi 0 crest nest cache2=INR((ks,nds,cur,nest0),cache3) /\
    ~EX(\i.~source_kindOrdinary(source_getDefault ks i SourceOrdinary) /\
      source_structUsedLater(source_closeTelescope nds hi cur)0 i)(list_of_seq I nf) /\
    source_nestResHead cur /\
    ALL(\x.~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)hi x)(getAppArgs cur) /\
    source_actualCachedNestCtors cs fuel mode fe ctx rec prog hi us ds names holes
     (SourceNestState(source_stateKeys nest0)(source_stateActive nest0)
      (APPEND(source_stateCtorNfs nest0)[source_nestCtorNf ctx prog hi us ds cv nds cur]))cache3=
       INR((rest,nest'),next) /\ outs=CONS(ks,source_closeTelescope nds hi cur)rest`,
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_NEST_CTORS;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_REQUIRE_RUN;
   SOURCE_CACHED_LIFT_RUN;SOURCE_UNWRAP_RUN;SOURCE_CACHED_PURE_RUN;LET_DEF;LET_END_DEF;FST;SND] THEN
  MESON_TAC[PAIR;FST;SND]);;
let SOURCE_ACTUAL_CACHED_NEST_CTORS_SIMULATION = prove
 (`!cs fuel mode env fe ctx rec family prog hi us ds names holes nest st outs nest' next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   (!crest.source_cachedNestRecSim mode env(rec crest)(\f.family f crest)) /\
   (!crest pg dep kb e ns.source_fuelMonotone(\f.family f crest pg dep kb e ns)) /\
   LENGTH names=LENGTH holes /\ ALL(source_frame hi)(APPEND ds holes) /\
   ALL(\c.source_fvarRange(cv_type(FST c))=0 /\ source_bvarBound(cv_type(FST c))=0)cs /\
   source_cachedOK mode env st /\
   source_actualCachedNestCtors cs fuel mode fe ctx rec prog hi us ds names holes nest st=INR((outs,nest'),next) ==>
   source_cachedOK mode env next /\ LENGTH outs=LENGTH cs /\ ALL(\item.source_frame hi(SND item))outs /\
   source_fuelRuns(\f.source_nestCtors ctx(source_pureKnot mode f)env(family f)
    prog hi us ds names holes cs nest)(outs,nest')`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_NEST_CTORS;SOURCE_CACHED_PURE_RUN;SOURCE_NEST_CTORS;
     SOURCE_FUEL_RUNS_PURE;PAIR_EQ;ALL;LENGTH] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`FST(h:constant_val#num)`;`SND(h:constant_val#num)`;`t:(constant_val#num)list`;
    `fuel:num`;`mode:source_mode`;`fe:source_indexed_env`;`ctx:source_nest_ctx`;
    `rec:kexpr->source_nest_hole list->num->num->kexpr->source_nest_state->source_cached_state->source_error+((source_nest_kind#kexpr#source_nest_state)#source_cached_state)`;
    `prog:source_nest_hole list`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;
    `nest:source_nest_state`;`st:source_cached_state`;`outs:(source_nest_kind list#kexpr)list`;
    `nest':source_nest_state`;`next:source_cached_state`]SOURCE_ACTUAL_CACHED_NEST_CTORS_STEP) THEN
  ASM_REWRITE_TAC[PAIR] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame hi crest` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CREST_FRAMED_IMAGES THEN
    MAP_EVERY EXISTS_TAC[`names:kname list`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`;
      `source_instantiateLevels(cv_lparams(FST(h:constant_val#num)))us(cv_type(FST h))`] THEN
    ASM_REWRITE_TAC[SOURCE_LEVELS_RANGE;SOURCE_LEVELS_BOUND;LE_0];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env cache1 /\ source_frame hi ty /\
   source_fuelRuns(\f.source_call_infer(source_pureKnot mode f)env hi crest)ty` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_KNOT_SIMULATION;SOURCE_CACHED_INFER_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env cache2 /\
   source_fuelRuns(\f.source_ensureSort(source_pureKnot mode f)env hi ty)u` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_KNOT_SIMULATION;SOURCE_CACHED_SORT_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env cache3 /\ LENGTH ks=SND h /\ LENGTH nds=SND h /\
   source_rawFieldFrames hi nds /\ source_frame(hi+SND h)cur /\
   source_fuelRuns(\f.source_nestFields(family f crest)prog hi(SND h)0 crest nest)(ks,nds,cur,nest0)`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_NEST_FIELDS_SIMULATION;ADD_CLAUSES];ALL_TAC] THEN
  ABBREV_TAC `recorded=SourceNestState(source_stateKeys nest0)(source_stateActive nest0)
    (APPEND(source_stateCtorNfs nest0)[source_nestCtorNf ctx prog hi us ds(FST(h:constant_val#num))nds cur])` THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\ LENGTH rest=LENGTH t /\
   ALL(\item.source_frame hi(SND item))rest /\
   source_fuelRuns(\f.source_nestCtors ctx(source_pureKnot mode f)env(family f)
    prog hi us ds names holes t recorded)(rest,nest')` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame hi(source_closeTelescope nds hi cur)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CLOSE_TELESCOPE_FRAME THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[LENGTH;ALL;SND] THEN
  SUBGOAL_THEN `?f.source_call_infer(source_pureKnot mode f)env hi crest=INR ty /\
   source_ensureSort(source_pureKnot mode f)env hi ty=INR u /\
   source_nestFields(family f crest)prog hi(SND h)0 crest nest=INR(ks,nds,cur,nest0) /\
   source_nestCtors ctx(source_pureKnot mode f)env(family f)prog hi us ds names holes t recorded=
    INR(rest,nest')` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_FUEL_RUNS_FOUR THEN
    ASM_SIMP_TAC[SOURCE_KNOT_SORT_FAMILY_MONOTONE;SOURCE_NEST_FIELDS_CORE_MONOTONE;
     SOURCE_NEST_CTORS_CORE_MONOTONE] THEN
    MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE];
    EXPAND_TAC "recorded" THEN
    REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_NEST_CTORS;SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;
     SOURCE_UNWRAP_RUN;LET_DEF;LET_END_DEF;FST;SND] THEN ASM_MESON_TAC[]]);;
let source_actual_cached_nest_constructors_theorems=[
 "SOURCE_ACTUAL_CACHED_NEST_CTORS_STEP",SOURCE_ACTUAL_CACHED_NEST_CTORS_STEP;
 "SOURCE_ACTUAL_CACHED_NEST_CTORS_SIMULATION",SOURCE_ACTUAL_CACHED_NEST_CTORS_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED NEST CONSTRUCTORS VERIFIED] %s\n%!" name)source_actual_cached_nest_constructors_theorems;;
