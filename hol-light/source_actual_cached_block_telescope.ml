(* The shared installer's actual WHNF telescope. Each binder is opened
   at its current index; no caller-supplied telescope simulation or fuel
   bound substitutes for the recursive cached execution. *)
open Con_leche;;
open Source_actual_cached_knot;;
open Source_cached_calls;;
open Source_cached_invariant;;
open Source_cached_bulk_leaf_simulation;;
open Source_cached_memo_lanes;;
open Source_fuel_run_composition;;
open Source_block_telescope;;
open Source_field_frames;;
open Source_frame;;
open Source_io_app;;
open Source_syntax;;
open Source_inference;;
open Source_lambda;;
let SOURCE_ACTUAL_CACHED_WHNF_TELESCOPE = new_recursive_definition num_RECURSION
 `(!fuel mode fe d e.source_actualCachedWhnfTelescope 0 fuel mode fe d e=
    source_cachedBind(source_cachedCallWhnf(source_actualCachedKnot fuel mode fe)d e)(\head.
    match head with ESort s -> source_cachedPure([],s)
     | _ -> source_cachedThrow(MK_source_error SourceInvalid SourceFormerSort))) /\
  (!n fuel mode fe d e.source_actualCachedWhnfTelescope(SUC n)fuel mode fe d e=
    source_cachedBind(source_cachedCallWhnf(source_actualCachedKnot fuel mode fe)d e)(\head.
    match head with EForall dom body ->
     source_cachedBind(source_actualCachedWhnfTelescope n fuel mode fe(SUC d)
       (source_inst1(EFVar d dom)0 body))(\q.source_cachedPure(CONS dom(FST q),SND q))
     | _ -> source_cachedThrow(MK_source_error SourceInvalid SourceFormerTelescope)))`;;
let SOURCE_ORIGINAL_WHNF_TELESCOPE_MONOTONE = prove
 (`!n mode env d e.source_fuelMonotone
   (\fuel.source_whnfTelescope(source_pureKnot mode fuel)env d n e)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_WHNF_TELESCOPE] THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN CONJ_TAC THENL
   [MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE];
    X_GEN_TAC `head:kexpr` THEN STRUCT_CASES_TAC(ISPEC `head:kexpr`(cases "kexpr")) THEN
    REWRITE_TAC[SOURCE_FAIL;SOURCE_FUEL_MONOTONE_PURE;SOURCE_FUEL_MONOTONE_THROW];
    MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE];
    X_GEN_TAC `head:kexpr` THEN STRUCT_CASES_TAC(ISPEC `head:kexpr`(cases "kexpr")) THEN
    REWRITE_TAC[SOURCE_FAIL;SOURCE_FUEL_MONOTONE_THROW] THEN
    MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
    ASM_REWRITE_TAC[SOURCE_FUEL_MONOTONE_PURE]]);;
let SOURCE_ACTUAL_CACHED_WHNF_TELESCOPE_BASE = prove
 (`!fuel mode fe d e st ds s next.
   source_actualCachedWhnfTelescope 0 fuel mode fe d e st=INR((ds,s),next) <=>
   ds=[] /\ source_cachedCallWhnf(source_actualCachedKnot fuel mode fe)d e st=INR(ESort s,next)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_WHNF_TELESCOPE;SOURCE_CACHED_BIND_RUN] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `head:kexpr`(X_CHOOSE_THEN `middle:source_cached_state` STRIP_ASSUME_TAC)) THEN
    STRUCT_CASES_TAC(ISPEC `head:kexpr`(cases "kexpr")) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_THROW;distinctness "sum";
     SOURCE_CACHED_PURE_RUN;PAIR_EQ]) THEN ASM_MESON_TAC[];
    STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`ESort s`;`next:source_cached_state`] THEN
    ASM_REWRITE_TAC[SOURCE_CACHED_PURE_RUN]]);;
let SOURCE_ACTUAL_CACHED_WHNF_TELESCOPE_STEP = prove
 (`!n fuel mode fe d e st ds s next.
   source_actualCachedWhnfTelescope(SUC n)fuel mode fe d e st=INR((ds,s),next) <=>
   ?dom body middle tail.
    source_cachedCallWhnf(source_actualCachedKnot fuel mode fe)d e st=INR(EForall dom body,middle) /\
    source_actualCachedWhnfTelescope n fuel mode fe(SUC d)(source_inst1(EFVar d dom)0 body)
     middle=INR((tail,s),next) /\ ds=CONS dom tail`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_WHNF_TELESCOPE;SOURCE_CACHED_BIND_RUN] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `head:kexpr`(X_CHOOSE_THEN `middle:source_cached_state` STRIP_ASSUME_TAC)) THEN
    STRUCT_CASES_TAC(ISPEC `head:kexpr`(cases "kexpr")) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_THROW;distinctness "sum";
     SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN;PAIR_EQ]) THEN ASM_MESON_TAC[PAIR];
    REPEAT STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`EForall dom body`;`middle:source_cached_state`] THEN
    ASM_REWRITE_TAC[SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN] THEN
    MAP_EVERY EXISTS_TAC [`(tail,s):kexpr list#klevel`;`next:source_cached_state`] THEN
    ASM_REWRITE_TAC[FST;SND]]);;
let SOURCE_ACTUAL_CACHED_WHNF_TELESCOPE_SIMULATION = prove
 (`!n fuel mode env fe d e st ds s next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_frame d e /\ source_cachedOK mode env st /\
   source_actualCachedWhnfTelescope n fuel mode fe d e st=INR((ds,s),next) ==>
   source_cachedOK mode env next /\ source_rawFieldFrames d ds /\ LENGTH ds=n /\
   source_fuelRuns(\f.source_whnfTelescope(source_pureKnot mode f)env d n e)(ds,s)`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_WHNF_TELESCOPE_BASE] THEN STRIP_TAC THEN
    SUBGOAL_THEN `source_cachedOK mode env next /\ source_frame d(ESort s) /\
     source_fuelRuns(\f.source_call_whnf(source_pureKnot mode f)env d e)(ESort s)`
     STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_KNOT_SIMULATION;SOURCE_CACHED_WHNF_RUN_LOCAL];ALL_TAC] THEN
    ASM_REWRITE_TAC[SOURCE_RAW_FIELD_FRAMES;LENGTH;SOURCE_FUEL_RUNS;SOURCE_WHNF_TELESCOPE;
      SOURCE_BIND_SUCCESS] THEN ASM_MESON_TAC[SOURCE_FUEL_RUNS];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_WHNF_TELESCOPE_STEP] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_cachedOK mode env middle /\ source_frame d(EForall dom body) /\
   source_fuelRuns(\f.source_call_whnf(source_pureKnot mode f)env d e)(EForall dom body)`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_KNOT_SIMULATION;SOURCE_CACHED_WHNF_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d dom /\ source_frame(SUC d)(source_inst1(EFVar d dom)0 body)`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_FRAME_PI_PARTS;SOURCE_FRAME_OPEN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\ source_rawFieldFrames(SUC d)tail /\ LENGTH tail=n /\
   source_fuelRuns(\f.source_whnfTelescope(source_pureKnot mode f)env(SUC d)n
     (source_inst1(EFVar d dom)0 body))(tail,s)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_RAW_FIELD_FRAMES;LENGTH] THEN
  SUBGOAL_THEN `?f.source_call_whnf(source_pureKnot mode f)env d e=INR(EForall dom body) /\
   source_whnfTelescope(source_pureKnot mode f)env(SUC d)n
    (source_inst1(EFVar d dom)0 body)=INR(tail,s)` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
    ASM_MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE;
     SOURCE_ORIGINAL_WHNF_TELESCOPE_MONOTONE];
    REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_WHNF_TELESCOPE;SOURCE_BIND_SUCCESS] THEN
    ASM_MESON_TAC[FST;SND]]);;
let source_actual_cached_block_telescope_theorems=[
 "SOURCE_ORIGINAL_WHNF_TELESCOPE_MONOTONE",SOURCE_ORIGINAL_WHNF_TELESCOPE_MONOTONE;
 "SOURCE_ACTUAL_CACHED_WHNF_TELESCOPE_BASE",SOURCE_ACTUAL_CACHED_WHNF_TELESCOPE_BASE;
 "SOURCE_ACTUAL_CACHED_WHNF_TELESCOPE_STEP",SOURCE_ACTUAL_CACHED_WHNF_TELESCOPE_STEP;
 "SOURCE_ACTUAL_CACHED_WHNF_TELESCOPE_SIMULATION",SOURCE_ACTUAL_CACHED_WHNF_TELESCOPE_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED BLOCK TELESCOPE VERIFIED] %s\n%!" name)source_actual_cached_block_telescope_theorems;;
