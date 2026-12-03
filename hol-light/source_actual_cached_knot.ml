(* CoreC.coreKnotI with the actual six memoized bodies. The recursive
   record is a function at the previous fuel, including the distinct
   eager-mode recursion and the infer-only view. *)
open Con_leche;;
open Source_inference;;
open Source_lambda;;
open Source_syntax;;
open Source_knot;;
open Source_cached_calls;;
open Source_cached_control;;
open Source_cached_invariant;;
open Source_cached_effect_simulation;;
open Source_cached_memo_lanes;;
open Source_cached_memo_wrappers;;
open Source_cached_eager_invariant;;
open Source_cached_inference_body;;
open Source_cached_inference_simulation;;
open Source_cached_core_loop;;
open Source_cached_whnf_loop;;
open Source_cached_equality_body;;
open Source_fuel_run_composition;;
let SOURCE_ACTUAL_CACHED_KNOT = new_recursive_definition num_RECURSION
 `(!mode fe.source_actualCachedKnot 0 mode fe=SourceCachedCalls
    (\cheap d e.source_cachedThrow(MK_source_error SourceInternal SourceCoreWhnfLoopFuel))
    (\d e.source_cachedThrow(MK_source_error SourceInternal SourceCoreWhnfLoopFuel))
    (\d e.source_cachedThrow(MK_source_error SourceInternal SourceCoreWhnfLoopFuel))
    (\d a b.source_cachedThrow(MK_source_error SourceInternal SourceCoreWhnfLoopFuel))
    (\d a b.source_cachedThrow(MK_source_error SourceInternal SourceCoreWhnfLoopFuel))
    (\d e.source_cachedThrow(MK_source_error SourceInternal SourceCoreWhnfLoopFuel))) /\
  (!fuel mode fe.source_actualCachedKnot(SUC fuel)mode fe=SourceCachedCalls
    (\cheap.source_cachedMemoUnary(SourceMemoCore cheap)
      (source_cachedCoreBody mode(source_actualCachedKnot fuel mode fe)fe cheap))
    (source_cachedMemoUnary SourceMemoWhnf(source_cachedWhnfBody(source_actualCachedKnot fuel mode fe)fe))
    (source_cachedMemoUnary SourceMemoInfer(source_cachedInferBody(source_actualCachedKnot fuel mode fe)fe))
    (source_cachedMemoBinary(source_cachedDefeqBody mode(source_actualCachedKnot fuel mode fe)fe))
    (\d a b.source_cachedWithEager mode
      (source_cachedMemoBinary(source_cachedDefeqBody(source_toEager mode)
       (source_actualCachedKnot fuel(source_toEager mode)fe)fe)d a b))
    (source_cachedMemoUnary SourceMemoIO
      (source_cachedInferIOBody(source_cachedIOView(source_actualCachedKnot fuel mode fe))fe)))`;;
let SOURCE_KNOT_EAGER_DEFEQ_IDENTITY = prove
 (`!fuel mode env d a b.source_call_defeqe(source_pureKnot mode fuel)env d a b=
   source_call_defeq(source_pureKnot(source_toEager mode)fuel)env d a b`,
  INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_PURE_KNOT;SOURCE_CORE_KNOT;SOURCE_CALL_DEFEQE;SOURCE_CALL_DEFEQ];
    REWRITE_TAC[SOURCE_KNOT_EAGER_SLOT;SOURCE_KNOT_DEFEQ_SLOT]]);;
let SOURCE_CACHED_EAGER_MEMO_SIMULATION = prove
 (`!mode env fe r d a b st value next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_cachedCallsSim(source_toEager mode)env r(source_pureKnot(source_toEager mode)) /\
   source_cachedOK mode env st /\ source_frame d a /\ source_frame d b /\
   source_cachedWithEager mode
    (source_cachedMemoBinary(source_cachedDefeqBody(source_toEager mode)r fe)d a b)st=INR(value,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_call_defeqe(source_pureKnot mode fuel)env d a b)value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_WITH_EAGER_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_cachedOK(source_toEager mode)env
   (SND(source_cachedEnterEager(source_eagerMode mode)st))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_ENTER_EAGER_OK];ALL_TAC] THEN
  SUBGOAL_THEN `?after.
   source_cachedMemoBinary(source_cachedDefeqBody(source_toEager mode)r fe)d a b
    (SND(source_cachedEnterEager(source_eagerMode mode)st))=INR(value,after) /\
   next=source_cachedLeaveEager after(FST(source_cachedEnterEager(source_eagerMode mode)st))`
   (X_CHOOSE_THEN `after:source_cached_state` STRIP_ASSUME_TAC) THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK(source_toEager mode)env after /\
   source_fuelRuns(\fuel.source_call_defeq(source_pureKnot(source_toEager mode)fuel)env d a b)value`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_DEFEQ_MEMO_SIMULATION];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_KNOT_EAGER_DEFEQ_IDENTITY] THEN
  ASM_MESON_TAC[SOURCE_CACHED_LEAVE_EAGER_OK]);;
let SOURCE_ACTUAL_CACHED_KNOT_SIMULATION = prove
 (`!fuel mode env fe.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) ==>
   source_cachedCallsSim mode env(source_actualCachedKnot fuel mode fe)(source_pureKnot mode)`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_CACHED_CALLS_SIM;
     SOURCE_CACHED_RESULT_SIM;SOURCE_ACTUAL_CACHED_KNOT;SOURCE_CACHED_CALL_DEFEQ;
     SOURCE_CACHED_CALL_EAGER;SOURCE_CACHED_THROW;distinctness "sum"] THEN
    MATCH_MP_TAC source_memo_lane_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_CACHED_UNARY_CALL;SOURCE_CACHED_CALL_WHNFCORE;
     SOURCE_CACHED_CALL_WHNF;SOURCE_CACHED_CALL_INFER;SOURCE_CACHED_CALL_IO;
     SOURCE_CACHED_THROW;distinctness "sum"];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_cachedCallsSim mode env(source_actualCachedKnot n mode fe)(source_pureKnot mode) /\
   source_cachedCallsSim(source_toEager mode)env
    (source_actualCachedKnot n(source_toEager mode)fe)(source_pureKnot(source_toEager mode))`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CACHED_CALLS_SIM] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC source_memo_lane_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_CACHED_RESULT_SIM;SOURCE_CACHED_UNARY_CALL;SOURCE_CACHED_UNARY_PURE;
     SOURCE_ACTUAL_CACHED_KNOT;SOURCE_CACHED_CALL_WHNFCORE;SOURCE_CACHED_CALL_WHNF;
     SOURCE_CACHED_CALL_INFER;SOURCE_CACHED_CALL_IO] THEN
    ASM_MESON_TAC[SOURCE_CACHED_MEMO_CORE;SOURCE_CACHED_MEMO_WHNF;
     SOURCE_CACHED_MEMO_FULL_INFERENCE;SOURCE_CACHED_MEMO_IO_INFERENCE;SOURCE_FUEL_RUNS];
    REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_RESULT_SIM;SOURCE_ACTUAL_CACHED_KNOT;
     SOURCE_CACHED_CALL_DEFEQ] THEN ASM_MESON_TAC[SOURCE_CACHED_DEFEQ_MEMO_SIMULATION];
    REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_RESULT_SIM;SOURCE_ACTUAL_CACHED_KNOT;
     SOURCE_CACHED_CALL_EAGER] THEN ASM_MESON_TAC[SOURCE_CACHED_EAGER_MEMO_SIMULATION]]);;
let SOURCE_ACTUAL_CACHED_UNARY_RUN = prove
 (`!fuel mode env fe lane d e st value next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_cachedOK mode env st /\ source_frame d e /\
   source_cachedUnaryCall lane(source_actualCachedKnot fuel mode fe)d e st=INR(value,next) ==>
   source_cachedOK mode env next /\ source_frame d value /\
   ?originalFuel.source_cachedUnaryPure lane(source_pureKnot mode originalFuel)env d e=INR value`,
  MESON_TAC[SOURCE_ACTUAL_CACHED_KNOT_SIMULATION;SOURCE_CACHED_CALLS_SIM;
   SOURCE_CACHED_RESULT_SIM;SOURCE_FUEL_RUNS]);;
let SOURCE_ACTUAL_CACHED_BINARY_RUN = prove
 (`!fuel mode env fe d a b st value next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_cachedOK mode env st /\ source_frame d a /\ source_frame d b /\
   source_cachedCallDefeq(source_actualCachedKnot fuel mode fe)d a b st=INR(value,next) ==>
   source_cachedOK mode env next /\
   ?originalFuel.source_call_defeq(source_pureKnot mode originalFuel)env d a b=INR value`,
  MESON_TAC[SOURCE_ACTUAL_CACHED_KNOT_SIMULATION;SOURCE_CACHED_CALLS_SIM;
   SOURCE_CACHED_RESULT_SIM;SOURCE_FUEL_RUNS]);;
let SOURCE_ACTUAL_CACHED_EAGER_RUN = prove
 (`!fuel mode env fe d a b st value next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_cachedOK mode env st /\ source_frame d a /\ source_frame d b /\
   source_cachedCallEager(source_actualCachedKnot fuel mode fe)d a b st=INR(value,next) ==>
   source_cachedOK mode env next /\
   ?originalFuel.source_call_defeqe(source_pureKnot mode originalFuel)env d a b=INR value`,
  MESON_TAC[SOURCE_ACTUAL_CACHED_KNOT_SIMULATION;SOURCE_CACHED_CALLS_SIM;
   SOURCE_CACHED_RESULT_SIM;SOURCE_FUEL_RUNS]);;
let source_actual_cached_knot_theorems=[
 "SOURCE_KNOT_EAGER_DEFEQ_IDENTITY",SOURCE_KNOT_EAGER_DEFEQ_IDENTITY;
 "SOURCE_CACHED_EAGER_MEMO_SIMULATION",SOURCE_CACHED_EAGER_MEMO_SIMULATION;
 "SOURCE_ACTUAL_CACHED_KNOT_SIMULATION",SOURCE_ACTUAL_CACHED_KNOT_SIMULATION;
 "SOURCE_ACTUAL_CACHED_UNARY_RUN",SOURCE_ACTUAL_CACHED_UNARY_RUN;
 "SOURCE_ACTUAL_CACHED_BINARY_RUN",SOURCE_ACTUAL_CACHED_BINARY_RUN;
 "SOURCE_ACTUAL_CACHED_EAGER_RUN",SOURCE_ACTUAL_CACHED_EAGER_RUN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED KNOT VERIFIED] %s\n%!" name)source_actual_cached_knot_theorems;;
