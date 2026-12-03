(* Source-only draft: not compiled or kernel checked.
   Closed-knot consequences for complete executions. Final-snapshot
   equalities cover INL errors as well as complete INR value/cache pairs.
   Success corollaries compose the existing cached-to-original theorem;
   only its explicit environment/cache/frame premises remain.
   These statements do not assert native scheduler liveness or that a
   blocked or panicked force protocol has a completed checker result. *)
open Con_leche;;
open Source_inference;;
open Source_cached_calls;;
open Source_cached_memo_lanes;;
open Source_actual_cached_knot;;
open Source_actual_promise_force;;
open Source_actual_promise_index_reads;;
open Source_actual_promise_state_composition;;
open Source_actual_promise_knot_calls;;
open Source_actual_promise_knot;;

let SOURCE_PROMISE_KNOT_SNAPSHOT = new_definition
 `source_promiseKnotSnapshot fe size state=
   source_promiseIndex fe(source_promiseSnapshot size(source_forcePromises state))`;;

let SOURCE_ACTUAL_PROMISE_ZERO_UNARY_RUN = prove
 (`!lane mode fe size sync actor d e st before commands result after.
   source_promiseUnaryCall lane(source_actualPromiseKnot 0 mode fe size sync actor)
    d e st before commands result after <=>
   commands=[] /\ after=before /\ result=INL(MK_source_error SourceInternal SourceCoreWhnfLoopFuel)`,
  MATCH_MP_TAC source_memo_lane_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_UNARY_CALL;SOURCE_ACTUAL_PROMISE_KNOT;
   SOURCE_PROMISE_CALL_WHNFCORE;SOURCE_PROMISE_CALL_WHNF;SOURCE_PROMISE_CALL_INFER;
   SOURCE_PROMISE_CALL_IO;SOURCE_PROMISE_LIFT;SOURCE_CACHED_THROW]);;
let SOURCE_ACTUAL_PROMISE_ZERO_BINARY_RUN = prove
 (`!mode fe size sync actor d a b st before commands result after.
   (source_promiseCallDefeq(source_actualPromiseKnot 0 mode fe size sync actor)
     d a b st before commands result after <=>
    commands=[] /\ after=before /\ result=INL(MK_source_error SourceInternal SourceCoreWhnfLoopFuel)) /\
   (source_promiseCallEager(source_actualPromiseKnot 0 mode fe size sync actor)
     d a b st before commands result after <=>
    commands=[] /\ after=before /\ result=INL(MK_source_error SourceInternal SourceCoreWhnfLoopFuel))`,
  REWRITE_TAC[SOURCE_ACTUAL_PROMISE_KNOT;SOURCE_PROMISE_CALL_DEFEQ;
   SOURCE_PROMISE_CALL_EAGER;SOURCE_PROMISE_LIFT;SOURCE_CACHED_THROW]);;

let SOURCE_ACTUAL_PROMISE_UNARY_FINAL = prove
 (`!fuel mode fe size sync actor lane d e st before commands result after.
   source_forceGood before /\
   source_promiseUnaryCall lane(source_actualPromiseKnot fuel mode fe size sync actor)
    d e st before commands result after ==>
   source_forceRun size sync commands before after /\ source_forceGood after /\
   !rest final.source_forceRun size sync rest after final ==>
    source_cachedUnaryCall lane(source_actualCachedKnot fuel mode(source_promiseKnotSnapshot fe size final))
     d e st=result`,
  REWRITE_TAC[SOURCE_PROMISE_KNOT_SNAPSHOT] THEN
  MESON_TAC[SOURCE_ACTUAL_PROMISE_KNOT_UNARY_REFINES;SOURCE_PROMISE_REFINES;SOURCE_FORCE_RUN_GOOD]);;
let SOURCE_ACTUAL_PROMISE_DEFEQ_FINAL = prove
 (`!fuel mode fe size sync actor d a b st before commands result after.
   source_forceGood before /\
   source_promiseCallDefeq(source_actualPromiseKnot fuel mode fe size sync actor)
    d a b st before commands result after ==>
   source_forceRun size sync commands before after /\ source_forceGood after /\
   !rest final.source_forceRun size sync rest after final ==>
    source_cachedCallDefeq(source_actualCachedKnot fuel mode(source_promiseKnotSnapshot fe size final))
     d a b st=result`,
  REWRITE_TAC[SOURCE_PROMISE_KNOT_SNAPSHOT] THEN
  MESON_TAC[SOURCE_ACTUAL_PROMISE_KNOT_BINARY_REFINES;SOURCE_PROMISE_REFINES;SOURCE_FORCE_RUN_GOOD]);;
let SOURCE_ACTUAL_PROMISE_EAGER_FINAL = prove
 (`!fuel mode fe size sync actor d a b st before commands result after.
   source_forceGood before /\
   source_promiseCallEager(source_actualPromiseKnot fuel mode fe size sync actor)
    d a b st before commands result after ==>
   source_forceRun size sync commands before after /\ source_forceGood after /\
   !rest final.source_forceRun size sync rest after final ==>
    source_cachedCallEager(source_actualCachedKnot fuel mode(source_promiseKnotSnapshot fe size final))
     d a b st=result`,
  REWRITE_TAC[SOURCE_PROMISE_KNOT_SNAPSHOT] THEN
  MESON_TAC[SOURCE_ACTUAL_PROMISE_KNOT_BINARY_REFINES;SOURCE_PROMISE_REFINES;SOURCE_FORCE_RUN_GOOD]);;

let SOURCE_ACTUAL_PROMISE_UNARY_RUN = prove
 (`!fuel mode env fe size sync actor lane d e st before commands value next after rest final.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind(source_promiseKnotSnapshot fe size final)name=Env_find env name) /\
   (!name field.source_indexedFindProj(source_promiseKnotSnapshot fe size final)name field=Env_findProj env name field) /\
   source_cachedOK mode env st /\ source_frame d e /\ source_forceGood before /\
   source_promiseUnaryCall lane(source_actualPromiseKnot fuel mode fe size sync actor)
    d e st before commands(INR(value,next))after /\
   source_forceRun size sync rest after final ==>
   source_forceRun size sync commands before after /\ source_forceGood final /\
   source_cachedOK mode env next /\ source_frame d value /\
   ?originalFuel.source_cachedUnaryPure lane(source_pureKnot mode originalFuel)env d e=INR value`,
  MESON_TAC[SOURCE_ACTUAL_PROMISE_UNARY_FINAL;SOURCE_FORCE_RUN_GOOD;SOURCE_ACTUAL_CACHED_UNARY_RUN]);;
let SOURCE_ACTUAL_PROMISE_DEFEQ_RUN = prove
 (`!fuel mode env fe size sync actor d a b st before commands value next after rest final.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind(source_promiseKnotSnapshot fe size final)name=Env_find env name) /\
   (!name field.source_indexedFindProj(source_promiseKnotSnapshot fe size final)name field=Env_findProj env name field) /\
   source_cachedOK mode env st /\ source_frame d a /\ source_frame d b /\ source_forceGood before /\
   source_promiseCallDefeq(source_actualPromiseKnot fuel mode fe size sync actor)
    d a b st before commands(INR(value,next))after /\
   source_forceRun size sync rest after final ==>
   source_forceRun size sync commands before after /\ source_forceGood final /\
   source_cachedOK mode env next /\
   ?originalFuel.source_call_defeq(source_pureKnot mode originalFuel)env d a b=INR value`,
  MESON_TAC[SOURCE_ACTUAL_PROMISE_DEFEQ_FINAL;SOURCE_FORCE_RUN_GOOD;SOURCE_ACTUAL_CACHED_BINARY_RUN]);;
let SOURCE_ACTUAL_PROMISE_EAGER_RUN = prove
 (`!fuel mode env fe size sync actor d a b st before commands value next after rest final.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind(source_promiseKnotSnapshot fe size final)name=Env_find env name) /\
   (!name field.source_indexedFindProj(source_promiseKnotSnapshot fe size final)name field=Env_findProj env name field) /\
   source_cachedOK mode env st /\ source_frame d a /\ source_frame d b /\ source_forceGood before /\
   source_promiseCallEager(source_actualPromiseKnot fuel mode fe size sync actor)
    d a b st before commands(INR(value,next))after /\
   source_forceRun size sync rest after final ==>
   source_forceRun size sync commands before after /\ source_forceGood final /\
   source_cachedOK mode env next /\
   ?originalFuel.source_call_defeqe(source_pureKnot mode originalFuel)env d a b=INR value`,
  MESON_TAC[SOURCE_ACTUAL_PROMISE_EAGER_FINAL;SOURCE_FORCE_RUN_GOOD;SOURCE_ACTUAL_CACHED_EAGER_RUN]);;

let source_actual_promise_knot_runs_theorems=[
 "SOURCE_ACTUAL_PROMISE_ZERO_UNARY_RUN",SOURCE_ACTUAL_PROMISE_ZERO_UNARY_RUN;
 "SOURCE_ACTUAL_PROMISE_ZERO_BINARY_RUN",SOURCE_ACTUAL_PROMISE_ZERO_BINARY_RUN;
 "SOURCE_ACTUAL_PROMISE_UNARY_FINAL",SOURCE_ACTUAL_PROMISE_UNARY_FINAL;
 "SOURCE_ACTUAL_PROMISE_DEFEQ_FINAL",SOURCE_ACTUAL_PROMISE_DEFEQ_FINAL;
 "SOURCE_ACTUAL_PROMISE_EAGER_FINAL",SOURCE_ACTUAL_PROMISE_EAGER_FINAL;
 "SOURCE_ACTUAL_PROMISE_UNARY_RUN",SOURCE_ACTUAL_PROMISE_UNARY_RUN;
 "SOURCE_ACTUAL_PROMISE_DEFEQ_RUN",SOURCE_ACTUAL_PROMISE_DEFEQ_RUN;
 "SOURCE_ACTUAL_PROMISE_EAGER_RUN",SOURCE_ACTUAL_PROMISE_EAGER_RUN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL PROMISE KNOT RUNS VERIFIED] %s\n%!" name)
 source_actual_promise_knot_runs_theorems;;
