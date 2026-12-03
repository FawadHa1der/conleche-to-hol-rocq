(* Source-only draft: not compiled or kernel checked.
   The actual six-slot recursion: every recursive checker call comes
   from fuel-1, with separate ordinary/eager records and an IO view.
   Inner core/whnf/delta/lambda loop counters remain in their bodies.
   Zero uses exactly the pinned source_actualCachedKnot error tag in
   every slot; there is no memo probe before zero-fuel exhaustion.

   The final refinement has no assumed callback correctness. Its
   induction hypothesis supplies every field at smaller fuel, both at
   mode and at source_toEager mode. Completed runs retain the whole
   checker result/cache and their ordered promise-force commands. *)
open Con_leche;;
open Source_inference;;
open Source_cached_calls;;
open Source_actual_cached_knot;;
open Source_actual_promise_state_composition;;
open Source_actual_promise_core_loop;;
open Source_actual_promise_whnf_reads;;
open Source_actual_promise_infer_body;;
open Source_actual_promise_defeq_body;;
open Source_actual_promise_knot_calls;;

let SOURCE_ACTUAL_PROMISE_KNOT = new_recursive_definition num_RECURSION
 `(!mode fe size sync actor.source_actualPromiseKnot 0 mode fe size sync actor=SourcePromiseCalls
    (\cheap d e.source_promiseLift(source_cachedThrow(MK_source_error SourceInternal SourceCoreWhnfLoopFuel)))
    (\d e.source_promiseLift(source_cachedThrow(MK_source_error SourceInternal SourceCoreWhnfLoopFuel)))
    (\d e.source_promiseLift(source_cachedThrow(MK_source_error SourceInternal SourceCoreWhnfLoopFuel)))
    (\d a b.source_promiseLift(source_cachedThrow(MK_source_error SourceInternal SourceCoreWhnfLoopFuel)))
    (\d a b.source_promiseLift(source_cachedThrow(MK_source_error SourceInternal SourceCoreWhnfLoopFuel)))
    (\d e.source_promiseLift(source_cachedThrow(MK_source_error SourceInternal SourceCoreWhnfLoopFuel)))) /\
  (!fuel mode fe size sync actor.source_actualPromiseKnot(SUC fuel)mode fe size sync actor=
    let prev=source_actualPromiseKnot fuel mode fe size sync actor in
    let eagerPrev=source_actualPromiseKnot fuel(source_toEager mode)fe size sync actor in
    let ioPrev=source_promiseIOView prev in
    SourcePromiseCalls
     (\cheap.source_promiseMemoUnary(SourceMemoCore cheap)
       (source_promiseCoreBody mode fe size sync actor
        (source_promiseCallIO prev)(source_promiseCallWhnf prev)(source_promiseCallInfer prev)
        (source_promiseCallDefeq prev)(source_promiseCallWhnfCore prev)cheap))
     (source_promiseMemoUnary SourceMemoWhnf
       (source_promiseWhnfBody fe size sync actor(source_promiseCallWhnfCore prev)(source_promiseCallWhnf prev)))
     (source_promiseMemoUnary SourceMemoInfer
       (source_promiseInferBody fe size sync actor(source_promiseCallInfer prev)(source_promiseCallWhnf prev)
        (source_promiseCallDefeq prev)(source_promiseCallEager prev)))
     (source_promiseDefeqMemo mode fe size sync actor
       (source_promiseCallWhnfCore prev)(source_promiseCallWhnf prev)(source_promiseCallInfer prev)
       (source_promiseCallIO prev)(source_promiseCallDefeq prev))
     (source_promiseDefeqEagerBody mode fe size sync actor
       (source_promiseCallWhnfCore eagerPrev)(source_promiseCallWhnf eagerPrev)(source_promiseCallInfer eagerPrev)
       (source_promiseCallIO eagerPrev)(source_promiseCallDefeq eagerPrev))
     (source_promiseMemoUnary SourceMemoIO
       (source_promiseInferIOBody fe size sync actor(source_promiseCallInfer ioPrev)(source_promiseCallWhnf ioPrev)
        (source_promiseCallDefeq ioPrev)(source_promiseCallEager ioPrev))))`;;

let SOURCE_ACTUAL_PROMISE_KNOT_REFINES = prove
 (`!fuel mode fe size sync actor.source_promiseCallsRefine size sync
   (source_actualPromiseKnot fuel mode fe size sync actor)
   (\slots.source_actualCachedKnot fuel mode(source_promiseIndex fe slots))`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_PROMISE_CALLS_REFINE;SOURCE_ACTUAL_PROMISE_KNOT;SOURCE_ACTUAL_CACHED_KNOT;
     SOURCE_PROMISE_CALL_WHNFCORE;SOURCE_PROMISE_CALL_WHNF;SOURCE_PROMISE_CALL_INFER;
     SOURCE_PROMISE_CALL_DEFEQ;SOURCE_PROMISE_CALL_EAGER;SOURCE_PROMISE_CALL_IO;
     SOURCE_CACHED_CALL_WHNFCORE;SOURCE_CACHED_CALL_WHNF;SOURCE_CACHED_CALL_INFER;
     SOURCE_CACHED_CALL_DEFEQ;SOURCE_CACHED_CALL_EAGER;SOURCE_CACHED_CALL_IO;
     SOURCE_PROMISE_LIFT_REFINES];ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `source_promiseCallsRefine size sync
     (source_actualPromiseKnot n mode fe size sync actor)
     (\slots.source_actualCachedKnot n mode(source_promiseIndex fe slots)) /\
    source_promiseCallsRefine size sync
     (source_actualPromiseKnot n(source_toEager mode)fe size sync actor)
     (\slots.source_actualCachedKnot n(source_toEager mode)(source_promiseIndex fe slots))`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_PROMISE_CALLS_REFINE;SOURCE_ACTUAL_PROMISE_KNOT;LET_DEF;LET_END_DEF;
   SOURCE_PROMISE_CALL_WHNFCORE;SOURCE_PROMISE_CALL_WHNF;SOURCE_PROMISE_CALL_INFER;
   SOURCE_PROMISE_CALL_DEFEQ;SOURCE_PROMISE_CALL_EAGER;SOURCE_PROMISE_CALL_IO;
   SOURCE_PROMISE_IO_VIEW_FIELDS;SOURCE_ACTUAL_CACHED_KNOT;
   SOURCE_CACHED_CALL_WHNFCORE;SOURCE_CACHED_CALL_WHNF;SOURCE_CACHED_CALL_INFER;
   SOURCE_CACHED_CALL_DEFEQ;SOURCE_CACHED_CALL_EAGER;SOURCE_CACHED_CALL_IO] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC SOURCE_PROMISE_MEMO_CORE_REFINES THEN
    ASM_MESON_TAC[SOURCE_PROMISE_CALLS_REFINE];
    REPEAT GEN_TAC THEN MATCH_MP_TAC SOURCE_PROMISE_MEMO_WHNF_REFINES THEN
    ASM_MESON_TAC[SOURCE_PROMISE_CALLS_REFINE];
    REPEAT GEN_TAC THEN MATCH_MP_TAC SOURCE_PROMISE_MEMO_INFER_BODY_REFINES THEN
    ASM_MESON_TAC[SOURCE_PROMISE_CALLS_REFINE];
    REPEAT GEN_TAC THEN MATCH_MP_TAC SOURCE_PROMISE_DEFEQ_MEMO_REFINES THEN
    ASM_MESON_TAC[SOURCE_PROMISE_CALLS_REFINE];
    REPEAT GEN_TAC THEN MATCH_MP_TAC SOURCE_PROMISE_DEFEQ_EAGER_BODY_REFINES THEN
    ASM_MESON_TAC[SOURCE_PROMISE_CALLS_REFINE];
    REPEAT GEN_TAC THEN MATCH_MP_TAC SOURCE_PROMISE_MEMO_INFER_IO_BODY_REFINES THEN
    ASM_MESON_TAC[SOURCE_PROMISE_CALLS_REFINE]]);;

let SOURCE_ACTUAL_PROMISE_KNOT_IO_VIEW_REFINES = prove
 (`!fuel mode fe size sync actor.source_promiseCallsRefine size sync
   (source_promiseIOView(source_actualPromiseKnot fuel mode fe size sync actor))
   (\slots.source_cachedIOView(source_actualCachedKnot fuel mode(source_promiseIndex fe slots)))`,
  MESON_TAC[SOURCE_PROMISE_CALLS_REFINE_IO;SOURCE_ACTUAL_PROMISE_KNOT_REFINES]);;
let SOURCE_ACTUAL_PROMISE_KNOT_UNARY_REFINES = prove
 (`!fuel mode fe size sync actor lane d e.source_promiseRefines size sync
   (source_promiseUnaryCall lane(source_actualPromiseKnot fuel mode fe size sync actor)d e)
   (\slots.source_cachedUnaryCall lane(source_actualCachedKnot fuel mode(source_promiseIndex fe slots))d e)`,
  MESON_TAC[SOURCE_PROMISE_CALLS_REFINE_UNARY;SOURCE_ACTUAL_PROMISE_KNOT_REFINES]);;
let SOURCE_ACTUAL_PROMISE_KNOT_BINARY_REFINES = prove
 (`!fuel mode fe size sync actor.
   (!d a b.source_promiseRefines size sync
     (source_promiseCallDefeq(source_actualPromiseKnot fuel mode fe size sync actor)d a b)
     (\slots.source_cachedCallDefeq(source_actualCachedKnot fuel mode(source_promiseIndex fe slots))d a b)) /\
   (!d a b.source_promiseRefines size sync
     (source_promiseCallEager(source_actualPromiseKnot fuel mode fe size sync actor)d a b)
     (\slots.source_cachedCallEager(source_actualCachedKnot fuel mode(source_promiseIndex fe slots))d a b))`,
  MESON_TAC[SOURCE_PROMISE_CALLS_REFINE_BINARY;SOURCE_ACTUAL_PROMISE_KNOT_REFINES]);;

let source_actual_promise_knot_theorems=[
 "SOURCE_ACTUAL_PROMISE_KNOT_REFINES",SOURCE_ACTUAL_PROMISE_KNOT_REFINES;
 "SOURCE_ACTUAL_PROMISE_KNOT_IO_VIEW_REFINES",SOURCE_ACTUAL_PROMISE_KNOT_IO_VIEW_REFINES;
 "SOURCE_ACTUAL_PROMISE_KNOT_UNARY_REFINES",SOURCE_ACTUAL_PROMISE_KNOT_UNARY_REFINES;
 "SOURCE_ACTUAL_PROMISE_KNOT_BINARY_REFINES",SOURCE_ACTUAL_PROMISE_KNOT_BINARY_REFINES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL PROMISE KNOT VERIFIED] %s\n%!" name)
 source_actual_promise_knot_theorems;;
