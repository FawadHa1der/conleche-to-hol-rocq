(* Source-only draft: not compiled or kernel checked.
   The actual equality loop counters and internal exhaustion error are
   unchanged. Native arithmetic stays behind the eager/closed guard;
   projection comparison preserves each fallback to the original pair. *)
open Con_leche;;
open Source_inference;;
open Source_defeq_body;;
open Source_cached_calls;;
open Source_cached_delta_loops;;
open Source_actual_promise_state_composition;;
open Source_actual_promise_whnf_reads;;
open Source_actual_promise_projection_reads;;
open Source_actual_promise_infer_body_reads;;
open Source_actual_promise_defeq_body_ops;;
open Source_actual_promise_defeq_body_delta;;

let SOURCE_PROMISE_DEFEQ_LAZY_DELTA_REDUCTION = new_recursive_definition num_RECURSION
 `(!mode fe size sync actor core wh infer eq d a b.
    source_promiseDefeqLazyDeltaReduction 0 mode fe size sync actor core wh infer eq d a b=
     source_promiseLift(source_cachedThrow(MK_source_error SourceInternal SourceCoreWhnfLoopFuel))) /\
  (!n mode fe size sync actor core wh infer eq d a b.
    source_promiseDefeqLazyDeltaReduction(SUC n)mode fe size sync actor core wh infer eq d a b=
     source_promiseBind(source_promiseDefeqOffset eq d a b)(\off.match off with
      SOME v->source_promiseLift(source_cachedPure(SourceLazyVerdict v)) | NONE->
       source_promiseBind(if source_eagerMode mode \/ (source_fvarRange a=0 /\ source_fvarRange b=0)
        then source_promiseReduceNat fe size sync actor wh d a else source_promiseLift(source_cachedPure NONE))
        (\an.match an with
         SOME a2->source_promiseBind(eq d a2 b)(\v.source_promiseLift(source_cachedPure(SourceLazyVerdict v)))
        | NONE->source_promiseBind(if source_eagerMode mode \/ (source_fvarRange a=0 /\ source_fvarRange b=0)
          then source_promiseReduceNat fe size sync actor wh d b else source_promiseLift(source_cachedPure NONE))
          (\bn.match bn with
           SOME b2->source_promiseBind(eq d a b2)(\v.source_promiseLift(source_cachedPure(SourceLazyVerdict v)))
          | NONE->source_promiseBind(source_promiseDefeqLazyDeltaStep mode fe size sync actor core infer eq d a b)
            (\q.match q with
             SourceDeltaCont a2 b2->source_promiseDefeqLazyDeltaReduction n mode fe size sync actor core wh infer eq d a2 b2
            | SourceDeltaEq->source_promiseLift(source_cachedPure(SourceLazyVerdict T))
            | SourceDeltaDiff->source_promiseLift(source_cachedPure(SourceLazyVerdict F))
            | SourceDeltaUnknown->source_promiseLift(source_cachedPure(SourceLazyStuck a b)))))))`;;
let SOURCE_PROMISE_DEFEQ_LAZY_DELTA_REDUCTION_REFINES = prove
 (`!n mode fe size sync actor core wh infer eq r.
   (!cheap d e.source_promiseRefines size sync(core cheap d e)(\slots.source_cachedCallWhnfCore(r slots)cheap d e)) /\
   (!d e.source_promiseRefines size sync(wh d e)(\slots.source_cachedCallWhnf(r slots)d e)) /\
   (!d e.source_promiseRefines size sync(infer d e)(\slots.source_cachedCallInfer(r slots)d e)) /\
   (!d x y.source_promiseRefines size sync(eq d x y)(\slots.source_cachedCallDefeq(r slots)d x y)) ==>
   !d a b.source_promiseRefines size sync
    (source_promiseDefeqLazyDeltaReduction n mode fe size sync actor core wh infer eq d a b)
    (\slots.source_cachedLazyDeltaReduction n mode(r slots)(source_promiseIndex fe slots)d a b)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_DEFEQ_LAZY_DELTA_REDUCTION;SOURCE_CACHED_LAZY_DELTA_REDUCTION] THEN
  source_promise_infer_read_tac[SOURCE_PROMISE_DEFEQ_OFFSET_REFINES;
   SOURCE_PROMISE_REDUCE_NAT_REFINES;SOURCE_PROMISE_DEFEQ_LAZY_DELTA_STEP_REFINES]);;

let SOURCE_PROMISE_DEFEQ_LAZY_DELTA_PROJ_REDUCTION = new_recursive_definition num_RECURSION
 `(!mode fe size sync actor core wh infer eq d sn i a b.
    source_promiseDefeqLazyDeltaProjReduction 0 mode fe size sync actor core wh infer eq d sn i a b=
     source_promiseLift(source_cachedThrow(MK_source_error SourceInternal SourceCoreWhnfLoopFuel))) /\
  (!n mode fe size sync actor core wh infer eq d sn i a b.
    source_promiseDefeqLazyDeltaProjReduction(SUC n)mode fe size sync actor core wh infer eq d sn i a b=
     source_promiseBind(source_promiseDefeqLazyDeltaStep mode fe size sync actor core infer eq d a b)
      (\q.match q with
       SourceDeltaCont a2 b2->source_promiseDefeqLazyDeltaProjReduction n mode fe size sync actor core wh infer eq d sn i a2 b2
      | SourceDeltaEq->source_promiseLift(source_cachedPure T)
      | _->source_promiseBind(source_promiseReduceProjection mode fe size sync actor wh d sn i a)(\left.
        match left with SOME x->
         source_promiseBind(source_promiseReduceProjection mode fe size sync actor wh d sn i b)(\right.
          match right with SOME y->eq d x y | NONE->eq d a b)
        | NONE->eq d a b)))`;;
let SOURCE_PROMISE_DEFEQ_LAZY_DELTA_PROJ_REDUCTION_REFINES = prove
 (`!n mode fe size sync actor core wh infer eq r.
   (!cheap d e.source_promiseRefines size sync(core cheap d e)(\slots.source_cachedCallWhnfCore(r slots)cheap d e)) /\
   (!d e.source_promiseRefines size sync(wh d e)(\slots.source_cachedCallWhnf(r slots)d e)) /\
   (!d e.source_promiseRefines size sync(infer d e)(\slots.source_cachedCallInfer(r slots)d e)) /\
   (!d x y.source_promiseRefines size sync(eq d x y)(\slots.source_cachedCallDefeq(r slots)d x y)) ==>
   !d sn i a b.source_promiseRefines size sync
    (source_promiseDefeqLazyDeltaProjReduction n mode fe size sync actor core wh infer eq d sn i a b)
    (\slots.source_cachedLazyDeltaProjReduction n mode(r slots)(source_promiseIndex fe slots)d sn i a b)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_DEFEQ_LAZY_DELTA_PROJ_REDUCTION;SOURCE_CACHED_LAZY_DELTA_PROJ_REDUCTION] THEN
  source_promise_infer_read_tac[SOURCE_PROMISE_DEFEQ_LAZY_DELTA_STEP_REFINES;
   SOURCE_PROMISE_REDUCE_PROJECTION_REFINES]);;

let SOURCE_PROMISE_DEFEQ_PROJ_PAIR = new_definition
 `source_promiseDefeqProjPair mode fe size sync actor core wh infer eq d a b=
   match a,b with EProj s1 i1 e1,EProj s2 i2 e2->
    if s1=s2 /\ i1=i2 then
     source_promiseDefeqLazyDeltaProjReduction source_defeqLoopFuel mode fe size sync actor core wh infer eq d s1 i1 e1 e2
    else source_promiseLift(source_cachedPure F)
   | _->source_promiseLift(source_cachedPure F)`;;
let SOURCE_PROMISE_DEFEQ_PROJ_PAIR_REFINES = prove
 (`!mode fe size sync actor core wh infer eq r d a b.
   (!cheap d e.source_promiseRefines size sync(core cheap d e)(\slots.source_cachedCallWhnfCore(r slots)cheap d e)) /\
   (!d e.source_promiseRefines size sync(wh d e)(\slots.source_cachedCallWhnf(r slots)d e)) /\
   (!d e.source_promiseRefines size sync(infer d e)(\slots.source_cachedCallInfer(r slots)d e)) /\
   (!d x y.source_promiseRefines size sync(eq d x y)(\slots.source_cachedCallDefeq(r slots)d x y)) ==>
   source_promiseRefines size sync
    (source_promiseDefeqProjPair mode fe size sync actor core wh infer eq d a b)
    (\slots.source_cachedDefeqProjPair mode(r slots)(source_promiseIndex fe slots)d a b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_DEFEQ_PROJ_PAIR;SOURCE_CACHED_DEFEQ_PROJ_PAIR] THEN
  source_promise_infer_read_tac[SOURCE_PROMISE_DEFEQ_LAZY_DELTA_PROJ_REDUCTION_REFINES]);;

let source_actual_promise_defeq_body_loops_theorems=[
 "SOURCE_PROMISE_DEFEQ_LAZY_DELTA_REDUCTION_REFINES",SOURCE_PROMISE_DEFEQ_LAZY_DELTA_REDUCTION_REFINES;
 "SOURCE_PROMISE_DEFEQ_LAZY_DELTA_PROJ_REDUCTION_REFINES",SOURCE_PROMISE_DEFEQ_LAZY_DELTA_PROJ_REDUCTION_REFINES;
 "SOURCE_PROMISE_DEFEQ_PROJ_PAIR_REFINES",SOURCE_PROMISE_DEFEQ_PROJ_PAIR_REFINES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL PROMISE DEFEQ LOOPS VERIFIED] %s\n%!" name)
 source_actual_promise_defeq_body_loops_theorems;;
