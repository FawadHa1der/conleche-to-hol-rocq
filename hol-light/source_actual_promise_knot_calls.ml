(* Source-only draft: not compiled or kernel checked.
   The six operational callback fields carry the cache, ordered force
   command list, complete error/success result, and force-state endpoints.
   CallsRefine is a proof predicate only. The knot file discharges every
   field by fuel induction; this predicate is never an executed guard. *)
open Con_leche;;
open Source_inference;;
open Source_cached_calls;;
open Source_cached_memo_lanes;;
open Source_actual_promise_force;;
open Source_actual_promise_state_composition;;

let source_promise_calls_INDUCT,source_promise_calls_RECURSION = define_type
 "source_promise_calls = SourcePromiseCalls
   (bool->num->kexpr->source_cached_state->source_force_state->source_force_command list->(source_error+(kexpr#source_cached_state))->source_force_state->bool)
   (num->kexpr->source_cached_state->source_force_state->source_force_command list->(source_error+(kexpr#source_cached_state))->source_force_state->bool)
   (num->kexpr->source_cached_state->source_force_state->source_force_command list->(source_error+(kexpr#source_cached_state))->source_force_state->bool)
   (num->kexpr->kexpr->source_cached_state->source_force_state->source_force_command list->(source_error+(bool#source_cached_state))->source_force_state->bool)
   (num->kexpr->kexpr->source_cached_state->source_force_state->source_force_command list->(source_error+(bool#source_cached_state))->source_force_state->bool)
   (num->kexpr->source_cached_state->source_force_state->source_force_command list->(source_error+(kexpr#source_cached_state))->source_force_state->bool)";;
let SOURCE_PROMISE_CALL_WHNFCORE = new_recursive_definition source_promise_calls_RECURSION
 `!wc w i eq eager io.source_promiseCallWhnfCore(SourcePromiseCalls wc w i eq eager io)=wc`;;
let SOURCE_PROMISE_CALL_WHNF = new_recursive_definition source_promise_calls_RECURSION
 `!wc w i eq eager io.source_promiseCallWhnf(SourcePromiseCalls wc w i eq eager io)=w`;;
let SOURCE_PROMISE_CALL_INFER = new_recursive_definition source_promise_calls_RECURSION
 `!wc w i eq eager io.source_promiseCallInfer(SourcePromiseCalls wc w i eq eager io)=i`;;
let SOURCE_PROMISE_CALL_DEFEQ = new_recursive_definition source_promise_calls_RECURSION
 `!wc w i eq eager io.source_promiseCallDefeq(SourcePromiseCalls wc w i eq eager io)=eq`;;
let SOURCE_PROMISE_CALL_EAGER = new_recursive_definition source_promise_calls_RECURSION
 `!wc w i eq eager io.source_promiseCallEager(SourcePromiseCalls wc w i eq eager io)=eager`;;
let SOURCE_PROMISE_CALL_IO = new_recursive_definition source_promise_calls_RECURSION
 `!wc w i eq eager io.source_promiseCallIO(SourcePromiseCalls wc w i eq eager io)=io`;;

let SOURCE_PROMISE_IO_VIEW = new_definition
 `source_promiseIOView r=SourcePromiseCalls(source_promiseCallWhnfCore r)(source_promiseCallWhnf r)
   (source_promiseCallIO r)(source_promiseCallDefeq r)(source_promiseCallEager r)(source_promiseCallIO r)`;;
let SOURCE_PROMISE_IO_VIEW_FIELDS = prove
 (`!r.source_promiseCallWhnfCore(source_promiseIOView r)=source_promiseCallWhnfCore r /\
   source_promiseCallWhnf(source_promiseIOView r)=source_promiseCallWhnf r /\
   source_promiseCallInfer(source_promiseIOView r)=source_promiseCallIO r /\
   source_promiseCallDefeq(source_promiseIOView r)=source_promiseCallDefeq r /\
   source_promiseCallEager(source_promiseIOView r)=source_promiseCallEager r /\
   source_promiseCallIO(source_promiseIOView r)=source_promiseCallIO r`,
  REWRITE_TAC[SOURCE_PROMISE_IO_VIEW;SOURCE_PROMISE_CALL_WHNFCORE;SOURCE_PROMISE_CALL_WHNF;
   SOURCE_PROMISE_CALL_INFER;SOURCE_PROMISE_CALL_DEFEQ;SOURCE_PROMISE_CALL_EAGER;SOURCE_PROMISE_CALL_IO]);;

let SOURCE_PROMISE_UNARY_CALL = new_recursive_definition source_memo_lane_RECURSION
 `(!cheap r.source_promiseUnaryCall(SourceMemoCore cheap)r=source_promiseCallWhnfCore r cheap) /\
  (!r.source_promiseUnaryCall SourceMemoWhnf r=source_promiseCallWhnf r) /\
  (!r.source_promiseUnaryCall SourceMemoInfer r=source_promiseCallInfer r) /\
  (!r.source_promiseUnaryCall SourceMemoIO r=source_promiseCallIO r)`;;

let SOURCE_PROMISE_CALLS_REFINE = new_definition
 `source_promiseCallsRefine size sync actual pure <=>
   (!cheap d e.source_promiseRefines size sync(source_promiseCallWhnfCore actual cheap d e)
     (\slots.source_cachedCallWhnfCore(pure slots)cheap d e)) /\
   (!d e.source_promiseRefines size sync(source_promiseCallWhnf actual d e)
     (\slots.source_cachedCallWhnf(pure slots)d e)) /\
   (!d e.source_promiseRefines size sync(source_promiseCallInfer actual d e)
     (\slots.source_cachedCallInfer(pure slots)d e)) /\
   (!d a b.source_promiseRefines size sync(source_promiseCallDefeq actual d a b)
     (\slots.source_cachedCallDefeq(pure slots)d a b)) /\
   (!d a b.source_promiseRefines size sync(source_promiseCallEager actual d a b)
     (\slots.source_cachedCallEager(pure slots)d a b)) /\
   (!d e.source_promiseRefines size sync(source_promiseCallIO actual d e)
     (\slots.source_cachedCallIO(pure slots)d e))`;;
let SOURCE_PROMISE_CALLS_REFINE_IO = prove
 (`!size sync actual pure.source_promiseCallsRefine size sync actual pure ==>
   source_promiseCallsRefine size sync(source_promiseIOView actual)
    (\slots.source_cachedIOView(pure slots))`,
  REWRITE_TAC[SOURCE_PROMISE_CALLS_REFINE;SOURCE_PROMISE_IO_VIEW_FIELDS;
   SOURCE_CACHED_IO_VIEW_FIELDS] THEN MESON_TAC[]);;
let SOURCE_PROMISE_CALLS_REFINE_UNARY = prove
 (`!size sync actual pure.source_promiseCallsRefine size sync actual pure ==>
   !lane d e.source_promiseRefines size sync(source_promiseUnaryCall lane actual d e)
    (\slots.source_cachedUnaryCall lane(pure slots)d e)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROMISE_CALLS_REFINE] THEN STRIP_TAC THEN
  MATCH_MP_TAC source_memo_lane_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_PROMISE_UNARY_CALL;SOURCE_CACHED_UNARY_CALL]);;
let SOURCE_PROMISE_CALLS_REFINE_BINARY = prove
 (`!size sync actual pure.source_promiseCallsRefine size sync actual pure ==>
   (!d a b.source_promiseRefines size sync(source_promiseCallDefeq actual d a b)
     (\slots.source_cachedCallDefeq(pure slots)d a b)) /\
   (!d a b.source_promiseRefines size sync(source_promiseCallEager actual d a b)
     (\slots.source_cachedCallEager(pure slots)d a b))`,
  REWRITE_TAC[SOURCE_PROMISE_CALLS_REFINE] THEN MESON_TAC[]);;

let source_actual_promise_knot_calls_theorems=[
 "SOURCE_PROMISE_IO_VIEW_FIELDS",SOURCE_PROMISE_IO_VIEW_FIELDS;
 "SOURCE_PROMISE_CALLS_REFINE_IO",SOURCE_PROMISE_CALLS_REFINE_IO;
 "SOURCE_PROMISE_CALLS_REFINE_UNARY",SOURCE_PROMISE_CALLS_REFINE_UNARY;
 "SOURCE_PROMISE_CALLS_REFINE_BINARY",SOURCE_PROMISE_CALLS_REFINE_BINARY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL PROMISE KNOT CALLS VERIFIED] %s\n%!" name)
 source_actual_promise_knot_calls_theorems;;
