(* CoreC.CoreFnsI and StateT at the extensional CState already ported.
   The indexed environment is captured when a knot is tied, as upstream. *)
open Con_leche;;
open Source_inference;;
open Source_lambda;;
open Source_cached_control;;
open Source_cached_memo_lanes;;
let source_cached_calls_INDUCT,source_cached_calls_RECURSION = define_type
 "source_cached_calls = SourceCachedCalls
   (bool->num->kexpr->source_cached_state->source_error+(kexpr#source_cached_state))
   (num->kexpr->source_cached_state->source_error+(kexpr#source_cached_state))
   (num->kexpr->source_cached_state->source_error+(kexpr#source_cached_state))
   (num->kexpr->kexpr->source_cached_state->source_error+(bool#source_cached_state))
   (num->kexpr->kexpr->source_cached_state->source_error+(bool#source_cached_state))
   (num->kexpr->source_cached_state->source_error+(kexpr#source_cached_state))";;
let SOURCE_CACHED_CALL_WHNFCORE = new_recursive_definition source_cached_calls_RECURSION
 `!wc w i eq eager io. source_cachedCallWhnfCore(SourceCachedCalls wc w i eq eager io)=wc`;;
let SOURCE_CACHED_CALL_WHNF = new_recursive_definition source_cached_calls_RECURSION
 `!wc w i eq eager io. source_cachedCallWhnf(SourceCachedCalls wc w i eq eager io)=w`;;
let SOURCE_CACHED_CALL_INFER = new_recursive_definition source_cached_calls_RECURSION
 `!wc w i eq eager io. source_cachedCallInfer(SourceCachedCalls wc w i eq eager io)=i`;;
let SOURCE_CACHED_CALL_DEFEQ = new_recursive_definition source_cached_calls_RECURSION
 `!wc w i eq eager io. source_cachedCallDefeq(SourceCachedCalls wc w i eq eager io)=eq`;;
let SOURCE_CACHED_CALL_EAGER = new_recursive_definition source_cached_calls_RECURSION
 `!wc w i eq eager io. source_cachedCallEager(SourceCachedCalls wc w i eq eager io)=eager`;;
let SOURCE_CACHED_CALL_IO = new_recursive_definition source_cached_calls_RECURSION
 `!wc w i eq eager io. source_cachedCallIO(SourceCachedCalls wc w i eq eager io)=io`;;
let SOURCE_CACHED_IO_VIEW = new_definition
 `source_cachedIOView r=SourceCachedCalls(source_cachedCallWhnfCore r)(source_cachedCallWhnf r)
   (source_cachedCallIO r)(source_cachedCallDefeq r)(source_cachedCallEager r)(source_cachedCallIO r)`;;
let SOURCE_CACHED_UNARY_CALL = new_recursive_definition source_memo_lane_RECURSION
 `(!cheap r. source_cachedUnaryCall(SourceMemoCore cheap)r=source_cachedCallWhnfCore r cheap) /\
  (!r. source_cachedUnaryCall SourceMemoWhnf r=source_cachedCallWhnf r) /\
  (!r. source_cachedUnaryCall SourceMemoInfer r=source_cachedCallInfer r) /\
  (!r. source_cachedUnaryCall SourceMemoIO r=source_cachedCallIO r)`;;
let SOURCE_CACHED_PURE = new_definition
 `source_cachedPure(value:A)(st:source_cached_state)=INR(value,st):source_error+(A#source_cached_state)`;;
let SOURCE_CACHED_THROW = new_definition
 `source_cachedThrow err(st:source_cached_state)=INL err:source_error+(A#source_cached_state)`;;
let SOURCE_CACHED_BIND = new_definition
 `source_cachedBind
   (first:source_cached_state->source_error+(A#source_cached_state))
   (next:A->source_cached_state->source_error+(B#source_cached_state)) st=
   source_bind(first st)(\answer. next(FST answer)(SND answer))`;;
let SOURCE_CACHED_BIND_RUN = prove
 (`!first:source_cached_state->source_error+(A#source_cached_state).
   !next:A->source_cached_state->source_error+(B#source_cached_state). !st value out.
   source_cachedBind first next st=INR(value,out) <=>
   ?middle interim. first st=INR(middle,interim) /\ next middle interim=INR(value,out)`,
  REWRITE_TAC[SOURCE_CACHED_BIND;SOURCE_BIND_SUCCESS] THEN MESON_TAC[PAIR;FST;SND]);;
let SOURCE_CACHED_PURE_RUN = prove
 (`!value:A. !st answer next.
   source_cachedPure value st=INR(answer,next) <=> answer=value /\ next=st`,
  REWRITE_TAC[SOURCE_CACHED_PURE;injectivity "sum";PAIR_EQ] THEN MESON_TAC[]);;
let SOURCE_CACHED_THROW_NO_RUN = prove
 (`!err:source_error. !st:source_cached_state. !value:A. !next.
   ~(source_cachedThrow err st=INR(value,next))`,
  REWRITE_TAC[SOURCE_CACHED_THROW;distinctness "sum"]);;
let SOURCE_CACHED_IO_VIEW_FIELDS = prove
 (`!r. source_cachedCallWhnfCore(source_cachedIOView r)=source_cachedCallWhnfCore r /\
   source_cachedCallWhnf(source_cachedIOView r)=source_cachedCallWhnf r /\
   source_cachedCallInfer(source_cachedIOView r)=source_cachedCallIO r /\
   source_cachedCallDefeq(source_cachedIOView r)=source_cachedCallDefeq r /\
   source_cachedCallEager(source_cachedIOView r)=source_cachedCallEager r /\
   source_cachedCallIO(source_cachedIOView r)=source_cachedCallIO r`,
  REWRITE_TAC[SOURCE_CACHED_IO_VIEW;SOURCE_CACHED_CALL_WHNFCORE;SOURCE_CACHED_CALL_WHNF;
   SOURCE_CACHED_CALL_INFER;SOURCE_CACHED_CALL_DEFEQ;SOURCE_CACHED_CALL_EAGER;SOURCE_CACHED_CALL_IO]);;
let source_cached_calls_theorems=[
 "SOURCE_CACHED_BIND_RUN",SOURCE_CACHED_BIND_RUN;
 "SOURCE_CACHED_PURE_RUN",SOURCE_CACHED_PURE_RUN;
 "SOURCE_CACHED_THROW_NO_RUN",SOURCE_CACHED_THROW_NO_RUN;
 "SOURCE_CACHED_IO_VIEW_FIELDS",SOURCE_CACHED_IO_VIEW_FIELDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED CALLS VERIFIED] %s\n%!" name)source_cached_calls_theorems;;
