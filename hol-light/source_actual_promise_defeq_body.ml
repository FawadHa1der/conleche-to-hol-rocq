(* Source-only draft: not compiled or kernel checked.
   Complete logical-view bodies for CoreC.defeqStuckI/defeqBodyI, plus
   their actual binary-memo and eager-cache scope. Recursive callbacks
   are precisely the established core/whnf/infer/infer-only/defeq slots.
   The eager body expects those slots at the previous eager-mode knot
   level; it does not reuse ordinary-mode callbacks by assumption.

   Every final-snapshot refinement below compares the whole error or
   success/cache result and retains ordered force commands. No theorem
   here ties the six-slot knot or certifies the native scheduler. *)
open Con_leche;;
open Source_inference;;
open Source_constants;;
open Source_cached_calls;;
open Source_cached_comparison_lists;;
open Source_cached_equality_body;;
open Source_cached_memo_wrappers;;
open Source_actual_promise_state_composition;;
open Source_actual_promise_projection_reads;;
open Source_actual_promise_infer_body_reads;;
open Source_actual_promise_iota_firing;;
open Source_actual_promise_defeq_body_ops;;
open Source_actual_promise_defeq_body_fast_prop;;
open Source_actual_promise_defeq_body_structural;;
open Source_actual_promise_defeq_body_loops;;

let SOURCE_PROMISE_DEFEQ_STRING_READY = new_definition
 `source_promiseDefeqStringReady fe size sync actor c=
   if c=stringOfListName then source_promiseGuardList source_promiseStringGuards fe size sync actor
   else source_promiseLift(source_cachedPure F)`;;
let SOURCE_PROMISE_DEFEQ_STRING_READY_REFINES = prove
 (`!fe size sync actor c.source_promiseRefines size sync
   (source_promiseDefeqStringReady fe size sync actor c)
   (\slots.source_cachedPure(c=stringOfListName /\ source_indexedStrSupported(source_promiseIndex fe slots)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROMISE_DEFEQ_STRING_READY] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SOURCE_PROMISE_LIFT_REFINES;SOURCE_PROMISE_STRING_SUPPORTED_REFINES]);;

let SOURCE_PROMISE_DEFEQ_STUCK = new_definition
 `source_promiseDefeqStuck mode fe size sync actor infer io wh eq d a b=match a,b with
   ELit(LitStr s),EApp(EConst c [])x->
    source_promiseBind(source_promiseDefeqStringReady fe size sync actor c)(\good.
     if good then eq d(strLitToConstructor s)b
     else source_promiseDefeqStuckIrrel fe size sync actor io wh eq d a b)
  | EApp(EConst c [])x,ELit(LitStr s)->
    source_promiseBind(source_promiseDefeqStringReady fe size sync actor c)(\good.
     if good then eq d a(strLitToConstructor s)
     else source_promiseDefeqStuckIrrel fe size sync actor io wh eq d a b)
  | EFVar i ty,EFVar j ty2->if i=j then source_promiseLift(source_cachedPure T)
    else source_promiseDefeqStuckIrrel fe size sync actor io wh eq d a b
  | EConst c us,EConst c2 vs->if c=c2 then
     source_promiseBind(source_promiseLift(source_cachedEquivList us vs))(\levels.
      source_promiseBind(source_promiseLift(source_cachedLiftFueled SourceUniverseMismatch levels))
       (\same.if same then source_promiseLift(source_cachedPure T)
        else source_promiseDefeqStuckIrrel fe size sync actor io wh eq d a b))
    else source_promiseDefeqStuckIrrel fe size sync actor io wh eq d a b
  | EApp f x,EApp g y->if LENGTH(getAppArgs a)=LENGTH(getAppArgs b) then
     source_promiseBind(eq d(getAppFn a)(getAppFn b))(\eh.if eh then
      source_promiseBind(source_promiseDefeqList(getAppArgs a)eq d(getAppArgs b))
       (\es.if es then source_promiseLift(source_cachedPure T)
        else source_promiseDefeqStuckIrrel fe size sync actor io wh eq d a b)
      else source_promiseDefeqStuckIrrel fe size sync actor io wh eq d a b)
    else source_promiseDefeqStuckIrrel fe size sync actor io wh eq d a b
  | ELam A body,_->source_promiseBind(source_promiseDefeqEtaCert mode infer io wh eq d A body b)
     (\ok.if ok then source_promiseLift(source_cachedPure T)
      else source_promiseDefeqStuckIrrel fe size sync actor io wh eq d a b)
  | _,ELam A body->source_promiseBind(source_promiseDefeqEtaCert mode infer io wh eq d A body a)
     (\ok.if ok then source_promiseLift(source_cachedPure T)
      else source_promiseDefeqStuckIrrel fe size sync actor io wh eq d a b)
  | _->source_promiseDefeqStuckIrrel fe size sync actor io wh eq d a b`;;
let SOURCE_PROMISE_DEFEQ_STUCK_REFINES = prove
 (`!mode fe size sync actor infer io wh eq r d a b.
   (!d e.source_promiseRefines size sync(infer d e)(\slots.source_cachedCallInfer(r slots)d e)) /\
   (!d e.source_promiseRefines size sync(io d e)(\slots.source_cachedCallIO(r slots)d e)) /\
   (!d e.source_promiseRefines size sync(wh d e)(\slots.source_cachedCallWhnf(r slots)d e)) /\
   (!d x y.source_promiseRefines size sync(eq d x y)(\slots.source_cachedCallDefeq(r slots)d x y)) ==>
   source_promiseRefines size sync
    (source_promiseDefeqStuck mode fe size sync actor infer io wh eq d a b)
    (\slots.source_cachedDefeqStuck mode(r slots)(source_promiseIndex fe slots)d a b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_DEFEQ_STUCK;SOURCE_CACHED_DEFEQ_STUCK] THEN
  source_promise_infer_read_tac[SOURCE_PROMISE_DEFEQ_STRING_READY_REFINES;
   SOURCE_PROMISE_DEFEQ_STUCK_IRREL_REFINES;SOURCE_PROMISE_DEFEQ_LIST_REFINES;
   SOURCE_PROMISE_DEFEQ_ETA_CERT_REFINES]);;

let SOURCE_PROMISE_DEFEQ_BODY = new_definition
 `source_promiseDefeqBody mode fe size sync actor core wh infer io eq d a b=
   if a=b then source_promiseLift(source_cachedPure T) else
    source_promiseBind(if source_isBoolTrue b /\ (source_eagerMode mode \/ source_fvarRange a=0)
     then source_promiseDefeqBoolTrue wh d a else source_promiseLift(source_cachedPure F))
     (\bt.if bt then source_promiseLift(source_cachedPure T) else
      source_promiseBind(source_promiseDefeqQuick mode infer eq d a b)(\q.
       match q with SOME v->source_promiseLift(source_cachedPure v) | NONE->
        source_promiseBind(source_promiseDefeqPropIrrel fe size sync actor io wh d a b)(\pi.
         if pi then source_promiseLift(source_cachedPure T) else
          source_promiseBind(core T d a)(\a0.source_promiseBind(core T d b)(\b0.
           source_promiseBind(source_promiseDefeqQuick mode infer eq d a0 b0)(\q0.
            match q0 with SOME v->source_promiseLift(source_cachedPure v) | NONE->
             source_promiseBind(source_promiseDefeqLazyDeltaReduction source_defeqLoopFuel mode fe size sync actor core wh infer eq d a0 b0)
              (\lazy.match lazy with SourceLazyVerdict v->source_promiseLift(source_cachedPure v)
               | SourceLazyStuck a1 b1->
                source_promiseBind(source_promiseDefeqProjPair mode fe size sync actor core wh infer eq d a1 b1)
                 (\pp.if pp then source_promiseLift(source_cachedPure T) else
                  if ~source_headIsProj a1 /\ ~source_headIsProj b1 then
                   source_promiseDefeqStuck mode fe size sync actor infer io wh eq d a1 b1 else
                    source_promiseBind(core F d a1)(\a2.source_promiseBind(core F d b1)(\b2.
                     if a2=a1 /\ b2=b1 then source_promiseDefeqStuck mode fe size sync actor infer io wh eq d a1 b1
                     else eq d a2 b2))))))))))`;;
let SOURCE_PROMISE_DEFEQ_BODY_REFINES = prove
 (`!mode fe size sync actor core wh infer io eq r d a b.
   (!cheap d e.source_promiseRefines size sync(core cheap d e)(\slots.source_cachedCallWhnfCore(r slots)cheap d e)) /\
   (!d e.source_promiseRefines size sync(wh d e)(\slots.source_cachedCallWhnf(r slots)d e)) /\
   (!d e.source_promiseRefines size sync(infer d e)(\slots.source_cachedCallInfer(r slots)d e)) /\
   (!d e.source_promiseRefines size sync(io d e)(\slots.source_cachedCallIO(r slots)d e)) /\
   (!d x y.source_promiseRefines size sync(eq d x y)(\slots.source_cachedCallDefeq(r slots)d x y)) ==>
   source_promiseRefines size sync
    (source_promiseDefeqBody mode fe size sync actor core wh infer io eq d a b)
    (\slots.source_cachedDefeqBody mode(r slots)(source_promiseIndex fe slots)d a b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_DEFEQ_BODY;SOURCE_CACHED_DEFEQ_BODY] THEN
  source_promise_infer_read_tac[SOURCE_PROMISE_DEFEQ_BOOL_TRUE_REFINES;
   SOURCE_PROMISE_DEFEQ_QUICK_REFINES;SOURCE_PROMISE_DEFEQ_PROP_IRREL_REFINES;
   SOURCE_PROMISE_DEFEQ_LAZY_DELTA_REDUCTION_REFINES;SOURCE_PROMISE_DEFEQ_PROJ_PAIR_REFINES;
   SOURCE_PROMISE_DEFEQ_STUCK_REFINES]);;

let SOURCE_PROMISE_DEFEQ_MEMO = new_definition
 `source_promiseDefeqMemo mode fe size sync actor core wh infer io eq d a b=
   source_promiseMemoBinary(source_promiseDefeqBody mode fe size sync actor core wh infer io eq)d a b`;;
let SOURCE_PROMISE_DEFEQ_MEMO_REFINES = prove
 (`!mode fe size sync actor core wh infer io eq r d a b.
   (!cheap d e.source_promiseRefines size sync(core cheap d e)(\slots.source_cachedCallWhnfCore(r slots)cheap d e)) /\
   (!d e.source_promiseRefines size sync(wh d e)(\slots.source_cachedCallWhnf(r slots)d e)) /\
   (!d e.source_promiseRefines size sync(infer d e)(\slots.source_cachedCallInfer(r slots)d e)) /\
   (!d e.source_promiseRefines size sync(io d e)(\slots.source_cachedCallIO(r slots)d e)) /\
   (!d x y.source_promiseRefines size sync(eq d x y)(\slots.source_cachedCallDefeq(r slots)d x y)) ==>
   source_promiseRefines size sync
    (source_promiseDefeqMemo mode fe size sync actor core wh infer io eq d a b)
    (\slots.source_cachedMemoBinary(source_cachedDefeqBody mode(r slots)(source_promiseIndex fe slots))d a b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_PROMISE_DEFEQ_MEMO] THEN
  MATCH_MP_TAC SOURCE_PROMISE_MEMO_BINARY_REFINES THEN
  MATCH_MP_TAC SOURCE_PROMISE_DEFEQ_BODY_REFINES THEN ASM_REWRITE_TAC[]);;

let SOURCE_PROMISE_DEFEQ_EAGER_BODY = new_definition
 `source_promiseDefeqEagerBody mode fe size sync actor core wh infer io eq d a b=
   source_promiseWithEager mode
    (source_promiseDefeqMemo(source_toEager mode)fe size sync actor core wh infer io eq d a b)`;;
let SOURCE_PROMISE_DEFEQ_EAGER_BODY_REFINES = prove
 (`!mode fe size sync actor core wh infer io eq r d a b.
   (!cheap d e.source_promiseRefines size sync(core cheap d e)(\slots.source_cachedCallWhnfCore(r slots)cheap d e)) /\
   (!d e.source_promiseRefines size sync(wh d e)(\slots.source_cachedCallWhnf(r slots)d e)) /\
   (!d e.source_promiseRefines size sync(infer d e)(\slots.source_cachedCallInfer(r slots)d e)) /\
   (!d e.source_promiseRefines size sync(io d e)(\slots.source_cachedCallIO(r slots)d e)) /\
   (!d x y.source_promiseRefines size sync(eq d x y)(\slots.source_cachedCallDefeq(r slots)d x y)) ==>
   source_promiseRefines size sync
    (source_promiseDefeqEagerBody mode fe size sync actor core wh infer io eq d a b)
    (\slots.source_cachedWithEager mode
      (source_cachedMemoBinary(source_cachedDefeqBody(source_toEager mode)(r slots)(source_promiseIndex fe slots))d a b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_PROMISE_DEFEQ_EAGER_BODY] THEN
  MATCH_MP_TAC SOURCE_PROMISE_WITH_EAGER_REFINES THEN
  MATCH_MP_TAC SOURCE_PROMISE_DEFEQ_MEMO_REFINES THEN ASM_REWRITE_TAC[]);;

let source_actual_promise_defeq_body_theorems=[
 "SOURCE_PROMISE_DEFEQ_STRING_READY_REFINES",SOURCE_PROMISE_DEFEQ_STRING_READY_REFINES;
 "SOURCE_PROMISE_DEFEQ_STUCK_REFINES",SOURCE_PROMISE_DEFEQ_STUCK_REFINES;
 "SOURCE_PROMISE_DEFEQ_BODY_REFINES",SOURCE_PROMISE_DEFEQ_BODY_REFINES;
 "SOURCE_PROMISE_DEFEQ_MEMO_REFINES",SOURCE_PROMISE_DEFEQ_MEMO_REFINES;
 "SOURCE_PROMISE_DEFEQ_EAGER_BODY_REFINES",SOURCE_PROMISE_DEFEQ_EAGER_BODY_REFINES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL PROMISE DEFEQ BODY VERIFIED] %s\n%!" name)
 source_actual_promise_defeq_body_theorems;;
