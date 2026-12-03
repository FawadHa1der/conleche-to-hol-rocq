(* Source-only draft: not compiled or kernel checked.
   Lazy delta performs both unfoldable-head reads, left then right, before
   dispatch. The equal-hint fallback also performs both value unfolds
   before inspecting either result. No failed-left shortcut erases a
   right-side promise command or cache effect. *)
open Con_leche;;
open Source_inference;;
open Source_delta;;
open Source_cached_calls;;
open Source_cached_delta_step;;
open Source_actual_promise_state_composition;;
open Source_actual_promise_core_spine;;
open Source_actual_promise_whnf_reads;;
open Source_actual_promise_infer_body_reads;;
open Source_actual_promise_defeq_body_ops;;

let SOURCE_PROMISE_DEFEQ_UNFOLDABLE_HEAD = new_definition
 `source_promiseDefeqUnfoldableHead fe size sync actor e=
   match getAppFn e with EConst n us ->
    source_promiseBind(source_promiseFindCached fe size sync actor n)
     (\info.source_promiseLift(source_cachedPure(source_unfoldableFound info us)))
   | _->source_promiseLift(source_cachedPure F)`;;
let SOURCE_PROMISE_DEFEQ_UNFOLDABLE_HEAD_REFINES = prove
 (`!fe size sync actor e.source_promiseRefines size sync
   (source_promiseDefeqUnfoldableHead fe size sync actor e)
   (\slots.source_cachedPure(source_indexedUnfoldableHead(source_promiseIndex fe slots)e))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROMISE_DEFEQ_UNFOLDABLE_HEAD;SOURCE_INDEXED_UNFOLDABLE_HEAD] THEN
  source_promise_infer_read_tac[SOURCE_PROMISE_FIND_CACHED_REFINES]);;

let SOURCE_PROMISE_DEFEQ_HEAD_HINT = new_definition
 `source_promiseDefeqHeadHint fe size sync actor e=
   match getAppFn e with EConst n us ->
    source_promiseBind(source_promiseFindCached fe size sync actor n)
     (\info.source_promiseLift(source_cachedPure(source_headHintFound info)))
   | _->source_promiseLift(source_cachedPure HintOpaque)`;;
let SOURCE_PROMISE_DEFEQ_HEAD_HINT_REFINES = prove
 (`!fe size sync actor e.source_promiseRefines size sync
   (source_promiseDefeqHeadHint fe size sync actor e)
   (\slots.source_cachedPure(source_indexedHeadHint(source_promiseIndex fe slots)e))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROMISE_DEFEQ_HEAD_HINT;SOURCE_INDEXED_HEAD_HINT] THEN
  source_promise_infer_read_tac[SOURCE_PROMISE_FIND_CACHED_REFINES]);;

let SOURCE_PROMISE_DEFEQ_DELTA_QUICK = new_definition
 `source_promiseDefeqDeltaQuick mode infer eq d a b=
   source_promiseBind(source_promiseDefeqQuick mode infer eq d a b)
    (\q.source_promiseLift(source_cachedPure(match q with
     SOME T->SourceDeltaEq | SOME F->SourceDeltaDiff | NONE->SourceDeltaCont a b)))`;;
let SOURCE_PROMISE_DEFEQ_DELTA_QUICK_REFINES = prove
 (`!mode size sync infer eq r d a b.
   (!d e.source_promiseRefines size sync(infer d e)(\slots.source_cachedCallInfer(r slots)d e)) /\
   (!d x y.source_promiseRefines size sync(eq d x y)(\slots.source_cachedCallDefeq(r slots)d x y)) ==>
   source_promiseRefines size sync(source_promiseDefeqDeltaQuick mode infer eq d a b)
    (\slots.source_cachedDeltaQuick mode(r slots)d a b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_DEFEQ_DELTA_QUICK;SOURCE_CACHED_DELTA_QUICK] THEN
  source_promise_infer_read_tac[SOURCE_PROMISE_DEFEQ_QUICK_REFINES]);;

let SOURCE_PROMISE_DEFEQ_DELTA_LEFT = new_definition
 `source_promiseDefeqDeltaLeft mode fe size sync actor core infer eq d a b=
   source_promiseBind(source_promiseUnfoldDefinition fe size sync actor a)(\out.
    match out with SOME a2->source_promiseBind(core T d a2)
      (\a3.source_promiseDefeqDeltaQuick mode infer eq d a3 b)
     | NONE->source_promiseLift(source_cachedPure SourceDeltaUnknown))`;;
let SOURCE_PROMISE_DEFEQ_DELTA_LEFT_REFINES = prove
 (`!mode fe size sync actor core infer eq r d a b.
   (!cheap d e.source_promiseRefines size sync(core cheap d e)(\slots.source_cachedCallWhnfCore(r slots)cheap d e)) /\
   (!d e.source_promiseRefines size sync(infer d e)(\slots.source_cachedCallInfer(r slots)d e)) /\
   (!d x y.source_promiseRefines size sync(eq d x y)(\slots.source_cachedCallDefeq(r slots)d x y)) ==>
   source_promiseRefines size sync(source_promiseDefeqDeltaLeft mode fe size sync actor core infer eq d a b)
    (\slots.source_cachedDeltaLeft mode(r slots)(source_promiseIndex fe slots)d a b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_DEFEQ_DELTA_LEFT;SOURCE_CACHED_DELTA_LEFT] THEN
  source_promise_infer_read_tac[SOURCE_PROMISE_UNFOLD_DEFINITION_REFINES;
   SOURCE_PROMISE_DEFEQ_DELTA_QUICK_REFINES]);;

let SOURCE_PROMISE_DEFEQ_DELTA_RIGHT = new_definition
 `source_promiseDefeqDeltaRight mode fe size sync actor core infer eq d a b=
   source_promiseBind(source_promiseUnfoldDefinition fe size sync actor b)(\out.
    match out with SOME b2->source_promiseBind(core T d b2)
      (\b3.source_promiseDefeqDeltaQuick mode infer eq d a b3)
     | NONE->source_promiseLift(source_cachedPure SourceDeltaUnknown))`;;
let SOURCE_PROMISE_DEFEQ_DELTA_RIGHT_REFINES = prove
 (`!mode fe size sync actor core infer eq r d a b.
   (!cheap d e.source_promiseRefines size sync(core cheap d e)(\slots.source_cachedCallWhnfCore(r slots)cheap d e)) /\
   (!d e.source_promiseRefines size sync(infer d e)(\slots.source_cachedCallInfer(r slots)d e)) /\
   (!d x y.source_promiseRefines size sync(eq d x y)(\slots.source_cachedCallDefeq(r slots)d x y)) ==>
   source_promiseRefines size sync(source_promiseDefeqDeltaRight mode fe size sync actor core infer eq d a b)
    (\slots.source_cachedDeltaRight mode(r slots)(source_promiseIndex fe slots)d a b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_DEFEQ_DELTA_RIGHT;SOURCE_CACHED_DELTA_RIGHT] THEN
  source_promise_infer_read_tac[SOURCE_PROMISE_UNFOLD_DEFINITION_REFINES;
   SOURCE_PROMISE_DEFEQ_DELTA_QUICK_REFINES]);;

let SOURCE_PROMISE_DEFEQ_DELTA_BOTH = new_definition
 `source_promiseDefeqDeltaBoth mode fe size sync actor core infer eq d a b=
   source_promiseBind(source_promiseUnfoldDefinition fe size sync actor a)(\left.
    source_promiseBind(source_promiseUnfoldDefinition fe size sync actor b)(\right.
     match left,right with SOME a2,SOME b2->
      source_promiseBind(core T d a2)(\a3.source_promiseBind(core T d b2)
       (\b3.source_promiseDefeqDeltaQuick mode infer eq d a3 b3))
     | _->source_promiseLift(source_cachedPure SourceDeltaUnknown)))`;;
let SOURCE_PROMISE_DEFEQ_DELTA_BOTH_REFINES = prove
 (`!mode fe size sync actor core infer eq r d a b.
   (!cheap d e.source_promiseRefines size sync(core cheap d e)(\slots.source_cachedCallWhnfCore(r slots)cheap d e)) /\
   (!d e.source_promiseRefines size sync(infer d e)(\slots.source_cachedCallInfer(r slots)d e)) /\
   (!d x y.source_promiseRefines size sync(eq d x y)(\slots.source_cachedCallDefeq(r slots)d x y)) ==>
   source_promiseRefines size sync(source_promiseDefeqDeltaBoth mode fe size sync actor core infer eq d a b)
    (\slots.source_cachedDeltaBoth mode(r slots)(source_promiseIndex fe slots)d a b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_DEFEQ_DELTA_BOTH;SOURCE_CACHED_DELTA_BOTH] THEN
  source_promise_infer_read_tac[SOURCE_PROMISE_UNFOLD_DEFINITION_REFINES;
   SOURCE_PROMISE_DEFEQ_DELTA_QUICK_REFINES]);;

let SOURCE_PROMISE_DEFEQ_LAZY_DELTA_STEP = new_definition
 `source_promiseDefeqLazyDeltaStep mode fe size sync actor core infer eq d a b=
   source_promiseBind(source_promiseDefeqUnfoldableHead fe size sync actor a)(\ua.
    source_promiseBind(source_promiseDefeqUnfoldableHead fe size sync actor b)(\ub.
     if ua then if ub then
      source_promiseBind(source_promiseDefeqHeadHint fe size sync actor a)(\ha.
       source_promiseBind(source_promiseDefeqHeadHint fe size sync actor b)(\hb.
        if source_hintLt hb ha then source_promiseDefeqDeltaLeft mode fe size sync actor core infer eq d a b else
        if source_hintLt ha hb then source_promiseDefeqDeltaRight mode fe size sync actor core infer eq d a b else
        source_promiseBind(if source_sameRegular ha hb /\ source_sameConstHeads a b
         then source_promiseDefeqSpine eq d a b else source_promiseLift(source_cachedPure F))
         (\same.if same then source_promiseLift(source_cachedPure SourceDeltaEq)
          else source_promiseDefeqDeltaBoth mode fe size sync actor core infer eq d a b)))
     else source_promiseBind(source_promiseDefeqTryProj core d b)(\bp.
      match bp with SOME b2->source_promiseDefeqDeltaQuick mode infer eq d a b2
       | NONE->source_promiseDefeqDeltaLeft mode fe size sync actor core infer eq d a b)
     else if ub then source_promiseBind(source_promiseDefeqTryProj core d a)(\ap.
      match ap with SOME a2->source_promiseDefeqDeltaQuick mode infer eq d a2 b
       | NONE->source_promiseDefeqDeltaRight mode fe size sync actor core infer eq d a b)
     else source_promiseLift(source_cachedPure SourceDeltaUnknown)))`;;
let SOURCE_PROMISE_DEFEQ_LAZY_DELTA_STEP_REFINES = prove
 (`!mode fe size sync actor core infer eq r d a b.
   (!cheap d e.source_promiseRefines size sync(core cheap d e)(\slots.source_cachedCallWhnfCore(r slots)cheap d e)) /\
   (!d e.source_promiseRefines size sync(infer d e)(\slots.source_cachedCallInfer(r slots)d e)) /\
   (!d x y.source_promiseRefines size sync(eq d x y)(\slots.source_cachedCallDefeq(r slots)d x y)) ==>
   source_promiseRefines size sync(source_promiseDefeqLazyDeltaStep mode fe size sync actor core infer eq d a b)
    (\slots.source_cachedLazyDeltaStep mode(r slots)(source_promiseIndex fe slots)d a b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_DEFEQ_LAZY_DELTA_STEP;SOURCE_CACHED_LAZY_DELTA_STEP;LET_DEF;LET_END_DEF] THEN
  source_promise_infer_read_tac[SOURCE_PROMISE_DEFEQ_UNFOLDABLE_HEAD_REFINES;
   SOURCE_PROMISE_DEFEQ_HEAD_HINT_REFINES;SOURCE_PROMISE_DEFEQ_DELTA_LEFT_REFINES;
   SOURCE_PROMISE_DEFEQ_DELTA_RIGHT_REFINES;SOURCE_PROMISE_DEFEQ_DELTA_BOTH_REFINES;
   SOURCE_PROMISE_DEFEQ_DELTA_QUICK_REFINES;SOURCE_PROMISE_DEFEQ_SPINE_REFINES;
   SOURCE_PROMISE_DEFEQ_TRY_PROJ_REFINES]);;

let source_actual_promise_defeq_body_delta_theorems=[
 "SOURCE_PROMISE_DEFEQ_UNFOLDABLE_HEAD_REFINES",SOURCE_PROMISE_DEFEQ_UNFOLDABLE_HEAD_REFINES;
 "SOURCE_PROMISE_DEFEQ_HEAD_HINT_REFINES",SOURCE_PROMISE_DEFEQ_HEAD_HINT_REFINES;
 "SOURCE_PROMISE_DEFEQ_DELTA_QUICK_REFINES",SOURCE_PROMISE_DEFEQ_DELTA_QUICK_REFINES;
 "SOURCE_PROMISE_DEFEQ_DELTA_LEFT_REFINES",SOURCE_PROMISE_DEFEQ_DELTA_LEFT_REFINES;
 "SOURCE_PROMISE_DEFEQ_DELTA_RIGHT_REFINES",SOURCE_PROMISE_DEFEQ_DELTA_RIGHT_REFINES;
 "SOURCE_PROMISE_DEFEQ_DELTA_BOTH_REFINES",SOURCE_PROMISE_DEFEQ_DELTA_BOTH_REFINES;
 "SOURCE_PROMISE_DEFEQ_LAZY_DELTA_STEP_REFINES",SOURCE_PROMISE_DEFEQ_LAZY_DELTA_STEP_REFINES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL PROMISE DEFEQ DELTA VERIFIED] %s\n%!" name)
 source_actual_promise_defeq_body_delta_theorems;;
