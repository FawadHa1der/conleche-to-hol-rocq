(* Source-only draft: not compiled or kernel checked.
   Literal CoreC.inferSpineI/inferSpineIOI and inferLamsI/inferPisI
   control flow. Only environment-independent instantiation, abstraction
   and rebuild operations are lifted. Recursive calls remain explicit
   promise relations; APPEND in source_promiseBind preserves their order.
   A zero peel counter runs the leaf, exactly as the cached source does. *)
open Con_leche;;
open Source_inference;;
open Source_cached_calls;;
open Source_cached_inference_operations;;
open Source_cached_inference_loops;;
open Source_actual_promise_state_composition;;
open Source_actual_promise_infer_body_ops;;

let SOURCE_PROMISE_INFER_SPINE = new_recursive_definition list_RECURSION
 `(!full infer wh eq eager depth ty accumulated.
    source_promiseInferSpine full [] infer wh eq eager depth ty accumulated=
     source_promiseLift(source_cachedInstRev ty accumulated 0)) /\
  (!full a rest infer wh eq eager depth ty accumulated.
    source_promiseInferSpine full(CONS a rest)infer wh eq eager depth ty accumulated=
     match ty with
      EForall dom body ->
       source_promiseBind
        (if full then source_promiseBind
          (source_promiseLift(source_cachedInstRev dom accumulated 0))(\openedDom.
           source_promiseBind(infer depth a)(\ta.
            source_promiseBind(source_promiseInferDefeqArg eq eager depth a ta openedDom)(\same.
             source_promiseLift(source_cachedRequire same SourceInvalid SourceParameterMismatch))))
         else source_promiseLift(source_cachedPure T))(\unused.
        source_promiseInferSpine full rest infer wh eq eager depth body(APPEND accumulated[a]))
     | _ -> source_promiseBind(source_promiseLift(source_cachedInstRev ty accumulated 0))(\openedTy.
       source_promiseBind(wh depth openedTy)(\w.
        match w with
         EForall dom body -> source_promiseBind
          (if full then source_promiseBind(infer depth a)(\ta.
            source_promiseBind(source_promiseInferDefeqArg eq eager depth a ta dom)(\same.
             source_promiseLift(source_cachedRequire same SourceInvalid SourceParameterMismatch)))
           else source_promiseLift(source_cachedPure T))(\unused.
          source_promiseInferSpine full rest infer wh eq eager depth body[a])
        | _ -> source_promiseLift(source_cachedThrow
          (MK_source_error SourceInvalid SourceFormerTelescope)))))`;;

let SOURCE_PROMISE_INFER_SPINE_REFINES = prove
 (`!args size sync infer wh eq eager r.
   (!d e.source_promiseRefines size sync(infer d e)
     (\slots.source_cachedCallInfer(r slots)d e)) /\
   (!d e.source_promiseRefines size sync(wh d e)
     (\slots.source_cachedCallWhnf(r slots)d e)) /\
   (!d a b.source_promiseRefines size sync(eq d a b)
     (\slots.source_cachedCallDefeq(r slots)d a b)) /\
   (!d a b.source_promiseRefines size sync(eager d a b)
     (\slots.source_cachedCallEager(r slots)d a b)) ==>
   !full d ty accumulated.source_promiseRefines size sync
    (source_promiseInferSpine full args infer wh eq eager d ty accumulated)
    (\slots.source_cachedInferSpine full args(r slots)d ty accumulated)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_INFER_SPINE;SOURCE_CACHED_INFER_SPINE] THEN
  source_promise_infer_body_tac[SOURCE_PROMISE_INFER_DEFEQ_ARG_REFINES]);;

(* The IO spine has no argument-inference or equality obligation. This
   stronger body lemma makes that absence explicit without a dummy oracle. *)
let SOURCE_PROMISE_INFER_SPINE_IO_REFINES = prove
 (`!args size sync infer wh eq eager r.
   (!d e.source_promiseRefines size sync(wh d e)
     (\slots.source_cachedCallWhnf(r slots)d e)) ==>
   !d ty accumulated.source_promiseRefines size sync
    (source_promiseInferSpine F args infer wh eq eager d ty accumulated)
    (\slots.source_cachedInferSpine F args(r slots)d ty accumulated)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_INFER_SPINE;SOURCE_CACHED_INFER_SPINE] THEN
  source_promise_infer_body_tac[]);;

let SOURCE_PROMISE_INFER_LAMS_LEAF = new_definition
 `source_promiseInferLamsLeaf infer d t k fvs stack=
   source_promiseBind(source_promiseLift(source_cachedInstRev t fvs 0))(\opened.
    source_promiseBind(infer(d+k)opened)(\bt.
     source_promiseBind(source_promiseLift(source_cachedAbstractRange bt d k))(\cur.
      source_promiseLift(source_cachedInferLamsOut stack d(k-1)cur))))`;;
let SOURCE_PROMISE_INFER_LAMS_LEAF_REFINES = prove
 (`!size sync infer r.
   (!d e.source_promiseRefines size sync(infer d e)
     (\slots.source_cachedCallInfer(r slots)d e)) ==>
   !d t k fvs stack.source_promiseRefines size sync
    (source_promiseInferLamsLeaf infer d t k fvs stack)
    (\slots.source_cachedInferLamsLeaf(r slots)d t k fvs stack)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_INFER_LAMS_LEAF;SOURCE_CACHED_INFER_LAMS_LEAF] THEN
  source_promise_infer_body_tac[]);;

let SOURCE_PROMISE_INFER_LAMS = new_recursive_definition num_RECURSION
 `(!infer wh d t k fvs stack.source_promiseInferLams 0 infer wh d t k fvs stack=
    source_promiseInferLamsLeaf infer d t k fvs stack) /\
  (!fuel infer wh d t k fvs stack.
    source_promiseInferLams(SUC fuel)infer wh d t k fvs stack=
     match t with
      ELam ty body -> source_promiseBind(source_promiseLift(source_cachedInstRev ty fvs 0))(\openedTy.
       source_promiseBind(infer(d+k)openedTy)(\tty.
        source_promiseBind(wh(d+k)tty)(\wtty.
         match wtty with
          ESort u -> source_promiseInferLams fuel infer wh d body(SUC k)
           (APPEND fvs[EFVar(d+k)openedTy])(CONS openedTy stack)
         | _ -> source_promiseLift(source_cachedThrow
           (MK_source_error SourceInvalid SourceFormerSort)))))
     | _ -> source_promiseInferLamsLeaf infer d t k fvs stack)`;;
let SOURCE_PROMISE_INFER_LAMS_REFINES = prove
 (`!fuel size sync infer wh r.
   (!d e.source_promiseRefines size sync(infer d e)
     (\slots.source_cachedCallInfer(r slots)d e)) /\
   (!d e.source_promiseRefines size sync(wh d e)
     (\slots.source_cachedCallWhnf(r slots)d e)) ==>
   !d t k fvs stack.source_promiseRefines size sync
    (source_promiseInferLams fuel infer wh d t k fvs stack)
    (\slots.source_cachedInferLams fuel(r slots)d t k fvs stack)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_INFER_LAMS;SOURCE_CACHED_INFER_LAMS] THEN
  source_promise_infer_body_tac[SOURCE_PROMISE_INFER_LAMS_LEAF_REFINES]);;

let SOURCE_PROMISE_INFER_PIS_LEAF = new_definition
 `source_promiseInferPisLeaf infer wh d t k fvs stack=
   source_promiseBind(source_promiseLift(source_cachedInstRev t fvs 0))(\opened.
    source_promiseBind(infer(d+k)opened)(\bt.
     source_promiseBind(wh(d+k)bt)(\wbt.
      match wbt with ESort v ->
       source_promiseBind(source_promiseLift(source_cachedInferPisOut stack v))(\iv.
        source_promiseLift(source_cachedPure(ESort iv)))
      | _ -> source_promiseLift(source_cachedThrow
        (MK_source_error SourceInvalid SourceFormerSort)))))`;;
let SOURCE_PROMISE_INFER_PIS_LEAF_REFINES = prove
 (`!size sync infer wh r.
   (!d e.source_promiseRefines size sync(infer d e)
     (\slots.source_cachedCallInfer(r slots)d e)) /\
   (!d e.source_promiseRefines size sync(wh d e)
     (\slots.source_cachedCallWhnf(r slots)d e)) ==>
   !d t k fvs stack.source_promiseRefines size sync
    (source_promiseInferPisLeaf infer wh d t k fvs stack)
    (\slots.source_cachedInferPisLeaf(r slots)d t k fvs stack)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_INFER_PIS_LEAF;SOURCE_CACHED_INFER_PIS_LEAF] THEN
  source_promise_infer_body_tac[]);;

let SOURCE_PROMISE_INFER_PIS = new_recursive_definition num_RECURSION
 `(!infer wh d t k fvs stack.source_promiseInferPis 0 infer wh d t k fvs stack=
    source_promiseInferPisLeaf infer wh d t k fvs stack) /\
  (!fuel infer wh d t k fvs stack.
    source_promiseInferPis(SUC fuel)infer wh d t k fvs stack=
     match t with
      EForall ty body -> source_promiseBind(source_promiseLift(source_cachedInstRev ty fvs 0))(\openedTy.
       source_promiseBind(infer(d+k)openedTy)(\tty.
        source_promiseBind(wh(d+k)tty)(\wtty.
         match wtty with
          ESort u -> source_promiseInferPis fuel infer wh d body(SUC k)
           (APPEND fvs[EFVar(d+k)openedTy])(CONS u stack)
         | _ -> source_promiseLift(source_cachedThrow
           (MK_source_error SourceInvalid SourceFormerSort)))))
     | _ -> source_promiseInferPisLeaf infer wh d t k fvs stack)`;;
let SOURCE_PROMISE_INFER_PIS_REFINES = prove
 (`!fuel size sync infer wh r.
   (!d e.source_promiseRefines size sync(infer d e)
     (\slots.source_cachedCallInfer(r slots)d e)) /\
   (!d e.source_promiseRefines size sync(wh d e)
     (\slots.source_cachedCallWhnf(r slots)d e)) ==>
   !d t k fvs stack.source_promiseRefines size sync
    (source_promiseInferPis fuel infer wh d t k fvs stack)
    (\slots.source_cachedInferPis fuel(r slots)d t k fvs stack)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_INFER_PIS;SOURCE_CACHED_INFER_PIS] THEN
  source_promise_infer_body_tac[SOURCE_PROMISE_INFER_PIS_LEAF_REFINES]);;

let source_actual_promise_infer_body_loops_theorems=[
 "SOURCE_PROMISE_INFER_SPINE_REFINES",SOURCE_PROMISE_INFER_SPINE_REFINES;
 "SOURCE_PROMISE_INFER_SPINE_IO_REFINES",SOURCE_PROMISE_INFER_SPINE_IO_REFINES;
 "SOURCE_PROMISE_INFER_LAMS_LEAF_REFINES",SOURCE_PROMISE_INFER_LAMS_LEAF_REFINES;
 "SOURCE_PROMISE_INFER_LAMS_REFINES",SOURCE_PROMISE_INFER_LAMS_REFINES;
 "SOURCE_PROMISE_INFER_PIS_LEAF_REFINES",SOURCE_PROMISE_INFER_PIS_LEAF_REFINES;
 "SOURCE_PROMISE_INFER_PIS_REFINES",SOURCE_PROMISE_INFER_PIS_REFINES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then
 failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROMISE INFER BODY LOOPS VERIFIED] %s\n%!" name)
 source_actual_promise_infer_body_loops_theorems;;
