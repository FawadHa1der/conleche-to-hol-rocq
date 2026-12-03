(* Source-only draft: not compiled or kernel checked.
   Complete logical-view dispatch for CoreC.inferBodyI/inferBodyIOI.
   Full inference keeps its bulk spine and binder loops. IO keeps the
   original unchecked spine and chained Pi/lambda/let clauses; its infer
   callback is the IO slot of the previous knot level. All other IO
   constructors use the same literal full-body branch.

   Refinement compares every complete error/success result and cache at
   every final promise snapshot, with all ordered force commands retained.
   Only the existing recursive-slot contracts are hypotheses. This source
   does not tie the six-slot knot or claim a native scheduler refinement. *)
open Con_leche;;
open Source_inference;;
open Source_cached_calls;;
open Source_cached_inference_operations;;
open Source_cached_inference_loops;;
open Source_cached_inference_body;;
open Source_cached_memo_wrappers;;
open Source_actual_promise_state_composition;;
open Source_actual_promise_infer_body_ops;;
open Source_actual_promise_infer_body_loops;;
open Source_actual_promise_infer_body_reads;;

let SOURCE_PROMISE_INFER_BODY = new_recursive_definition expr_RECURSION
 `(!fe size sync actor infer wh eq eager d i.
    source_promiseInferBody fe size sync actor infer wh eq eager d(EBVar i)=
     source_promiseLift(source_cachedThrow(MK_source_error SourceUnsupported SourceLooseVariable))) /\
  (!fe size sync actor infer wh eq eager d i ty.
    source_promiseInferBody fe size sync actor infer wh eq eager d(EFVar i ty)=
     source_promiseLift(if i<d then source_cachedPure ty
      else source_cachedThrow(MK_source_error SourceInvalid SourceFreeVariable))) /\
  (!fe size sync actor infer wh eq eager d u.
    source_promiseInferBody fe size sync actor infer wh eq eager d(ESort u)=
     source_promiseLift(source_cachedPure(ESort(LSucc u)))) /\
  (!fe size sync actor infer wh eq eager d n us.
    source_promiseInferBody fe size sync actor infer wh eq eager d(EConst n us)=
     source_promiseInferConstant fe size sync actor n us) /\
  (!fe size sync actor infer wh eq eager d f a.
    source_promiseInferBody fe size sync actor infer wh eq eager d(EApp f a)=
     source_promiseBind(infer d(getAppFn(EApp f a)))(\ty.
      source_promiseInferSpine T(getAppArgs(EApp f a))infer wh eq eager d ty [])) /\
  (!fe size sync actor infer wh eq eager d ty body.
    source_promiseInferBody fe size sync actor infer wh eq eager d(ELam ty body)=
     source_promiseBind(infer d ty)(\tty.
      source_promiseBind(wh d tty)(\wtty.
       match wtty with
        ESort u -> source_promiseInferLams source_cachedPeelFuel infer wh d body 1[EFVar d ty][ty]
       | _ -> source_promiseLift(source_cachedThrow
         (MK_source_error SourceInvalid SourceFormerSort))))) /\
  (!fe size sync actor infer wh eq eager d ty body.
    source_promiseInferBody fe size sync actor infer wh eq eager d(EForall ty body)=
     source_promiseBind(infer d ty)(\tty.
      source_promiseBind(wh d tty)(\wtty.
       match wtty with
        ESort u -> source_promiseInferPis source_cachedPeelFuel infer wh d body 1[EFVar d ty][u]
       | _ -> source_promiseLift(source_cachedThrow
         (MK_source_error SourceInvalid SourceFormerSort))))) /\
  (!fe size sync actor infer wh eq eager d ty value body.
    source_promiseInferBody fe size sync actor infer wh eq eager d(ELet ty value body)=
     source_promiseBind(infer d ty)(\tty.
      source_promiseBind(source_promiseInferEnsureSort wh d tty)(\sort.
       source_promiseBind(infer d value)(\tv.
        source_promiseBind(eq d tv ty)(\same.
         source_promiseBind(source_promiseLift
          (source_cachedRequire same SourceInvalid SourceParameterMismatch))(\unused.
           source_promiseBind(source_promiseLift(source_cachedInstOne body value 0))(\opened.
            infer d opened))))))) /\
  (!fe size sync actor infer wh eq eager d l.
    source_promiseInferBody fe size sync actor infer wh eq eager d(ELit l)=
     source_promiseInferLiteral fe size sync actor l) /\
  (!fe size sync actor infer wh eq eager d sn i pe.
    source_promiseInferBody fe size sync actor infer wh eq eager d(EProj sn i pe)=
     source_promiseBind(infer d pe)(\tpe.
      source_promiseBind(wh d tpe)(\te.
       source_promiseInferProjection fe size sync actor sn i pe te)))`;;

let SOURCE_PROMISE_INFER_BODY_REFINES = prove
 (`!fe size sync actor infer wh eq eager r.
   (!d e.source_promiseRefines size sync(infer d e)
     (\slots.source_cachedCallInfer(r slots)d e)) /\
   (!d e.source_promiseRefines size sync(wh d e)
     (\slots.source_cachedCallWhnf(r slots)d e)) /\
   (!d a b.source_promiseRefines size sync(eq d a b)
     (\slots.source_cachedCallDefeq(r slots)d a b)) /\
   (!d a b.source_promiseRefines size sync(eager d a b)
     (\slots.source_cachedCallEager(r slots)d a b)) ==>
   !d e.source_promiseRefines size sync
    (source_promiseInferBody fe size sync actor infer wh eq eager d e)
    (\slots.source_cachedInferBody(r slots)(source_promiseIndex fe slots)d e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_PROMISE_INFER_BODY;SOURCE_CACHED_INFER_BODY] THEN
  source_promise_infer_body_tac[SOURCE_PROMISE_INFER_CONSTANT_REFINES;
   SOURCE_PROMISE_INFER_LITERAL_REFINES;SOURCE_PROMISE_INFER_PROJECTION_REFINES;
   SOURCE_PROMISE_INFER_SPINE_REFINES;SOURCE_PROMISE_INFER_LAMS_REFINES;
   SOURCE_PROMISE_INFER_PIS_REFINES;SOURCE_PROMISE_INFER_ENSURE_SORT_REFINES]);;

let SOURCE_PROMISE_INFER_IO_BODY = new_definition
 `source_promiseInferIOBody fe size sync actor io wh eq eager d e=match e with
   EApp f a -> source_promiseBind(io d(getAppFn e))(\ty.
    source_promiseInferSpine F(getAppArgs e)io wh eq eager d ty [])
  | EForall ty body -> source_promiseBind(io d ty)(\tty.
    source_promiseBind(wh d tty)(\wtty.
     match wtty with ESort u ->
      source_promiseBind(source_promiseLift(source_cachedInstOne body(EFVar d ty)0))(\opened.
       source_promiseBind(io(SUC d)opened)(\bt.
        source_promiseBind(source_promiseInferEnsureSort wh(SUC d)bt)(\v.
         source_promiseLift(source_cachedPure(ESort(LIMax u v))))))
     | _ -> source_promiseLift(source_cachedThrow(MK_source_error SourceInvalid SourceFormerSort))))
  | ELam ty body -> source_promiseBind(source_promiseLift(source_cachedInstOne body(EFVar d ty)0))(\opened.
    source_promiseBind(io(SUC d)opened)(\bt.
     source_promiseBind(source_promiseLift(source_cachedAbstractOne bt d))(\closedTy.
      source_promiseLift(source_cachedPure(EForall ty closedTy)))))
  | ELet ty value body -> source_promiseBind(source_promiseLift(source_cachedInstOne body value 0))(\opened.
    io d opened)
  | _ -> source_promiseInferBody fe size sync actor io wh eq eager d e`;;

(* Generic record form, before choosing the IO view. Neither equality
   slot is used on any IO branch, so neither is a refinement premise. *)
let SOURCE_PROMISE_INFER_IO_BODY_REFINES = prove
 (`!fe size sync actor io wh eq eager r.
   (!d e.source_promiseRefines size sync(io d e)
     (\slots.source_cachedCallInfer(r slots)d e)) /\
   (!d e.source_promiseRefines size sync(wh d e)
     (\slots.source_cachedCallWhnf(r slots)d e)) ==>
   !d e.source_promiseRefines size sync
    (source_promiseInferIOBody fe size sync actor io wh eq eager d e)
    (\slots.source_cachedInferIOBody(r slots)(source_promiseIndex fe slots)d e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_PROMISE_INFER_IO_BODY;SOURCE_CACHED_INFER_IO_BODY;
    SOURCE_PROMISE_INFER_BODY;SOURCE_CACHED_INFER_BODY] THEN
  source_promise_infer_body_tac[SOURCE_PROMISE_INFER_CONSTANT_REFINES;
   SOURCE_PROMISE_INFER_LITERAL_REFINES;SOURCE_PROMISE_INFER_PROJECTION_REFINES;
   SOURCE_PROMISE_INFER_SPINE_IO_REFINES;SOURCE_PROMISE_INFER_ENSURE_SORT_REFINES]);;

let SOURCE_PROMISE_INFER_IO_VIEW_REFINES = prove
 (`!fe size sync actor io wh eq eager r.
   (!d e.source_promiseRefines size sync(io d e)
     (\slots.source_cachedCallIO(r slots)d e)) /\
   (!d e.source_promiseRefines size sync(wh d e)
     (\slots.source_cachedCallWhnf(r slots)d e)) ==>
   !d e.source_promiseRefines size sync
    (source_promiseInferIOBody fe size sync actor io wh eq eager d e)
    (\slots.source_cachedInferIOBody(source_cachedIOView(r slots))
      (source_promiseIndex fe slots)d e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(INST[(`\slots.source_cachedIOView
      ((r:(constant_info list#source_proj_table list)list->source_cached_calls)slots)`),
    (`r:(constant_info list#source_proj_table list)list->source_cached_calls`)]
    (SPEC_ALL SOURCE_PROMISE_INFER_IO_BODY_REFINES)) THEN
  BETA_TAC THEN ASM_REWRITE_TAC[SOURCE_CACHED_IO_VIEW_FIELDS]);;

let SOURCE_PROMISE_MEMO_INFER_BODY_REFINES = prove
 (`!fe size sync actor infer wh eq eager r.
   (!d e.source_promiseRefines size sync(infer d e)
     (\slots.source_cachedCallInfer(r slots)d e)) /\
   (!d e.source_promiseRefines size sync(wh d e)
     (\slots.source_cachedCallWhnf(r slots)d e)) /\
   (!d a b.source_promiseRefines size sync(eq d a b)
     (\slots.source_cachedCallDefeq(r slots)d a b)) /\
   (!d a b.source_promiseRefines size sync(eager d a b)
     (\slots.source_cachedCallEager(r slots)d a b)) ==>
   !d e.source_promiseRefines size sync
    (source_promiseMemoUnary SourceMemoInfer
      (source_promiseInferBody fe size sync actor infer wh eq eager)d e)
    (\slots.source_cachedMemoUnary SourceMemoInfer
      (source_cachedInferBody(r slots)(source_promiseIndex fe slots))d e)`,
  MESON_TAC[SOURCE_PROMISE_MEMO_UNARY_REFINES;SOURCE_PROMISE_INFER_BODY_REFINES]);;

let SOURCE_PROMISE_MEMO_INFER_IO_BODY_REFINES = prove
 (`!fe size sync actor io wh eq eager r.
   (!d e.source_promiseRefines size sync(io d e)
     (\slots.source_cachedCallIO(r slots)d e)) /\
   (!d e.source_promiseRefines size sync(wh d e)
     (\slots.source_cachedCallWhnf(r slots)d e)) ==>
   !d e.source_promiseRefines size sync
    (source_promiseMemoUnary SourceMemoIO
      (source_promiseInferIOBody fe size sync actor io wh eq eager)d e)
    (\slots.source_cachedMemoUnary SourceMemoIO
      (source_cachedInferIOBody(source_cachedIOView(r slots))(source_promiseIndex fe slots))d e)`,
  MESON_TAC[SOURCE_PROMISE_MEMO_UNARY_REFINES;SOURCE_PROMISE_INFER_IO_VIEW_REFINES]);;

let source_actual_promise_infer_body_theorems=[
 "SOURCE_PROMISE_INFER_BODY_REFINES",SOURCE_PROMISE_INFER_BODY_REFINES;
 "SOURCE_PROMISE_INFER_IO_BODY_REFINES",SOURCE_PROMISE_INFER_IO_BODY_REFINES;
 "SOURCE_PROMISE_INFER_IO_VIEW_REFINES",SOURCE_PROMISE_INFER_IO_VIEW_REFINES;
 "SOURCE_PROMISE_MEMO_INFER_BODY_REFINES",SOURCE_PROMISE_MEMO_INFER_BODY_REFINES;
 "SOURCE_PROMISE_MEMO_INFER_IO_BODY_REFINES",SOURCE_PROMISE_MEMO_INFER_IO_BODY_REFINES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then
 failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROMISE INFER BODY VERIFIED] %s\n%!" name)
 source_actual_promise_infer_body_theorems;;
