(* Source-only draft: not compiled or kernel checked.
   Environment-independent equality control. State-changing universe
   operations are lifted as whole cached computations, including their
   errors and memo writes. Recursive checker calls remain promise runs.
   Lambda peel fuel and recursive-slot fuel are distinct, as upstream. *)
open Con_leche;;
open Source_inference;;
open Source_cached_calls;;
open Source_cached_inference_operations;;
open Source_cached_comparison_lists;;
open Source_cached_lambda_equality;;
open Source_cached_quick_equality;;
open Source_cached_eta_equality;;
open Source_cached_structural_equality;;
open Source_actual_promise_state_composition;;
open Source_actual_promise_infer_body_ops;;
open Source_actual_promise_iota_firing;;

(* source_promiseDefeqList and its refinement are already implemented
   by the iota certificate traversal; reuse that identical operation. *)

let SOURCE_PROMISE_DEFEQ_SPINE = new_definition
 `source_promiseDefeqSpine eq d a b=match getAppFn a,getAppFn b with
   EConst n us,EConst m vs ->
    if n=m /\ LENGTH(getAppArgs a)=LENGTH(getAppArgs b) then
     source_promiseBind(source_promiseLift(source_cachedEquivList us vs))(\answer.
      if answer=SOME T then source_promiseDefeqList(REVERSE(getAppArgs a))eq d(REVERSE(getAppArgs b))
      else source_promiseLift(source_cachedPure F))
    else source_promiseLift(source_cachedPure F)
   | _ -> source_promiseLift(source_cachedPure F)`;;
let SOURCE_PROMISE_DEFEQ_SPINE_REFINES = prove
 (`!size sync eq r.
   (!d a b.source_promiseRefines size sync(eq d a b)(\slots.source_cachedCallDefeq(r slots)d a b)) ==>
   !d a b.source_promiseRefines size sync(source_promiseDefeqSpine eq d a b)
    (\slots.source_cachedDefeqSpine(r slots)d a b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_DEFEQ_SPINE;SOURCE_CACHED_DEFEQ_SPINE] THEN
  source_promise_infer_body_tac[SOURCE_PROMISE_DEFEQ_LIST_REFINES]);;

let SOURCE_PROMISE_DEFEQ_LAMS_INNER = new_definition
 `source_promiseDefeqLamsInner mode infer eq d b1 b2=
   source_promiseBind(eq(SUC d)b1 b2)(\ok.
    if ok then if source_verifiedChecks mode then
     source_promiseBind(infer(SUC d)b1)(\t1.
      source_promiseBind(infer(SUC d)b2)(\t2.eq(SUC d)t1 t2))
    else source_promiseLift(source_cachedPure T) else source_promiseLift(source_cachedPure F))`;;
let SOURCE_PROMISE_DEFEQ_LAMS_INNER_REFINES = prove
 (`!mode size sync infer eq r.
   (!d e.source_promiseRefines size sync(infer d e)(\slots.source_cachedCallInfer(r slots)d e)) /\
   (!d a b.source_promiseRefines size sync(eq d a b)(\slots.source_cachedCallDefeq(r slots)d a b)) ==>
   !d b1 b2.source_promiseRefines size sync(source_promiseDefeqLamsInner mode infer eq d b1 b2)
    (\slots.source_cachedLamsInner mode(r slots)d b1 b2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_DEFEQ_LAMS_INNER;SOURCE_CACHED_LAMS_INNER] THEN
  source_promise_infer_body_tac[]);;

let SOURCE_PROMISE_DEFEQ_LAMS = new_recursive_definition num_RECURSION
 `(!mode infer eq d A1 b1 A2 b2.source_promiseDefeqLams 0 mode infer eq d A1 b1 A2 b2=
    source_promiseBind(eq d A1 A2)(\ok.if ok then
     source_promiseBind(source_promiseLift(source_cachedOpenPair d A2 b1 b2))(\opened.
      source_promiseDefeqLamsInner mode infer eq d(FST opened)(SND opened))
     else source_promiseLift(source_cachedPure F))) /\
  (!peel mode infer eq d A1 b1 A2 b2.source_promiseDefeqLams(SUC peel)mode infer eq d A1 b1 A2 b2=
    source_promiseBind(eq d A1 A2)(\ok.if ok then
     source_promiseBind(source_promiseLift(source_cachedOpenPair d A2 b1 b2))(\opened.
      match FST opened,SND opened with
       ELam C1 c1,ELam C2 c2 -> if FST opened=SND opened then source_promiseLift(source_cachedPure T)
        else source_promiseDefeqLams peel mode infer eq(SUC d)C1 c1 C2 c2
      | _ -> source_promiseDefeqLamsInner mode infer eq d(FST opened)(SND opened))
     else source_promiseLift(source_cachedPure F)))`;;
let SOURCE_PROMISE_DEFEQ_LAMS_REFINES = prove
 (`!peel mode size sync infer eq r.
   (!d e.source_promiseRefines size sync(infer d e)(\slots.source_cachedCallInfer(r slots)d e)) /\
   (!d a b.source_promiseRefines size sync(eq d a b)(\slots.source_cachedCallDefeq(r slots)d a b)) ==>
   !d A1 b1 A2 b2.source_promiseRefines size sync
    (source_promiseDefeqLams peel mode infer eq d A1 b1 A2 b2)
    (\slots.source_cachedLams peel mode(r slots)d A1 b1 A2 b2)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_DEFEQ_LAMS;SOURCE_CACHED_LAMS] THEN
  source_promise_infer_body_tac[SOURCE_PROMISE_DEFEQ_LAMS_INNER_REFINES]);;

let SOURCE_PROMISE_DEFEQ_PI_QUICK = new_definition
 `source_promiseDefeqPiQuick eq d A1 b1 A2 b2=
   source_promiseBind(eq d A1 A2)(\ok.if ok then
    source_promiseBind(source_promiseLift(source_cachedOpenPair d A2 b1 b2))(\opened.
     source_promiseBind(eq(SUC d)(FST opened)(SND opened))
      (\ob.source_promiseLift(source_cachedPure(SOME ob))))
    else source_promiseLift(source_cachedPure(SOME F)))`;;
let SOURCE_PROMISE_DEFEQ_PI_QUICK_REFINES = prove
 (`!size sync eq r.
   (!d a b.source_promiseRefines size sync(eq d a b)(\slots.source_cachedCallDefeq(r slots)d a b)) ==>
   !d A1 b1 A2 b2.source_promiseRefines size sync(source_promiseDefeqPiQuick eq d A1 b1 A2 b2)
    (\slots.source_cachedPiQuick(r slots)d A1 b1 A2 b2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_DEFEQ_PI_QUICK;SOURCE_CACHED_PI_QUICK] THEN source_promise_infer_body_tac[]);;

let SOURCE_PROMISE_DEFEQ_QUICK = new_definition
 `source_promiseDefeqQuick mode infer eq d a b=if a=b then source_promiseLift(source_cachedPure(SOME T))
   else match a,b with
    ESort u,ESort v -> source_promiseBind(source_promiseLift(source_cachedCompareLevel u v))
     (\ok.source_promiseLift(source_cachedPure(SOME ok)))
   | ELit l1,ELit l2 -> source_promiseLift(source_cachedPure(SOME(l1=l2)))
   | EForall A1 b1,EForall A2 b2 -> source_promiseDefeqPiQuick eq d A1 b1 A2 b2
   | ELam A1 b1,ELam A2 b2 -> source_promiseBind
     (source_promiseDefeqLams source_lamsFuel mode infer eq d A1 b1 A2 b2)
     (\ok.source_promiseLift(source_cachedPure(SOME ok)))
   | _ -> source_promiseLift(source_cachedPure NONE)`;;
let SOURCE_PROMISE_DEFEQ_QUICK_REFINES = prove
 (`!mode size sync infer eq r.
   (!d e.source_promiseRefines size sync(infer d e)(\slots.source_cachedCallInfer(r slots)d e)) /\
   (!d a b.source_promiseRefines size sync(eq d a b)(\slots.source_cachedCallDefeq(r slots)d a b)) ==>
   !d a b.source_promiseRefines size sync(source_promiseDefeqQuick mode infer eq d a b)
    (\slots.source_cachedQuickDefeq mode(r slots)d a b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_DEFEQ_QUICK;SOURCE_CACHED_QUICK_DEFEQ] THEN
  source_promise_infer_body_tac[SOURCE_PROMISE_DEFEQ_PI_QUICK_REFINES;SOURCE_PROMISE_DEFEQ_LAMS_REFINES]);;

let SOURCE_PROMISE_DEFEQ_BOOL_TRUE = new_definition
 `source_promiseDefeqBoolTrue wh d a=source_promiseBind(wh d a)
   (\w.source_promiseLift(source_cachedPure(source_isBoolTrue w)))`;;
let SOURCE_PROMISE_DEFEQ_BOOL_TRUE_REFINES = prove
 (`!size sync wh r.
   (!d e.source_promiseRefines size sync(wh d e)(\slots.source_cachedCallWhnf(r slots)d e)) ==>
   !d a.source_promiseRefines size sync(source_promiseDefeqBoolTrue wh d a)
    (\slots.source_cachedBoolTrueShortcut(r slots)d a)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_DEFEQ_BOOL_TRUE;SOURCE_CACHED_BOOL_TRUE_SHORTCUT] THEN source_promise_infer_body_tac[]);;
let SOURCE_PROMISE_DEFEQ_OFFSET = new_definition
 `source_promiseDefeqOffset eq d a b=if source_isNatZero a /\ source_isNatZero b
   then source_promiseLift(source_cachedPure(SOME T)) else if source_isLit a /\ source_isLit b
   then source_promiseLift(source_cachedPure NONE) else match source_natPred a,source_natPred b with
    SOME x,SOME y -> source_promiseBind(eq d x y)(\ok.source_promiseLift(source_cachedPure(SOME ok)))
   | _ -> source_promiseLift(source_cachedPure NONE)`;;
let SOURCE_PROMISE_DEFEQ_OFFSET_REFINES = prove
 (`!size sync eq r.
   (!d a b.source_promiseRefines size sync(eq d a b)(\slots.source_cachedCallDefeq(r slots)d a b)) ==>
   !d a b.source_promiseRefines size sync(source_promiseDefeqOffset eq d a b)
    (\slots.source_cachedDefeqOffset(r slots)d a b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_DEFEQ_OFFSET;SOURCE_CACHED_DEFEQ_OFFSET] THEN source_promise_infer_body_tac[]);;
let SOURCE_PROMISE_DEFEQ_TRY_PROJ = new_definition
 `source_promiseDefeqTryProj core d e=if source_headIsProj e then
   source_promiseBind(core F d e)(\out.source_promiseLift(source_cachedPure(if out=e then NONE else SOME out)))
   else source_promiseLift(source_cachedPure NONE)`;;
let SOURCE_PROMISE_DEFEQ_TRY_PROJ_REFINES = prove
 (`!size sync core r.
   (!cheap d e.source_promiseRefines size sync(core cheap d e)
     (\slots.source_cachedCallWhnfCore(r slots)cheap d e)) ==>
   !d e.source_promiseRefines size sync(source_promiseDefeqTryProj core d e)
    (\slots.source_cachedTryUnfoldProjApp(r slots)d e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_DEFEQ_TRY_PROJ;SOURCE_CACHED_TRY_UNFOLD_PROJ_APP] THEN source_promise_infer_body_tac[]);;

let SOURCE_PROMISE_DEFEQ_TYPE_WHNF = new_definition
 `source_promiseDefeqTypeWhnf io wh d e=source_promiseBind(io d e)(wh d)`;;
let SOURCE_PROMISE_DEFEQ_TYPE_WHNF_REFINES = prove
 (`!size sync io wh r.
   (!d e.source_promiseRefines size sync(io d e)(\slots.source_cachedCallIO(r slots)d e)) /\
   (!d e.source_promiseRefines size sync(wh d e)(\slots.source_cachedCallWhnf(r slots)d e)) ==>
   !d e.source_promiseRefines size sync(source_promiseDefeqTypeWhnf io wh d e)
    (\slots.source_cachedTypeWhnf(r slots)d e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_DEFEQ_TYPE_WHNF;SOURCE_CACHED_TYPE_WHNF] THEN source_promise_infer_body_tac[]);;

let SOURCE_PROMISE_DEFEQ_ETA_CERT = new_definition
 `source_promiseDefeqEtaCert mode infer io wh eq d A body b=if source_neutral b then
   source_promiseBind(io d b)(\tb.
    source_promiseBind(wh d tb)(\wtb.match wtb with
     EForall D B -> source_promiseBind(eq d D A)(\ok.
      if ok then source_promiseBind(source_promiseLift(source_cachedInstOne body(EFVar d A)0))(\opened.
       source_promiseBind(eq(SUC d)opened(EApp b(EFVar d A)))(\eb.
        if eb then if source_verifiedChecks mode then
         source_promiseBind(infer(SUC d)opened)(\ty.
          source_promiseBind(source_promiseLift(source_cachedInstOne B(EFVar d A)0))(eq(SUC d)ty))
        else source_promiseLift(source_cachedPure T) else source_promiseLift(source_cachedPure F)))
      else source_promiseLift(source_cachedPure F))
     | _ -> source_promiseLift(source_cachedPure F))) else source_promiseLift(source_cachedPure F)`;;
let SOURCE_PROMISE_DEFEQ_ETA_CERT_REFINES = prove
 (`!mode size sync infer io wh eq r.
   (!d e.source_promiseRefines size sync(infer d e)(\slots.source_cachedCallInfer(r slots)d e)) /\
   (!d e.source_promiseRefines size sync(io d e)(\slots.source_cachedCallIO(r slots)d e)) /\
   (!d e.source_promiseRefines size sync(wh d e)(\slots.source_cachedCallWhnf(r slots)d e)) /\
   (!d a b.source_promiseRefines size sync(eq d a b)(\slots.source_cachedCallDefeq(r slots)d a b)) ==>
   !d A body b.source_promiseRefines size sync(source_promiseDefeqEtaCert mode infer io wh eq d A body b)
    (\slots.source_cachedEtaCert mode(r slots)d A body b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_DEFEQ_ETA_CERT;SOURCE_CACHED_ETA_CERT] THEN source_promise_infer_body_tac[]);;

let source_actual_promise_defeq_body_ops_theorems=[
 "SOURCE_PROMISE_DEFEQ_SPINE_REFINES",SOURCE_PROMISE_DEFEQ_SPINE_REFINES;
 "SOURCE_PROMISE_DEFEQ_LAMS_INNER_REFINES",SOURCE_PROMISE_DEFEQ_LAMS_INNER_REFINES;
 "SOURCE_PROMISE_DEFEQ_LAMS_REFINES",SOURCE_PROMISE_DEFEQ_LAMS_REFINES;
 "SOURCE_PROMISE_DEFEQ_PI_QUICK_REFINES",SOURCE_PROMISE_DEFEQ_PI_QUICK_REFINES;
 "SOURCE_PROMISE_DEFEQ_QUICK_REFINES",SOURCE_PROMISE_DEFEQ_QUICK_REFINES;
 "SOURCE_PROMISE_DEFEQ_BOOL_TRUE_REFINES",SOURCE_PROMISE_DEFEQ_BOOL_TRUE_REFINES;
 "SOURCE_PROMISE_DEFEQ_OFFSET_REFINES",SOURCE_PROMISE_DEFEQ_OFFSET_REFINES;
 "SOURCE_PROMISE_DEFEQ_TRY_PROJ_REFINES",SOURCE_PROMISE_DEFEQ_TRY_PROJ_REFINES;
 "SOURCE_PROMISE_DEFEQ_TYPE_WHNF_REFINES",SOURCE_PROMISE_DEFEQ_TYPE_WHNF_REFINES;
 "SOURCE_PROMISE_DEFEQ_ETA_CERT_REFINES",SOURCE_PROMISE_DEFEQ_ETA_CERT_REFINES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROMISE DEFEQ OPS VERIFIED] %s\n%!" name)source_actual_promise_defeq_body_ops_theorems;;
