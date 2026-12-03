(* Source-only draft: not compiled or kernel checked.
   The complete indexed PropRead traversal with actual promise queries.
   The bounded identity-wrapper reader uses exactly the source counter4.
   Projection evidence remains negative-only. propIrrel's four fast tests
   run in source short-circuit order before the existing slow proof run. *)
open Con_leche;;
open Source_inference;;
open Source_prop_read;;
open Source_indexed_fast_prop;;
open Source_cached_calls;;
open Source_cached_proposition_equality;;
open Source_actual_promise_state_composition;;
open Source_actual_promise_core_spine;;
open Source_actual_promise_major_reads;;
open Source_actual_promise_infer_body_reads;;

let SOURCE_PROMISE_DEFEQ_UNWRAP_ID = new_recursive_definition num_RECURSION
 `(!fe size sync actor e.source_promiseDefeqUnwrapId 0 fe size sync actor e=source_promiseLift(source_cachedPure e)) /\
  (!fuel fe size sync actor e.source_promiseDefeqUnwrapId(SUC fuel)fe size sync actor e=
    match getAppFn e with EConst c us ->
     source_promiseBind(source_promiseFindCached fe size sync actor c)(\info.
      match info with SOME(CIDefn cv v hint) ->
       (match source_lamProj 0 v with SOME(k,j) ->
         if k<=LENGTH(getAppArgs e) /\ LENGTH(getAppArgs e)=k then
          source_promiseDefeqUnwrapId fuel fe size sync actor(source_getD(getAppArgs e)(k-1-j)e)
         else source_promiseLift(source_cachedPure e)
        | NONE -> source_promiseLift(source_cachedPure e))
      | _ -> source_promiseLift(source_cachedPure e))
    | _ -> source_promiseLift(source_cachedPure e))`;;
let SOURCE_PROMISE_DEFEQ_UNWRAP_ID_REFINES = prove
 (`!fuel fe size sync actor e.source_promiseRefines size sync
   (source_promiseDefeqUnwrapId fuel fe size sync actor e)
   (\slots.source_cachedPure(source_indexedUnwrapIdDefs(source_promiseIndex fe slots)fuel e))`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_DEFEQ_UNWRAP_ID;SOURCE_INDEXED_UNWRAP_ID_DEFS] THEN
  source_promise_infer_read_tac[SOURCE_PROMISE_FIND_CACHED_REFINES]);;

let SOURCE_PROMISE_DEFEQ_PEEL_PIS_W = new_recursive_definition num_RECURSION
 `(!fe size sync actor e.source_promiseDefeqPeelPisW 0 fe size sync actor e=
    source_promiseBind(source_promiseDefeqUnwrapId 4 fe size sync actor e)
     (\w.source_promiseLift(source_cachedPure(SOME w)))) /\
  (!n fe size sync actor e.source_promiseDefeqPeelPisW(SUC n)fe size sync actor e=
    match e with EForall A b -> source_promiseDefeqPeelPisW n fe size sync actor b
    | _ -> source_promiseBind(source_promiseDefeqUnwrapId 4 fe size sync actor e)(\w.
      match w with EForall A b -> source_promiseDefeqPeelPisW n fe size sync actor b
      | _ -> source_promiseLift(source_cachedPure NONE)))`;;
let SOURCE_PROMISE_DEFEQ_PEEL_PIS_W_REFINES = prove
 (`!n fe size sync actor e.source_promiseRefines size sync
   (source_promiseDefeqPeelPisW n fe size sync actor e)
   (\slots.source_cachedPure(source_indexedPeelPisW(source_promiseIndex fe slots)n e))`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_DEFEQ_PEEL_PIS_W;SOURCE_INDEXED_PEEL_PIS_W] THEN
  source_promise_infer_read_tac[SOURCE_PROMISE_DEFEQ_UNWRAP_ID_REFINES]);;

let SOURCE_PROMISE_DEFEQ_HEAD_TYPE_PW = new_definition
 `source_promiseDefeqHeadTypePW fe size sync actor root d e n=match e with
   EConst c us -> source_promiseBind(source_promiseFindCached fe size sync actor c)(\info.
    match info with SOME ci -> let cv=toConstantVal ci in
     if LENGTH us=LENGTH(cv_lparams cv) then
      source_promiseBind(source_promiseDefeqPeelPisW n fe size sync actor(cv_type cv))
       (\peeled.source_promiseLift(source_cachedPure(source_mapPW(cv_lparams cv)us(source_residualPW peeled))))
     else source_promiseLift(source_cachedPure NONE)
    | NONE -> source_promiseLift(source_cachedPure NONE))
  | EFVar i ty -> source_promiseBind(source_promiseDefeqPeelPisW n fe size sync actor ty)
     (\peeled.source_promiseLift(source_cachedPure(source_residualPW peeled)))
  | EBVar i -> if i<d then (match source_binderDom(d-1-i)root with
     SOME D -> source_promiseBind(source_promiseDefeqPeelPisW n fe size sync actor D)
      (\peeled.source_promiseLift(source_cachedPure(source_residualPW peeled)))
    | NONE -> source_promiseLift(source_cachedPure NONE)) else source_promiseLift(source_cachedPure NONE)
  | _ -> source_promiseLift(source_cachedPure NONE)`;;
let SOURCE_PROMISE_DEFEQ_HEAD_TYPE_PW_REFINES = prove
 (`!fe size sync actor root d e n.source_promiseRefines size sync
   (source_promiseDefeqHeadTypePW fe size sync actor root d e n)
   (\slots.source_cachedPure(source_indexedHeadTypePW(source_promiseIndex fe slots)root d e n))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_DEFEQ_HEAD_TYPE_PW;SOURCE_INDEXED_HEAD_TYPE_PW;LET_DEF;LET_END_DEF] THEN
  source_promise_infer_read_tac[SOURCE_PROMISE_FIND_CACHED_REFINES;SOURCE_PROMISE_DEFEQ_PEEL_PIS_W_REFINES]);;

let SOURCE_PROMISE_DEFEQ_TYPE_SORT_GO = new_recursive_definition expr_RECURSION
 `(!fe size sync actor root d i.source_promiseDefeqTypeSortGo fe size sync actor root d(EBVar i)=
    source_promiseDefeqHeadTypePW fe size sync actor root d(getAppFn(EBVar i))(source_numArgs(EBVar i))) /\
  (!fe size sync actor root d i ty.source_promiseDefeqTypeSortGo fe size sync actor root d(EFVar i ty)=
    source_promiseDefeqHeadTypePW fe size sync actor root d(getAppFn(EFVar i ty))(source_numArgs(EFVar i ty))) /\
  (!fe size sync actor root d u.source_promiseDefeqTypeSortGo fe size sync actor root d(ESort u)=
    source_promiseLift(source_cachedPure(SOME NONE))) /\
  (!fe size sync actor root d c us.source_promiseDefeqTypeSortGo fe size sync actor root d(EConst c us)=
    source_promiseDefeqHeadTypePW fe size sync actor root d(getAppFn(EConst c us))(source_numArgs(EConst c us))) /\
  (!fe size sync actor root d f a.source_promiseDefeqTypeSortGo fe size sync actor root d(EApp f a)=
    source_promiseDefeqHeadTypePW fe size sync actor root d(getAppFn(EApp f a))(source_numArgs(EApp f a))) /\
  (!fe size sync actor root d A b.source_promiseDefeqTypeSortGo fe size sync actor root d(ELam A b)=
    source_promiseDefeqHeadTypePW fe size sync actor root d(getAppFn(ELam A b))(source_numArgs(ELam A b))) /\
  (!fe size sync actor root d A b.source_promiseDefeqTypeSortGo fe size sync actor root d(EForall A b)=
    source_promiseDefeqTypeSortGo fe size sync actor root(SUC d)b) /\
  (!fe size sync actor root d A v b.source_promiseDefeqTypeSortGo fe size sync actor root d(ELet A v b)=
    source_promiseDefeqHeadTypePW fe size sync actor root d(getAppFn(ELet A v b))(source_numArgs(ELet A v b))) /\
  (!fe size sync actor root d l.source_promiseDefeqTypeSortGo fe size sync actor root d(ELit l)=
    source_promiseDefeqHeadTypePW fe size sync actor root d(getAppFn(ELit l))(source_numArgs(ELit l))) /\
  (!fe size sync actor root d sn i e.source_promiseDefeqTypeSortGo fe size sync actor root d(EProj sn i e)=
    source_promiseDefeqHeadTypePW fe size sync actor root d(getAppFn(EProj sn i e))(source_numArgs(EProj sn i e)))`;;
let SOURCE_PROMISE_DEFEQ_TYPE_SORT_GO_REFINES = prove
 (`!e fe size sync actor root d.source_promiseRefines size sync
   (source_promiseDefeqTypeSortGo fe size sync actor root d e)
   (\slots.source_cachedPure(source_indexedTypeSortPWGo(source_promiseIndex fe slots)root d e))`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_DEFEQ_TYPE_SORT_GO;SOURCE_INDEXED_TYPE_SORT_PW_GO] THEN
  source_promise_infer_read_tac[SOURCE_PROMISE_DEFEQ_HEAD_TYPE_PW_REFINES]);;
let SOURCE_PROMISE_DEFEQ_TYPE_SORT = new_definition
 `source_promiseDefeqTypeSort fe size sync actor ty=source_promiseDefeqTypeSortGo fe size sync actor ty 0 ty`;;
let SOURCE_PROMISE_DEFEQ_TYPE_SORT_REFINES = prove
 (`!fe size sync actor ty.source_promiseRefines size sync
   (source_promiseDefeqTypeSort fe size sync actor ty)
   (\slots.source_cachedPure(source_indexedTypeSortPW(source_promiseIndex fe slots)ty))`,
  REWRITE_TAC[SOURCE_PROMISE_DEFEQ_TYPE_SORT;SOURCE_INDEXED_TYPE_SORT_PW] THEN
  MESON_TAC[SOURCE_PROMISE_DEFEQ_TYPE_SORT_GO_REFINES]);;

let SOURCE_PROMISE_DEFEQ_HEAD_PROOF_PW = new_definition
 `source_promiseDefeqHeadProofPW fe size sync actor e=match e with
   EConst c us -> source_promiseBind(source_promiseFindCached fe size sync actor c)(\info.
    match info with SOME ci -> let cv=toConstantVal ci in
     if LENGTH us=LENGTH(cv_lparams cv) then
      source_promiseBind(source_promiseDefeqTypeSort fe size sync actor(cv_type cv))
       (\pw.source_promiseLift(source_cachedPure(source_mapPW(cv_lparams cv)us pw)))
     else source_promiseLift(source_cachedPure NONE)
    | NONE -> source_promiseLift(source_cachedPure NONE))
  | EFVar i ty -> source_promiseDefeqTypeSort fe size sync actor ty
  | ESort u -> source_promiseLift(source_cachedPure(SOME NONE))
  | EForall A b -> source_promiseLift(source_cachedPure(SOME NONE))
  | ELit l -> source_promiseLift(source_cachedPure(SOME NONE))
  | EProj sn i sub -> source_promiseBind(source_promiseInferTableCached fe size sync actor sn)(\table.
    match table with SOME tbl -> if i<source_tableNumFields tbl then
     source_promiseBind(source_promiseDefeqTypeSort fe size sync actor(source_pe_body(source_tableEntry tbl i)))
      (\answer.source_promiseLift(source_cachedPure(match answer with
        SOME pw -> if pw=NONE then SOME pw else NONE | NONE -> NONE)))
     else source_promiseLift(source_cachedPure NONE)
    | NONE -> source_promiseLift(source_cachedPure NONE))
  | _ -> source_promiseLift(source_cachedPure NONE)`;;
let SOURCE_PROMISE_DEFEQ_HEAD_PROOF_PW_REFINES = prove
 (`!fe size sync actor e.source_promiseRefines size sync
   (source_promiseDefeqHeadProofPW fe size sync actor e)
   (\slots.source_cachedPure(source_indexedHeadProofPW(source_promiseIndex fe slots)e))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_DEFEQ_HEAD_PROOF_PW;SOURCE_INDEXED_HEAD_PROOF_PW;LET_DEF;LET_END_DEF] THEN
  source_promise_infer_read_tac[SOURCE_PROMISE_FIND_CACHED_REFINES;
   SOURCE_PROMISE_INFER_TABLE_CACHED_REFINES;SOURCE_PROMISE_DEFEQ_TYPE_SORT_REFINES]);;

let SOURCE_PROMISE_DEFEQ_PROOF_PW = new_recursive_definition expr_RECURSION
 `(!fe size sync actor i.source_promiseDefeqProofPW fe size sync actor(EBVar i)=source_promiseDefeqHeadProofPW fe size sync actor(EBVar i)) /\
  (!fe size sync actor i ty.source_promiseDefeqProofPW fe size sync actor(EFVar i ty)=source_promiseDefeqHeadProofPW fe size sync actor(EFVar i ty)) /\
  (!fe size sync actor u.source_promiseDefeqProofPW fe size sync actor(ESort u)=source_promiseDefeqHeadProofPW fe size sync actor(ESort u)) /\
  (!fe size sync actor c us.source_promiseDefeqProofPW fe size sync actor(EConst c us)=source_promiseDefeqHeadProofPW fe size sync actor(EConst c us)) /\
  (!fe size sync actor f a.source_promiseDefeqProofPW fe size sync actor(EApp f a)=source_promiseDefeqProofPW fe size sync actor f) /\
  (!fe size sync actor A b.source_promiseDefeqProofPW fe size sync actor(ELam A b)=source_promiseDefeqProofPW fe size sync actor b) /\
  (!fe size sync actor A b.source_promiseDefeqProofPW fe size sync actor(EForall A b)=source_promiseDefeqHeadProofPW fe size sync actor(EForall A b)) /\
  (!fe size sync actor A v b.source_promiseDefeqProofPW fe size sync actor(ELet A v b)=source_promiseDefeqProofPW fe size sync actor b) /\
  (!fe size sync actor l.source_promiseDefeqProofPW fe size sync actor(ELit l)=source_promiseDefeqHeadProofPW fe size sync actor(ELit l)) /\
  (!fe size sync actor sn i e.source_promiseDefeqProofPW fe size sync actor(EProj sn i e)=source_promiseDefeqHeadProofPW fe size sync actor(EProj sn i e))`;;
let SOURCE_PROMISE_DEFEQ_PROOF_PW_REFINES = prove
 (`!e fe size sync actor.source_promiseRefines size sync(source_promiseDefeqProofPW fe size sync actor e)
   (\slots.source_cachedPure(source_indexedProofPW(source_promiseIndex fe slots)e))`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_DEFEQ_PROOF_PW;SOURCE_INDEXED_PROOF_PW] THEN
  source_promise_infer_read_tac[SOURCE_PROMISE_DEFEQ_HEAD_PROOF_PW_REFINES]);;
let SOURCE_PROMISE_DEFEQ_NOT_PROOF_FAST = new_definition
 `source_promiseDefeqNotProofFast fe size sync actor e=
   source_promiseBind(source_promiseDefeqProofPW fe size sync actor e)
    (\answer.source_promiseLift(source_cachedPure(match answer with SOME pw -> ~(pw=SOME []) | NONE -> F)))`;;
let SOURCE_PROMISE_DEFEQ_NOT_PROOF_FAST_REFINES = prove
 (`!fe size sync actor e.source_promiseRefines size sync(source_promiseDefeqNotProofFast fe size sync actor e)
   (\slots.source_cachedPure(source_indexedNotProofFast(source_promiseIndex fe slots)e))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROMISE_DEFEQ_NOT_PROOF_FAST;SOURCE_INDEXED_NOT_PROOF_FAST] THEN
  source_promise_infer_read_tac[SOURCE_PROMISE_DEFEQ_PROOF_PW_REFINES]);;
let SOURCE_PROMISE_DEFEQ_IS_PROOF_FAST = new_definition
 `source_promiseDefeqIsProofFast fe size sync actor e=
   source_promiseBind(source_promiseDefeqProofPW fe size sync actor e)
    (\answer.source_promiseLift(source_cachedPure(answer=SOME(SOME []))))`;;
let SOURCE_PROMISE_DEFEQ_IS_PROOF_FAST_REFINES = prove
 (`!fe size sync actor e.source_promiseRefines size sync(source_promiseDefeqIsProofFast fe size sync actor e)
   (\slots.source_cachedPure(source_indexedIsProofFast(source_promiseIndex fe slots)e))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROMISE_DEFEQ_IS_PROOF_FAST;SOURCE_INDEXED_IS_PROOF_FAST] THEN
  source_promise_infer_read_tac[SOURCE_PROMISE_DEFEQ_PROOF_PW_REFINES]);;

let SOURCE_PROMISE_DEFEQ_PROP_IRREL = new_definition
 `source_promiseDefeqPropIrrel fe size sync actor io wh d a b=
   source_promiseBind(source_promiseDefeqNotProofFast fe size sync actor a)(\na.
    if na then source_promiseLift(source_cachedPure F) else
     source_promiseBind(source_promiseDefeqNotProofFast fe size sync actor b)(\nb.
      if nb then source_promiseLift(source_cachedPure F) else
       source_promiseBind(source_promiseDefeqIsProofFast fe size sync actor a)(\pa.
        if pa then source_promiseBind(source_promiseDefeqIsProofFast fe size sync actor b)(\pb.
          if pb then source_promiseLift(source_cachedPure T) else source_promiseProofIrrel io wh d a b)
        else source_promiseProofIrrel io wh d a b)))`;;
let SOURCE_PROMISE_DEFEQ_PROP_IRREL_REFINES = prove
 (`!fe size sync actor io wh r.
   (!d e.source_promiseRefines size sync(io d e)(\slots.source_cachedCallIO(r slots)d e)) /\
   (!d e.source_promiseRefines size sync(wh d e)(\slots.source_cachedCallWhnf(r slots)d e)) ==>
   !d a b.source_promiseRefines size sync(source_promiseDefeqPropIrrel fe size sync actor io wh d a b)
    (\slots.source_cachedPropIrrel(r slots)(source_promiseIndex fe slots)d a b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_DEFEQ_PROP_IRREL;SOURCE_CACHED_PROP_IRREL] THEN
  source_promise_infer_read_tac[SOURCE_PROMISE_DEFEQ_NOT_PROOF_FAST_REFINES;
   SOURCE_PROMISE_DEFEQ_IS_PROOF_FAST_REFINES;SOURCE_PROMISE_PROOF_IRREL_REFINES]);;

let source_actual_promise_defeq_body_fast_prop_theorems=[
 "SOURCE_PROMISE_DEFEQ_UNWRAP_ID_REFINES",SOURCE_PROMISE_DEFEQ_UNWRAP_ID_REFINES;
 "SOURCE_PROMISE_DEFEQ_PEEL_PIS_W_REFINES",SOURCE_PROMISE_DEFEQ_PEEL_PIS_W_REFINES;
 "SOURCE_PROMISE_DEFEQ_HEAD_TYPE_PW_REFINES",SOURCE_PROMISE_DEFEQ_HEAD_TYPE_PW_REFINES;
 "SOURCE_PROMISE_DEFEQ_TYPE_SORT_GO_REFINES",SOURCE_PROMISE_DEFEQ_TYPE_SORT_GO_REFINES;
 "SOURCE_PROMISE_DEFEQ_TYPE_SORT_REFINES",SOURCE_PROMISE_DEFEQ_TYPE_SORT_REFINES;
 "SOURCE_PROMISE_DEFEQ_HEAD_PROOF_PW_REFINES",SOURCE_PROMISE_DEFEQ_HEAD_PROOF_PW_REFINES;
 "SOURCE_PROMISE_DEFEQ_PROOF_PW_REFINES",SOURCE_PROMISE_DEFEQ_PROOF_PW_REFINES;
 "SOURCE_PROMISE_DEFEQ_NOT_PROOF_FAST_REFINES",SOURCE_PROMISE_DEFEQ_NOT_PROOF_FAST_REFINES;
 "SOURCE_PROMISE_DEFEQ_IS_PROOF_FAST_REFINES",SOURCE_PROMISE_DEFEQ_IS_PROOF_FAST_REFINES;
 "SOURCE_PROMISE_DEFEQ_PROP_IRREL_REFINES",SOURCE_PROMISE_DEFEQ_PROP_IRREL_REFINES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROMISE DEFEQ FAST PROP VERIFIED] %s\n%!" name)source_actual_promise_defeq_body_fast_prop_theorems;;
