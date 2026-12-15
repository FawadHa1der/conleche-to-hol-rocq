(* Literal CoreC inferSpineI/inferSpineIOI and inferLamsI/inferPisI
   control flow. Accumulator lists represent Array.toList, hence push
   appends on the right. Exhausted peel fuel calls the leaf phase; it
   neither rejects the declaration nor grants a semantic certificate. *)
open Con_leche;;
open Source_cached_calls;;
open Source_cached_inference_operations;;
open Source_inference;;
let SOURCE_CACHED_INFER_SPINE = new_recursive_definition list_RECURSION
 `(!full r depth ty accumulated. source_cachedInferSpine full [] r depth ty accumulated=
    source_cachedInstRev ty accumulated 0) /\
  (!full a rest r depth ty accumulated.
    source_cachedInferSpine full(CONS a rest)r depth ty accumulated=
     match ty with
      EForall dom body ->
       source_cachedBind
        (if full then source_cachedBind(source_cachedInstRev dom accumulated 0)(\openedDom.
          source_cachedBind(source_cachedCallInfer r depth a)(\ta.
           source_cachedBind(source_cachedDefeqArg r depth a ta openedDom)(\eq.
            source_cachedRequire eq SourceInvalid SourceParameterMismatch)))
         else source_cachedPure T)(\unused.
        source_cachedInferSpine full rest r depth body(APPEND accumulated[a]))
     | _ -> source_cachedBind(source_cachedInstRev ty accumulated 0)(\openedTy.
       source_cachedBind(source_cachedCallWhnf r depth openedTy)(\w.
        match w with
         EForall dom body -> source_cachedBind
          (if full then source_cachedBind(source_cachedCallInfer r depth a)(\ta.
            source_cachedBind(source_cachedDefeqArg r depth a ta dom)(\eq.
             source_cachedRequire eq SourceInvalid SourceParameterMismatch))
           else source_cachedPure T)(\unused.
          source_cachedInferSpine full rest r depth body[a])
        | _ -> source_cachedThrow(MK_source_error SourceInvalid SourceFormerTelescope))))`;;
let SOURCE_CACHED_INFER_LAMS_OUT = new_recursive_definition list_RECURSION
 `(!d j cur. source_cachedInferLamsOut [] d j cur=source_cachedPure cur) /\
  (!ty rest d j cur. source_cachedInferLamsOut(CONS ty rest)d j cur=
   source_cachedBind(source_cachedAbstractRange ty d j)(\closedTy.
    source_cachedInferLamsOut rest d(j-1)(EForall closedTy cur)))`;;
let SOURCE_CACHED_INFER_LAMS_LEAF = new_definition
 `source_cachedInferLamsLeaf r d t k fvs stack=
   source_cachedBind(source_cachedInstRev t fvs 0)(\opened.
    source_cachedBind(source_cachedCallInfer r(d+k)opened)(\bt.
     source_cachedBind(source_cachedAbstractRange bt d k)(\cur.
      source_cachedInferLamsOut stack d(k-1)cur)))`;;
let SOURCE_CACHED_INFER_LAMS = new_recursive_definition num_RECURSION
 `(!r d t k fvs stack. source_cachedInferLams 0 r d t k fvs stack=
    source_cachedInferLamsLeaf r d t k fvs stack) /\
  (!fuel r d t k fvs stack. source_cachedInferLams(SUC fuel)r d t k fvs stack=
    match t with
     ELam ty body -> source_cachedBind(source_cachedInstRev ty fvs 0)(\openedTy.
      source_cachedBind(source_cachedCallInfer r(d+k)openedTy)(\tty.
       source_cachedBind(source_cachedCallWhnf r(d+k)tty)(\wtty.
        match wtty with
         ESort u -> source_cachedInferLams fuel r d body(SUC k)
          (APPEND fvs[EFVar(d+k)openedTy])(CONS openedTy stack)
        | _ -> source_cachedThrow(MK_source_error SourceInvalid SourceFormerSort))))
    | _ -> source_cachedInferLamsLeaf r d t k fvs stack)`;;
let SOURCE_CACHED_INFER_PIS_OUT = new_recursive_definition list_RECURSION
 `(!v. source_cachedInferPisOut [] v=source_cachedPure v) /\
  (!u rest v. source_cachedInferPisOut(CONS u rest)v=
    source_cachedInferPisOut rest(LIMax u v))`;;
let SOURCE_CACHED_INFER_PIS_LEAF = new_definition
 `source_cachedInferPisLeaf r d t k fvs stack=
   source_cachedBind(source_cachedInstRev t fvs 0)(\opened.
    source_cachedBind(source_cachedCallInfer r(d+k)opened)(\bt.
     source_cachedBind(source_cachedCallWhnf r(d+k)bt)(\wbt.
      match wbt with ESort v ->
       source_cachedBind(source_cachedInferPisOut stack v)(\iv.source_cachedPure(ESort iv))
      | _ -> source_cachedThrow(MK_source_error SourceInvalid SourceFormerSort))))`;;
let SOURCE_CACHED_INFER_PIS = new_recursive_definition num_RECURSION
 `(!r d t k fvs stack. source_cachedInferPis 0 r d t k fvs stack=
    source_cachedInferPisLeaf r d t k fvs stack) /\
  (!fuel r d t k fvs stack. source_cachedInferPis(SUC fuel)r d t k fvs stack=
    match t with
     EForall ty body -> source_cachedBind(source_cachedInstRev ty fvs 0)(\openedTy.
      source_cachedBind(source_cachedCallInfer r(d+k)openedTy)(\tty.
       source_cachedBind(source_cachedCallWhnf r(d+k)tty)(\wtty.
        match wtty with
         ESort u -> source_cachedInferPis fuel r d body(SUC k)
          (APPEND fvs[EFVar(d+k)openedTy])(CONS u stack)
        | _ -> source_cachedThrow(MK_source_error SourceInvalid SourceFormerSort))))
    | _ -> source_cachedInferPisLeaf r d t k fvs stack)`;;
let SOURCE_CACHED_SPINE_EMPTY = prove
 (`!full r depth ty accumulated st.
   source_cachedInferSpine full [] r depth ty accumulated st=
   INR(source_instantiateList(REVERSE accumulated)ty 0,st)`,
  REWRITE_TAC[SOURCE_CACHED_INFER_SPINE;SOURCE_CACHED_INST_REV;SOURCE_CACHED_PURE]);;
let SOURCE_CACHED_LAMS_EXHAUSTED = prove
 (`!r d t k fvs stack st.
   source_cachedInferLams 0 r d t k fvs stack st=source_cachedInferLamsLeaf r d t k fvs stack st`,
  REWRITE_TAC[SOURCE_CACHED_INFER_LAMS]);;
let SOURCE_CACHED_PIS_EXHAUSTED = prove
 (`!r d t k fvs stack st.
   source_cachedInferPis 0 r d t k fvs stack st=source_cachedInferPisLeaf r d t k fvs stack st`,
  REWRITE_TAC[SOURCE_CACHED_INFER_PIS]);;
let SOURCE_CACHED_PIS_OUT_STATE = prove
 (`!stack v st u next. source_cachedInferPisOut stack v st=INR(u,next) ==> next=st`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_CACHED_INFER_PIS_OUT;SOURCE_CACHED_PURE_RUN] THEN MESON_TAC[]);;
let SOURCE_CACHED_LAMS_OUT_STATE = prove
 (`!stack d j cur st value next.
   source_cachedInferLamsOut stack d j cur st=INR(value,next) ==> next=st`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_CACHED_INFER_LAMS_OUT;SOURCE_CACHED_PURE_RUN;
    SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_ABSTRACT_RANGE_RUN] THEN ASM_MESON_TAC[]);;
let source_cached_inference_loops_theorems=[
 "SOURCE_CACHED_SPINE_EMPTY",SOURCE_CACHED_SPINE_EMPTY;
 "SOURCE_CACHED_LAMS_EXHAUSTED",SOURCE_CACHED_LAMS_EXHAUSTED;
 "SOURCE_CACHED_PIS_EXHAUSTED",SOURCE_CACHED_PIS_EXHAUSTED;
 "SOURCE_CACHED_PIS_OUT_STATE",SOURCE_CACHED_PIS_OUT_STATE;
 "SOURCE_CACHED_LAMS_OUT_STATE",SOURCE_CACHED_LAMS_OUT_STATE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED INFERENCE LOOPS VERIFIED] %s\n%!" name)source_cached_inference_loops_theorems;;
