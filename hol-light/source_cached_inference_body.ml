(* Actual CoreC inference dispatch at logical expression views. Full
   inference uses the bulk spine/telescope loops; IO uses its own spine
   and chained binder/let clauses. Constant reads retain CState writes.
   Runtime XP/arena representation is a separate refinement obligation. *)
open Con_leche;;
open Source_inference;;
open Source_cached_calls;;
open Source_cached_inference_operations;;
open Source_cached_inference_loops;;
open Source_cached_constant_reads;;
open Source_indexed_env;;
open Source_indexed_literal_guards;;
let SOURCE_CACHED_INDEXED_STRUCT_LIKE = new_definition
 `source_cachedIndexedStructLike fe cn sn i nArgs <=> cn=sn /\
   (?cv caps ctor ccv np nf.
    source_indexedFind fe cn=SOME(CIIndAll cv caps) /\ caps_ctors caps=[ctor] /\
    caps_nparams caps<nArgs /\ source_indexedFind fe ctor=SOME(CICtor ccv np nf) /\ i<nf)`;;
let SOURCE_CACHED_PROJECTION_MISS = new_definition
 `source_cachedProjectionMiss fe cn sn i nArgs=
   if ~(source_indexedFindTable fe cn=NONE) then MK_source_error SourceInvalid SourceFieldIndex
   else if source_cachedIndexedStructLike fe cn sn i nArgs
    then MK_source_error SourceUnsupported SourceMissingContainer
    else MK_source_error SourceInvalid SourceMissingContainer`;;
let SOURCE_CACHED_INFER_PROJECTION = new_definition
 `source_cachedInferProjection fe sn i pe te=
   match getAppFn te with EConst cn us ->
    (match source_indexedFindProj fe cn i with
      SOME entry ->
       source_cachedBind(source_cachedRequire(cn=sn)SourceInvalid SourceMissingContainer)(\unused.
        source_cachedBind(source_cachedRequire(LENGTH(getAppArgs te)=source_pe_numparams entry)
          SourceInvalid SourceContainerParameters)(\unused.
         if LENGTH us=LENGTH(source_pe_levelparams entry) then
          source_cachedBind(source_cachedRequire(source_entryFireOk entry us)
            SourceInvalid SourceLargePropElimination)(\unused.
           source_cachedPure(source_typeAt entry us(getAppArgs te)pe))
         else source_cachedThrow(MK_source_error SourceUnsupported SourceMissingContainer)))
     | NONE -> source_cachedThrow(source_cachedProjectionMiss fe cn sn i(LENGTH(getAppArgs te))))
   | _ -> source_cachedThrow(MK_source_error SourceInvalid SourceMissingContainer)`;;
let SOURCE_CACHED_INFER_BODY = new_recursive_definition expr_RECURSION
 `(!r fe d i. source_cachedInferBody r fe d(EBVar i)=
    source_cachedThrow(MK_source_error SourceUnsupported SourceLooseVariable)) /\
  (!r fe d i ty. source_cachedInferBody r fe d(EFVar i ty)=
    if i<d then source_cachedPure ty
    else source_cachedThrow(MK_source_error SourceInvalid SourceFreeVariable)) /\
  (!r fe d u. source_cachedInferBody r fe d(ESort u)=source_cachedPure(ESort(LSucc u))) /\
  (!r fe d n us. source_cachedInferBody r fe d(EConst n us)=
    match source_indexedFind fe n with
     NONE -> source_cachedThrow(MK_source_error
      (if n=source_sorryAxName then SourceUnsupported else SourceInvalid)SourceUnresolvedConstant)
    | SOME ci -> source_cachedBind
      (source_cachedRequire(LENGTH us=LENGTH(cv_lparams(toConstantVal ci)))
       SourceInvalid SourceContainerLevels)(\unused.source_cachedTypeAt fe n n us)) /\
  (!r fe d f a. source_cachedInferBody r fe d(EApp f a)=
    source_cachedBind(source_cachedCallInfer r d(getAppFn(EApp f a)))(\ty.
     source_cachedInferSpine T(getAppArgs(EApp f a))r d ty [])) /\
  (!r fe d ty body. source_cachedInferBody r fe d(ELam ty body)=
    source_cachedBind(source_cachedCallInfer r d ty)(\tty.
     source_cachedBind(source_cachedCallWhnf r d tty)(\wtty.
      match wtty with
       ESort u -> source_cachedInferLams source_cachedPeelFuel r d body 1[EFVar d ty][ty]
      | _ -> source_cachedThrow(MK_source_error SourceInvalid SourceFormerSort)))) /\
  (!r fe d ty body. source_cachedInferBody r fe d(EForall ty body)=
    source_cachedBind(source_cachedCallInfer r d ty)(\tty.
     source_cachedBind(source_cachedCallWhnf r d tty)(\wtty.
      match wtty with
       ESort u -> source_cachedInferPis source_cachedPeelFuel r d body 1[EFVar d ty][u]
      | _ -> source_cachedThrow(MK_source_error SourceInvalid SourceFormerSort)))) /\
  (!r fe d ty value body. source_cachedInferBody r fe d(ELet ty value body)=
    source_cachedBind(source_cachedCallInfer r d ty)(\tty.
     source_cachedBind(source_cachedEnsureSort r d tty)(\sort.
      source_cachedBind(source_cachedCallInfer r d value)(\tv.
       source_cachedBind(source_cachedCallDefeq r d tv ty)(\eq.
        source_cachedBind(source_cachedRequire eq SourceInvalid SourceParameterMismatch)(\unused.
         source_cachedBind(source_cachedInstOne body value 0)(\opened.
          source_cachedCallInfer r d opened))))))) /\
  (!r fe d l. source_cachedInferBody r fe d(ELit l)=match l with
    LitNat n -> if source_indexedNatSupported fe then source_cachedPure(EConst natName [])
      else source_cachedThrow(MK_source_error SourceInvalid SourceUnresolvedConstant)
   | LitStr s -> if source_indexedStrSupported fe then source_cachedPure(EConst source_stringName [])
      else source_cachedThrow(MK_source_error SourceUnsupported SourceUnresolvedConstant)) /\
  (!r fe d sn i pe. source_cachedInferBody r fe d(EProj sn i pe)=
    source_cachedBind(source_cachedCallInfer r d pe)(\tpe.
     source_cachedBind(source_cachedCallWhnf r d tpe)(\te.
      source_cachedInferProjection fe sn i pe te)))`;;
let SOURCE_CACHED_INFER_IO_BODY = new_definition
 `source_cachedInferIOBody r fe d e=match e with
   EApp f a -> source_cachedBind(source_cachedCallInfer r d(getAppFn e))(\ty.
    source_cachedInferSpine F(getAppArgs e)r d ty [])
  | EForall ty body -> source_cachedBind(source_cachedCallInfer r d ty)(\tty.
    source_cachedBind(source_cachedCallWhnf r d tty)(\wtty.
     match wtty with ESort u ->
      source_cachedBind(source_cachedInstOne body(EFVar d ty)0)(\opened.
       source_cachedBind(source_cachedCallInfer r(SUC d)opened)(\bt.
        source_cachedBind(source_cachedEnsureSort r(SUC d)bt)(\v.
         source_cachedPure(ESort(LIMax u v)))))
     | _ -> source_cachedThrow(MK_source_error SourceInvalid SourceFormerSort)))
  | ELam ty body -> source_cachedBind(source_cachedInstOne body(EFVar d ty)0)(\opened.
    source_cachedBind(source_cachedCallInfer r(SUC d)opened)(\bt.
     source_cachedBind(source_cachedAbstractOne bt d)(\closedTy.
      source_cachedPure(EForall ty closedTy))))
  | ELet ty value body -> source_cachedBind(source_cachedInstOne body value 0)(\opened.
    source_cachedCallInfer r d opened)
  | _ -> source_cachedInferBody r fe d e`;;
let SOURCE_CACHED_INFER_CONST_RUN = prove
 (`!r fe d n us st value next.
   source_cachedInferBody r fe d(EConst n us)st=INR(value,next) ==>
   ?ci. source_indexedFind fe n=SOME ci /\
    LENGTH us=LENGTH(cv_lparams(toConstantVal ci)) /\
    source_cachedTypeAt fe n n us st=INR(value,next)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_INFER_BODY] THEN
  STRUCT_CASES_TAC(ISPEC `source_indexedFind fe n`(cases "option")) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_THROW;distinctness "sum";SOURCE_CACHED_BIND_RUN;
   SOURCE_CACHED_REQUIRE_RUN] THEN MESON_TAC[]);;
let SOURCE_CACHED_IO_LET_RUN = prove
 (`!r fe d ty value body st.
   source_cachedInferIOBody(source_cachedIOView r)fe d(ELet ty value body)st=
   source_cachedCallIO r d(source_inst1 value 0 body)st`,
  REWRITE_TAC[SOURCE_CACHED_INFER_IO_BODY;SOURCE_CACHED_INST_ONE;SOURCE_CACHED_BIND;
   SOURCE_CACHED_PURE;SOURCE_BIND_INR;FST;SND;SOURCE_CACHED_IO_VIEW_FIELDS]);;
let SOURCE_CACHED_INFER_SORT_RUN = prove
 (`!r fe d u st. source_cachedInferBody r fe d(ESort u)st=INR(ESort(LSucc u),st)`,
  REWRITE_TAC[SOURCE_CACHED_INFER_BODY;SOURCE_CACHED_PURE]);;
let source_cached_inference_body_theorems=[
 "SOURCE_CACHED_INFER_CONST_RUN",SOURCE_CACHED_INFER_CONST_RUN;
 "SOURCE_CACHED_IO_LET_RUN",SOURCE_CACHED_IO_LET_RUN;
 "SOURCE_CACHED_INFER_SORT_RUN",SOURCE_CACHED_INFER_SORT_RUN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED INFERENCE BODY VERIFIED] %s\n%!" name)source_cached_inference_body_theorems;;
