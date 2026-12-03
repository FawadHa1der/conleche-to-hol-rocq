(* Source-only draft: not compiled or kernel checked.
   Dynamic reads of CoreC.inferBodyI. The initial constant lookup is kept
   even when constTyAtM subsequently hits its cache. A projection miss
   performs findTable? after findProj?, then short-circuits the structure
   and constructor lookups exactly as Kernel.Core.projMissError does.
   No final-snapshot lookup or semantic oracle occurs in the operations. *)
open Con_leche;;
open Source_inference;;
open Source_refinement_inference;;
open Source_cached_calls;;
open Source_cached_inference_operations;;
open Source_cached_inference_body;;
open Source_indexed_env;;
open Source_indexed_literal_guards;;
open Source_actual_promise_protocol;;
open Source_actual_promise_force;;
open Source_actual_promise_index_reads;;
open Source_actual_promise_cached_reads;;
open Source_actual_promise_state_composition;;
open Source_actual_promise_core_spine;;
open Source_actual_promise_projection_reads;;
open Source_actual_promise_whnf_reads;;
open Source_actual_promise_infer_body_ops;;

(* The missing primitive is the ordinary indexed table query lifted into
   the cached-state relation. It does not change the expression cache. *)
let SOURCE_PROMISE_INFER_TABLE_CACHED = new_definition
 `source_promiseInferTableCached fe size sync actor name st before commands result after <=>
   ?answer.source_promiseIndexTableRun fe size sync actor name before commands answer after /\
    result=INR(answer,st)`;;
let SOURCE_PROMISE_INFER_TABLE_CACHED_REFINES = prove
 (`!fe size sync actor name.source_promiseRefines size sync
   (source_promiseInferTableCached fe size sync actor name)
   (\slots.source_cachedPure(source_indexedFindTable(source_promiseIndex fe slots)name))`,
  REWRITE_TAC[SOURCE_PROMISE_REFINES;SOURCE_PROMISE_INFER_TABLE_CACHED;SOURCE_CACHED_PURE] THEN
  MESON_TAC[SOURCE_PROMISE_INDEX_TABLE_PROGRESS;SOURCE_PROMISE_INDEX_TABLE_FINAL]);;

let rec source_promise_infer_read_tac facts : tactic = fun goal ->
 (FIRST[
   MATCH_ACCEPT_TAC SOURCE_PROMISE_LIFT_REFINES;
   FIRST_ASSUM MATCH_ACCEPT_TAC;
   FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] THEN NO_TAC);
   FIRST(List.map(fun th -> MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] THEN NO_TAC)facts);
   MATCH_MP_TAC SOURCE_PROMISE_QUERY_BIND_REFINES THEN CONJ_TAC THENL
    [source_promise_infer_read_tac facts;
     GEN_TAC THEN source_promise_infer_read_tac facts];
   MATCH_MP_TAC SOURCE_PROMISE_BIND_REFINES THEN CONJ_TAC THENL
    [source_promise_infer_read_tac facts;
     GEN_TAC THEN source_promise_infer_read_tac facts];
   source_refinement_cond_tac THEN ASM_REWRITE_TAC[] THEN source_promise_infer_read_tac facts;
   source_refinement_match_case_tac THEN ASM_REWRITE_TAC[] THEN source_promise_infer_read_tac facts])goal;;

let SOURCE_CACHED_INFER_STRUCT_LIKE_CASES = prove
 (`!fe cn sn i nArgs.source_cachedIndexedStructLike fe cn sn i nArgs <=>
   (if cn=sn then
     match source_indexedFind fe cn with
      SOME(CIIndAll cv caps) ->
       (match caps_ctors caps with
         [ctor] -> caps_nparams caps<nArgs /\
          (match source_indexedFind fe ctor with SOME(CICtor ccv np nf) -> i<nf | _ -> F)
        | _ -> F)
     | _ -> F
    else F)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_INDEXED_STRUCT_LIKE] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT(source_refinement_match_case_tac THEN
   ASM_REWRITE_TAC[distinctness "option";injectivity "option";
    distinctness "constant_info";injectivity "constant_info";
    distinctness "list";injectivity "list"]) THEN
  ASM_MESON_TAC[distinctness "option";injectivity "option";
   distinctness "constant_info";injectivity "constant_info";
   distinctness "list";injectivity "list"]);;

let SOURCE_PROMISE_INFER_STRUCT_LIKE = new_definition
 `source_promiseInferStructLike fe size sync actor cn sn i nArgs=
   if cn=sn then source_promiseBind(source_promiseFindCached fe size sync actor cn)
    (\info.match info with SOME(CIIndAll cv caps) ->
      (match caps_ctors caps with [ctor] ->
        if caps_nparams caps<nArgs then
         source_promiseBind(source_promiseFindCached fe size sync actor ctor)
          (\ctorInfo.source_promiseLift(source_cachedPure
            (match ctorInfo with SOME(CICtor ccv np nf) -> i<nf | _ -> F)))
        else source_promiseLift(source_cachedPure F)
       | _ -> source_promiseLift(source_cachedPure F))
     | _ -> source_promiseLift(source_cachedPure F))
   else source_promiseLift(source_cachedPure F)`;;
let SOURCE_PROMISE_INFER_STRUCT_LIKE_REFINES = prove
 (`!fe size sync actor cn sn i nArgs.source_promiseRefines size sync
   (source_promiseInferStructLike fe size sync actor cn sn i nArgs)
   (\slots.source_cachedPure(source_cachedIndexedStructLike(source_promiseIndex fe slots)cn sn i nArgs))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_INFER_STRUCT_LIKE;SOURCE_CACHED_INFER_STRUCT_LIKE_CASES] THEN
  source_promise_infer_read_tac[SOURCE_PROMISE_FIND_CACHED_REFINES]);;

let SOURCE_PROMISE_INFER_PROJECTION_MISS = new_definition
 `source_promiseInferProjectionMiss fe size sync actor cn sn i nArgs=
   source_promiseBind(source_promiseInferTableCached fe size sync actor cn)(\table.
    if ~(table=NONE) then source_promiseLift(source_cachedPure
      (MK_source_error SourceInvalid SourceFieldIndex))
    else source_promiseBind(source_promiseInferStructLike fe size sync actor cn sn i nArgs)
     (\like.source_promiseLift(source_cachedPure
       (if like then MK_source_error SourceUnsupported SourceMissingContainer
        else MK_source_error SourceInvalid SourceMissingContainer))))`;;
let SOURCE_PROMISE_INFER_PROJECTION_MISS_REFINES = prove
 (`!fe size sync actor cn sn i nArgs.source_promiseRefines size sync
   (source_promiseInferProjectionMiss fe size sync actor cn sn i nArgs)
   (\slots.source_cachedPure(source_cachedProjectionMiss(source_promiseIndex fe slots)cn sn i nArgs))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_INFER_PROJECTION_MISS;SOURCE_CACHED_PROJECTION_MISS] THEN
  source_promise_infer_read_tac[SOURCE_PROMISE_INFER_TABLE_CACHED_REFINES;
    SOURCE_PROMISE_INFER_STRUCT_LIKE_REFINES]);;

let SOURCE_PROMISE_INFER_PROJECTION = new_definition
 `source_promiseInferProjection fe size sync actor sn i pe te=
   match getAppFn te with EConst cn us ->
    source_promiseBind(source_promiseProjCached fe size sync actor cn i)(\found.
     match found with
      SOME entry ->
       source_promiseBind(source_promiseLift
        (source_cachedRequire(cn=sn)SourceInvalid SourceMissingContainer))(\unused.
        source_promiseBind(source_promiseLift
         (source_cachedRequire(LENGTH(getAppArgs te)=source_pe_numparams entry)
           SourceInvalid SourceContainerParameters))(\unused.
          if LENGTH us=LENGTH(source_pe_levelparams entry) then
           source_promiseBind(source_promiseLift
            (source_cachedRequire(source_entryFireOk entry us)
              SourceInvalid SourceLargePropElimination))(\unused.
             source_promiseLift(source_cachedPure(source_typeAt entry us(getAppArgs te)pe)))
          else source_promiseLift(source_cachedThrow
            (MK_source_error SourceUnsupported SourceMissingContainer))))
     | NONE -> source_promiseBind
        (source_promiseInferProjectionMiss fe size sync actor cn sn i(LENGTH(getAppArgs te)))
        (\err.source_promiseLift(source_cachedThrow err)))
   | _ -> source_promiseLift(source_cachedThrow
     (MK_source_error SourceInvalid SourceMissingContainer))`;;
let SOURCE_PROMISE_INFER_PROJECTION_REFINES = prove
 (`!fe size sync actor sn i pe te.source_promiseRefines size sync
   (source_promiseInferProjection fe size sync actor sn i pe te)
   (\slots.source_cachedInferProjection(source_promiseIndex fe slots)sn i pe te)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_INFER_PROJECTION;SOURCE_CACHED_INFER_PROJECTION] THEN
  source_promise_infer_read_tac[SOURCE_PROMISE_PROJ_CACHED_REFINES;
    SOURCE_PROMISE_INFER_PROJECTION_MISS_REFINES]);;

let SOURCE_PROMISE_INFER_CONSTANT = new_definition
 `source_promiseInferConstant fe size sync actor n us=
   source_promiseBind(source_promiseFindCached fe size sync actor n)(\found.
    match found with
     NONE -> source_promiseLift(source_cachedThrow(MK_source_error
      (if n=source_sorryAxName then SourceUnsupported else SourceInvalid)SourceUnresolvedConstant))
    | SOME ci -> source_promiseBind
      (source_promiseLift(source_cachedRequire(LENGTH us=LENGTH(cv_lparams(toConstantVal ci)))
        SourceInvalid SourceContainerLevels))
      (\unused.source_promiseTypeRun fe size sync actor n us))`;;
let SOURCE_PROMISE_INFER_CONSTANT_REFINES = prove
 (`!fe size sync actor n us.source_promiseRefines size sync
   (source_promiseInferConstant fe size sync actor n us)
   (\slots.match source_indexedFind(source_promiseIndex fe slots)n with
     NONE -> source_cachedThrow(MK_source_error
      (if n=source_sorryAxName then SourceUnsupported else SourceInvalid)SourceUnresolvedConstant)
    | SOME ci -> source_cachedBind
      (source_cachedRequire(LENGTH us=LENGTH(cv_lparams(toConstantVal ci)))
        SourceInvalid SourceContainerLevels)
      (\unused.source_cachedTypeAt(source_promiseIndex fe slots)n n us))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROMISE_INFER_CONSTANT] THEN
  source_promise_infer_read_tac[SOURCE_PROMISE_FIND_CACHED_REFINES;
    SOURCE_PROMISE_TYPE_REFINES]);;

let SOURCE_PROMISE_INFER_LITERAL = new_definition
 `source_promiseInferLiteral fe size sync actor l=match l with
   LitNat n -> source_promiseBind
    (source_promiseGuardList source_promiseNatGuards fe size sync actor)(\supported.
     source_promiseLift(if supported then source_cachedPure(EConst natName [])
      else source_cachedThrow(MK_source_error SourceInvalid SourceUnresolvedConstant)))
  | LitStr s -> source_promiseBind
    (source_promiseGuardList source_promiseStringGuards fe size sync actor)(\supported.
     source_promiseLift(if supported then source_cachedPure(EConst source_stringName [])
      else source_cachedThrow(MK_source_error SourceUnsupported SourceUnresolvedConstant)))`;;
let SOURCE_PROMISE_INFER_LITERAL_REFINES = prove
 (`!fe size sync actor l.source_promiseRefines size sync
   (source_promiseInferLiteral fe size sync actor l)
   (\slots.match l with
     LitNat n -> if source_indexedNatSupported(source_promiseIndex fe slots)
       then source_cachedPure(EConst natName [])
       else source_cachedThrow(MK_source_error SourceInvalid SourceUnresolvedConstant)
    | LitStr s -> if source_indexedStrSupported(source_promiseIndex fe slots)
       then source_cachedPure(EConst source_stringName [])
       else source_cachedThrow(MK_source_error SourceUnsupported SourceUnresolvedConstant))`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `l:kliteral`(cases "kliteral")) THEN
  REWRITE_TAC[SOURCE_PROMISE_INFER_LITERAL] THEN
  source_promise_infer_read_tac[SOURCE_PROMISE_NAT_SUPPORTED_REFINES;
    SOURCE_PROMISE_STRING_SUPPORTED_REFINES]);;

let source_actual_promise_infer_body_reads_theorems=[
 "SOURCE_PROMISE_INFER_TABLE_CACHED_REFINES",SOURCE_PROMISE_INFER_TABLE_CACHED_REFINES;
 "SOURCE_CACHED_INFER_STRUCT_LIKE_CASES",SOURCE_CACHED_INFER_STRUCT_LIKE_CASES;
 "SOURCE_PROMISE_INFER_STRUCT_LIKE_REFINES",SOURCE_PROMISE_INFER_STRUCT_LIKE_REFINES;
 "SOURCE_PROMISE_INFER_PROJECTION_MISS_REFINES",SOURCE_PROMISE_INFER_PROJECTION_MISS_REFINES;
 "SOURCE_PROMISE_INFER_PROJECTION_REFINES",SOURCE_PROMISE_INFER_PROJECTION_REFINES;
 "SOURCE_PROMISE_INFER_CONSTANT_REFINES",SOURCE_PROMISE_INFER_CONSTANT_REFINES;
 "SOURCE_PROMISE_INFER_LITERAL_REFINES",SOURCE_PROMISE_INFER_LITERAL_REFINES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then
 failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROMISE INFER BODY READS VERIFIED] %s\n%!" name)
 source_actual_promise_infer_body_reads_theorems;;
