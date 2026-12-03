(* Ordered dynamic reads in CoreC.unfoldDefinitionI and reduceNatI,
   followed by the literal outer weak-head loop. The whole StateT result,
   including errors and cache writes, is compared at the final promise
   snapshot. Recursive core/whnf hypotheses belong to the later knot
   induction; none is an operational guard. *)
open Con_leche;;
open Source_inference;;
open Source_refinement_inference;;
open Source_native;;
open Source_literal_ops;;
open Source_cached_calls;;
open Source_cached_constant_reads;;
open Source_cached_leaf_refinement;;
open Source_cached_native_reduction;;
open Source_cached_whnf_loop;;
open Source_actual_promise_state_composition;;
open Source_actual_promise_core_spine;;
open Source_actual_promise_projection_reads;;

let SOURCE_PROMISE_QUERY_BIND_REFINES = prove
 (`!size sync fetch query next tail.
   source_promiseRefines size sync fetch
    (\slots.source_cachedPure(query slots:A)) /\
   (!answer:A.source_promiseRefines size sync(next answer)(tail answer)) ==>
   source_promiseRefines size sync(source_promiseBind fetch next)
    (\slots.tail(query slots)slots)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP SOURCE_PROMISE_BIND_REFINES) THEN
  REWRITE_TAC[SOURCE_CACHED_BIND;SOURCE_CACHED_PURE;SOURCE_BIND_INR;FST;SND]);;

let SOURCE_PROMISE_UNFOLD_DEFINITION = new_definition
 `source_promiseUnfoldDefinition fe size sync actor e=
   match getAppFn e with
    EConst n us -> source_promiseBind(source_promiseFindCached fe size sync actor n)
     (\info.match info with SOME(CIDefn cv body hint) ->
       if LENGTH us=LENGTH(cv_lparams cv) then
        source_promiseBind(source_promiseValueRun fe size sync actor n us)
         (\value.source_promiseLift(source_cachedPure(SOME(mkAppN value(getAppArgs e)))))
       else source_promiseLift(source_cachedPure NONE)
      | _ -> source_promiseLift(source_cachedPure NONE))
   | _ -> source_promiseLift(source_cachedPure NONE)`;;

let SOURCE_PROMISE_UNFOLD_DEFINITION_REFINES = prove
 (`!fe size sync actor e.source_promiseRefines size sync
   (source_promiseUnfoldDefinition fe size sync actor e)
   (\slots.source_cachedUnfoldDefinition(source_promiseIndex fe slots)e)`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn(e:kexpr)`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_PROMISE_UNFOLD_DEFINITION;SOURCE_CACHED_UNFOLD_DEFINITION] THEN
  TRY(REWRITE_TAC[SOURCE_PROMISE_LIFT_REFINES]) THEN
  MATCH_MP_TAC SOURCE_PROMISE_QUERY_BIND_REFINES THEN CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_PROMISE_FIND_CACHED_REFINES];
    X_GEN_TAC `info:constant_info option` THEN
    DISJ_CASES_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `ci:constant_info` ASSUME_TAC)
     (ISPEC `info:constant_info option`(cases "option")) THEN
    ASM_REWRITE_TAC[SOURCE_PROMISE_LIFT_REFINES] THEN
    STRUCT_CASES_TAC(ISPEC `ci:constant_info`(cases "constant_info")) THEN
    ASM_REWRITE_TAC[SOURCE_PROMISE_LIFT_REFINES] THEN
    COND_CASES_TAC THEN REWRITE_TAC[SOURCE_PROMISE_LIFT_REFINES] THEN
    MATCH_MP_TAC SOURCE_PROMISE_BIND_REFINES THEN
    REWRITE_TAC[SOURCE_PROMISE_VALUE_REFINES;SOURCE_PROMISE_LIFT_REFINES]]);;

let SOURCE_PROMISE_NAT_PAIR = new_definition
 `source_promiseNatPair wh d c failOnLits a b=
   source_promiseBind(wh d a)(\wa.
    match source_rawNatLit wa with NONE -> source_promiseLift(source_cachedPure NONE)
    | SOME n1 -> source_promiseBind(wh d b)(\wb.
      match source_rawNatLit wb with NONE -> source_promiseLift(source_cachedPure NONE)
      | SOME n2 -> if failOnLits then
         source_promiseLift(source_cachedThrow(MK_source_error SourceUnsupported SourceNativeNatUnsupported))
        else source_promiseLift(source_cachedPure(source_natOpResult c n1 n2))))`;;

let SOURCE_PROMISE_NAT_PAIR_REFINES = prove
 (`!size sync wh r.
   (!d e.source_promiseRefines size sync(wh d e)
    (\slots.source_cachedCallWhnf(r slots)d e)) ==>
   !d c failOnLits a b.source_promiseRefines size sync
    (source_promiseNatPair wh d c failOnLits a b)
    (\slots.source_cachedNatPair(r slots)d c failOnLits a b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_NAT_PAIR;SOURCE_CACHED_NAT_PAIR] THEN
  MATCH_MP_TAC SOURCE_PROMISE_BIND_REFINES THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `wa:kexpr` THEN
  STRUCT_CASES_TAC(ISPEC `source_rawNatLit wa`(cases "option")) THEN
  REWRITE_TAC[SOURCE_PROMISE_LIFT_REFINES] THEN
  MATCH_MP_TAC SOURCE_PROMISE_BIND_REFINES THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `wb:kexpr` THEN
  STRUCT_CASES_TAC(ISPEC `source_rawNatLit wb`(cases "option")) THEN
  REWRITE_TAC[SOURCE_PROMISE_LIFT_REFINES] THEN
  COND_CASES_TAC THEN REWRITE_TAC[SOURCE_PROMISE_LIFT_REFINES]);;

let SOURCE_PROMISE_NAT_FALLBACK = new_definition
 `source_promiseNatFallback fe size sync actor wh d c a b=
   if MEM c source_natWfNames then
    source_promiseBind(source_promiseGuardList source_promiseNatGuards fe size sync actor)
     (\supported.if supported then source_promiseNatPair wh d c T a b
      else source_promiseLift(source_cachedPure NONE))
   else source_promiseLift(source_cachedPure NONE)`;;

let SOURCE_PROMISE_NAT_FALLBACK_REFINES = prove
 (`!fe size sync actor wh r.
   (!d e.source_promiseRefines size sync(wh d e)
    (\slots.source_cachedCallWhnf(r slots)d e)) ==>
   !d c a b.source_promiseRefines size sync
    (source_promiseNatFallback fe size sync actor wh d c a b)
    (\slots.if MEM c source_natWfNames /\ source_indexedNatSupported(source_promiseIndex fe slots)
      then source_cachedNatPair(r slots)d c T a b else source_cachedPure NONE)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_NAT_FALLBACK] THEN
  ASM_CASES_TAC `MEM (c:kname) source_natWfNames` THEN
  ASM_REWRITE_TAC[SOURCE_PROMISE_LIFT_REFINES] THEN
  MATCH_MP_TAC SOURCE_PROMISE_QUERY_BIND_REFINES THEN CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_PROMISE_NAT_SUPPORTED_REFINES];
    X_GEN_TAC `supported:bool` THEN BOOL_CASES_TAC `supported:bool` THEN
    ASM_REWRITE_TAC[SOURCE_PROMISE_LIFT_REFINES] THEN
    MATCH_MP_TAC SOURCE_PROMISE_NAT_PAIR_REFINES THEN ASM_REWRITE_TAC[]]);;

let SOURCE_PROMISE_REDUCE_NAT = new_definition
 `source_promiseReduceNat fe size sync actor wh d e=match e with
   EApp(EConst c [])a -> if c=natSuccName then
    source_promiseBind(source_promiseGuardList source_promiseNatGuards fe size sync actor)
     (\supported.if supported then source_promiseBind(wh d a)
       (\wa.source_promiseLift(source_cachedPure(match source_rawNatLit wa with
         SOME n -> SOME(ELit(LitNat(n+1))) | NONE -> NONE)))
      else source_promiseLift(source_cachedPure NONE))
    else source_promiseLift(source_cachedPure NONE)
  | EApp(EApp(EConst c [])a)b -> if MEM c source_natBinaryNames then
    source_promiseBind(source_promiseFindCached fe size sync actor c)
     (\info.if (match info with SOME(CIDefn cv value hint) -> T | _ -> F)
       then source_promiseNatPair wh d c F a b
       else source_promiseNatFallback fe size sync actor wh d c a b)
    else source_promiseNatFallback fe size sync actor wh d c a b
  | _ -> source_promiseLift(source_cachedPure NONE)`;;

let SOURCE_PROMISE_REDUCE_NAT_REFINES = prove
 (`!fe size sync actor wh r.
   (!d e.source_promiseRefines size sync(wh d e)
    (\slots.source_cachedCallWhnf(r slots)d e)) ==>
   !d e.source_promiseRefines size sync
    (source_promiseReduceNat fe size sync actor wh d e)
    (\slots.source_cachedReduceNat(r slots)(source_promiseIndex fe slots)d e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_REDUCE_NAT;SOURCE_CACHED_REDUCE_NAT;
    SOURCE_INDEXED_NAT_OP_STORED] THEN
  REPEAT(source_refinement_match_case_tac THEN ASM_REWRITE_TAC[]) THEN
  TRY(REWRITE_TAC[SOURCE_PROMISE_LIFT_REFINES]) THEN
  REPEAT(source_refinement_cond_tac THEN ASM_REWRITE_TAC[]) THEN
  TRY(MATCH_MP_TAC SOURCE_PROMISE_NAT_FALLBACK_REFINES THEN ASM_REWRITE_TAC[]) THEN
  TRY(REWRITE_TAC[SOURCE_PROMISE_LIFT_REFINES]) THEN
  MATCH_MP_TAC SOURCE_PROMISE_QUERY_BIND_REFINES THEN CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_PROMISE_NAT_SUPPORTED_REFINES;SOURCE_PROMISE_FIND_CACHED_REFINES];
    REPEAT GEN_TAC THEN REPEAT(source_refinement_match_case_tac THEN ASM_REWRITE_TAC[]) THEN
    REPEAT(source_refinement_cond_tac THEN ASM_REWRITE_TAC[]) THEN
    TRY(REWRITE_TAC[SOURCE_PROMISE_LIFT_REFINES]) THEN
    TRY(MATCH_MP_TAC SOURCE_PROMISE_NAT_PAIR_REFINES THEN ASM_REWRITE_TAC[]) THEN
    TRY(MATCH_MP_TAC SOURCE_PROMISE_NAT_FALLBACK_REFINES THEN ASM_REWRITE_TAC[]) THEN
    MATCH_MP_TAC SOURCE_PROMISE_BIND_REFINES THEN ASM_REWRITE_TAC[] THEN
    GEN_TAC THEN REWRITE_TAC[SOURCE_PROMISE_LIFT_REFINES]]);;

let SOURCE_PROMISE_WHNF_STEP = new_definition
 `source_promiseWhnfStep fe size sync actor core wh d k e=
   source_promiseBind(core F d e)(\e1.
    source_promiseBind(source_promiseReduceNat fe size sync actor wh d e1)(\native.
     match native with SOME e2 -> k e2 | NONE ->
      source_promiseBind(source_promiseUnfoldDefinition fe size sync actor e1)(\delta.
       match delta with SOME e2 -> k e2 | NONE -> source_promiseLift(source_cachedPure e1))))`;;

let SOURCE_PROMISE_WHNF_STEP_REFINES = prove
 (`!fe size sync actor core wh r d k tail.
   (!cheap d e.source_promiseRefines size sync(core cheap d e)
    (\slots.source_cachedCallWhnfCore(r slots)cheap d e)) /\
   (!d e.source_promiseRefines size sync(wh d e)
    (\slots.source_cachedCallWhnf(r slots)d e)) /\
   (!e.source_promiseRefines size sync(k e)(\slots.tail slots e)) ==>
   !e.source_promiseRefines size sync(source_promiseWhnfStep fe size sync actor core wh d k e)
    (\slots.source_cachedWhnfStep(r slots)(source_promiseIndex fe slots)d(tail slots)e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_WHNF_STEP;SOURCE_CACHED_WHNF_STEP] THEN
  MATCH_MP_TAC SOURCE_PROMISE_BIND_REFINES THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `e1:kexpr` THEN MATCH_MP_TAC SOURCE_PROMISE_BIND_REFINES THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_PROMISE_REDUCE_NAT_REFINES THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `native:kexpr option`] THEN
  STRUCT_CASES_TAC(ISPEC `native:kexpr option`(cases "option")) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_PROMISE_BIND_REFINES THEN CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_PROMISE_UNFOLD_DEFINITION_REFINES];
    X_GEN_TAC `delta:kexpr option` THEN
    STRUCT_CASES_TAC(ISPEC `delta:kexpr option`(cases "option")) THEN
    ASM_REWRITE_TAC[SOURCE_PROMISE_LIFT_REFINES]]);;

let SOURCE_PROMISE_WHNF_LOOP = new_recursive_definition num_RECURSION
 `(!fe size sync actor core wh d e.source_promiseWhnfLoop 0 fe size sync actor core wh d e=
    source_promiseLift(source_cachedThrow(MK_source_error SourceInternal SourceCoreWhnfLoopFuel))) /\
  (!n fe size sync actor core wh d e.source_promiseWhnfLoop(SUC n)fe size sync actor core wh d e=
    source_promiseWhnfStep fe size sync actor core wh d
     (source_promiseWhnfLoop n fe size sync actor core wh d)e)`;;

let SOURCE_PROMISE_WHNF_LOOP_REFINES = prove
 (`!n fe size sync actor core wh r.
   (!cheap d e.source_promiseRefines size sync(core cheap d e)
    (\slots.source_cachedCallWhnfCore(r slots)cheap d e)) /\
   (!d e.source_promiseRefines size sync(wh d e)
    (\slots.source_cachedCallWhnf(r slots)d e)) ==>
   !d e.source_promiseRefines size sync(source_promiseWhnfLoop n fe size sync actor core wh d e)
    (\slots.source_cachedWhnfLoop n(r slots)(source_promiseIndex fe slots)d e)`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_PROMISE_WHNF_LOOP;SOURCE_CACHED_WHNF_LOOP;SOURCE_PROMISE_LIFT_REFINES];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_PROMISE_WHNF_LOOP;SOURCE_CACHED_WHNF_LOOP] THEN
    MATCH_MP_TAC SOURCE_PROMISE_WHNF_STEP_REFINES THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `next:kexpr` THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let SOURCE_PROMISE_WHNF_BODY = new_definition
 `source_promiseWhnfBody fe size sync actor core wh d e=
   source_promiseWhnfLoop source_whnfLoopFuel fe size sync actor core wh d e`;;

let SOURCE_PROMISE_WHNF_BODY_REFINES = prove
 (`!fe size sync actor core wh r.
   (!cheap d e.source_promiseRefines size sync(core cheap d e)
    (\slots.source_cachedCallWhnfCore(r slots)cheap d e)) /\
   (!d e.source_promiseRefines size sync(wh d e)
    (\slots.source_cachedCallWhnf(r slots)d e)) ==>
   !d e.source_promiseRefines size sync(source_promiseWhnfBody fe size sync actor core wh d e)
    (\slots.source_cachedWhnfBody(r slots)(source_promiseIndex fe slots)d e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_WHNF_BODY;SOURCE_CACHED_WHNF_BODY] THEN
  MATCH_MP_TAC SOURCE_PROMISE_WHNF_LOOP_REFINES THEN ASM_REWRITE_TAC[]);;

let SOURCE_PROMISE_MEMO_WHNF_REFINES = prove
 (`!fe size sync actor core wh r.
   (!cheap d e.source_promiseRefines size sync(core cheap d e)
    (\slots.source_cachedCallWhnfCore(r slots)cheap d e)) /\
   (!d e.source_promiseRefines size sync(wh d e)
    (\slots.source_cachedCallWhnf(r slots)d e)) ==>
   !d e.source_promiseRefines size sync
    (source_promiseMemoUnary SourceMemoWhnf(source_promiseWhnfBody fe size sync actor core wh)d e)
    (\slots.source_cachedMemoUnary SourceMemoWhnf
      (source_cachedWhnfBody(r slots)(source_promiseIndex fe slots))d e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  MATCH_MP_TAC SOURCE_PROMISE_MEMO_UNARY_REFINES THEN
  MATCH_MP_TAC SOURCE_PROMISE_WHNF_BODY_REFINES THEN ASM_REWRITE_TAC[]);;

let source_actual_promise_whnf_reads_theorems=[
 "SOURCE_PROMISE_QUERY_BIND_REFINES",SOURCE_PROMISE_QUERY_BIND_REFINES;
 "SOURCE_PROMISE_UNFOLD_DEFINITION_REFINES",SOURCE_PROMISE_UNFOLD_DEFINITION_REFINES;
 "SOURCE_PROMISE_NAT_PAIR_REFINES",SOURCE_PROMISE_NAT_PAIR_REFINES;
 "SOURCE_PROMISE_NAT_FALLBACK_REFINES",SOURCE_PROMISE_NAT_FALLBACK_REFINES;
 "SOURCE_PROMISE_REDUCE_NAT_REFINES",SOURCE_PROMISE_REDUCE_NAT_REFINES;
 "SOURCE_PROMISE_WHNF_STEP_REFINES",SOURCE_PROMISE_WHNF_STEP_REFINES;
 "SOURCE_PROMISE_WHNF_LOOP_REFINES",SOURCE_PROMISE_WHNF_LOOP_REFINES;
 "SOURCE_PROMISE_WHNF_BODY_REFINES",SOURCE_PROMISE_WHNF_BODY_REFINES;
 "SOURCE_PROMISE_MEMO_WHNF_REFINES",SOURCE_PROMISE_MEMO_WHNF_REFINES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL PROMISE WHNF READS VERIFIED] %s\n%!" name)source_actual_promise_whnf_reads_theorems;;
