(* Actual core-normalization step and its independent source loop counter.
   Every branch retains the whole checker result and all ordered force
   commands. Recursive core/whnf/inference/equality laws below are local
   hypotheses for the six-slot induction, not operational preconditions. *)
open Con_leche;;
open Source_inference;;
open Source_cached_calls;;
open Source_cached_core_loop;;
open Source_cached_memo_wrappers;;
open Source_cached_inference_operations;;
open Source_actual_promise_protocol;;
open Source_actual_promise_force;;
open Source_actual_promise_index_reads;;
open Source_actual_promise_state_composition;;
open Source_actual_promise_core_spine;;
open Source_actual_promise_projection_reads;;
open Source_actual_promise_iota_firing;;
open Source_actual_promise_major_reads;;
let SOURCE_PROMISE_CORE_STEP = new_definition
 `source_promiseCoreStep mode fe size sync actor io wh infer eq core cheap d e=match e with
   EApp f a -> source_promiseBind(core cheap d(getAppFn e))
    (source_promiseWhnfApp(getAppArgs e)fe size sync actor
      (source_promiseRunIota fe size sync actor
       (source_promisePrepareMajor mode fe size sync actor io wh eq)
       (source_promiseIotaPrepared mode fe size sync actor infer eq))d)
  | EProj sn i pe -> source_promiseBind(if cheap then core T d pe else wh d pe)(\c.
     source_promiseBind(source_promiseReduceProjection mode fe size sync actor wh d sn i c)(\answer.
      source_promiseLift(source_cachedPure(match answer with SOME reduct ->SourceCachedWhnfContinue reduct
        | NONE ->SourceCachedWhnfDone e))))
  | ELet ty value body ->source_promiseLift(source_cachedBind(source_cachedInstOne body value 0)
     (\reduct.source_cachedPure(SourceCachedWhnfContinue reduct)))
  | EBVar i ->source_promiseLift(source_cachedThrow(MK_source_error SourceUnsupported SourceCoreReductionUnsupported))
  | _ ->source_promiseLift(source_cachedPure(SourceCachedWhnfDone e))`;;
let SOURCE_PROMISE_CORE_STEP_REFINES = prove
 (`!mode fe size sync actor io wh infer eq core r.
   (!d e.source_promiseRefines size sync(io d e)(\slots.source_cachedCallIO(r slots)d e)) /\
   (!d e.source_promiseRefines size sync(wh d e)(\slots.source_cachedCallWhnf(r slots)d e)) /\
   (!d e.source_promiseRefines size sync(infer d e)(\slots.source_cachedCallInfer(r slots)d e)) /\
   (!d a b.source_promiseRefines size sync(eq d a b)(\slots.source_cachedCallDefeq(r slots)d a b)) /\
   (!cheap d e.source_promiseRefines size sync(core cheap d e)(\slots.source_cachedCallWhnfCore(r slots)cheap d e)) ==>
   !cheap d e.source_promiseRefines size sync
    (source_promiseCoreStep mode fe size sync actor io wh infer eq core cheap d e)
    (\slots.source_cachedCoreStep mode(r slots)(source_promiseIndex fe slots)cheap d e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_PROMISE_CORE_STEP;SOURCE_CACHED_CORE_STEP] THEN
  TRY(REWRITE_TAC[SOURCE_PROMISE_LIFT_REFINES]) THEN
  REWRITE_TAC[SOURCE_PROMISE_REFINES;SOURCE_PROMISE_BIND;SOURCE_PROMISE_LIFT;
    SOURCE_CACHED_PURE;distinctness "sum";injectivity "sum";PAIR_EQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC)) THEN
  ASM_MESON_TAC[SOURCE_PROMISE_REFINES;SOURCE_PROMISE_WHNF_APP_CONCRETE_READS;
    SOURCE_PROMISE_REDUCE_PROJECTION_REFINES;SOURCE_FORCE_RUN;SOURCE_FORCE_RUN_APPEND;
    SOURCE_FORCE_RUN_GOOD;SOURCE_CACHED_BIND;SOURCE_BIND_INL;SOURCE_BIND_INR;FST;SND]);;
let SOURCE_PROMISE_CORE_LOOP = new_recursive_definition num_RECURSION
 `(!mode fe size sync actor io wh infer eq core cheap d e.
    source_promiseCoreLoop 0 mode fe size sync actor io wh infer eq core cheap d e=
     source_promiseLift(source_cachedThrow(MK_source_error SourceInternal SourceCoreWhnfLoopFuel))) /\
  (!n mode fe size sync actor io wh infer eq core cheap d e.
    source_promiseCoreLoop(SUC n)mode fe size sync actor io wh infer eq core cheap d e=
     source_promiseBind(source_promiseCoreStep mode fe size sync actor io wh infer eq core cheap d e)
      (\step.match step with SourceCachedWhnfDone v ->source_promiseLift(source_cachedPure v)
       | SourceCachedWhnfContinue reduct ->
        source_promiseCoreLoop n mode fe size sync actor io wh infer eq core cheap d reduct))`;;
let SOURCE_PROMISE_CORE_LOOP_REFINES = prove
 (`!n mode fe size sync actor io wh infer eq core r.
   (!d e.source_promiseRefines size sync(io d e)(\slots.source_cachedCallIO(r slots)d e)) /\
   (!d e.source_promiseRefines size sync(wh d e)(\slots.source_cachedCallWhnf(r slots)d e)) /\
   (!d e.source_promiseRefines size sync(infer d e)(\slots.source_cachedCallInfer(r slots)d e)) /\
   (!d a b.source_promiseRefines size sync(eq d a b)(\slots.source_cachedCallDefeq(r slots)d a b)) /\
   (!cheap d e.source_promiseRefines size sync(core cheap d e)(\slots.source_cachedCallWhnfCore(r slots)cheap d e)) ==>
   !cheap d e.source_promiseRefines size sync
    (source_promiseCoreLoop n mode fe size sync actor io wh infer eq core cheap d e)
    (\slots.source_cachedCoreLoop n mode(r slots)(source_promiseIndex fe slots)cheap d e)`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_PROMISE_CORE_LOOP;SOURCE_CACHED_CORE_LOOP;SOURCE_PROMISE_LIFT_REFINES];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_PROMISE_CORE_LOOP;SOURCE_CACHED_CORE_LOOP] THEN
    MATCH_MP_TAC SOURCE_PROMISE_BIND_REFINES THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_PROMISE_CORE_STEP_REFINES];X_GEN_TAC `step:source_cached_whnf_step`] THEN
    STRUCT_CASES_TAC(ISPEC `step:source_cached_whnf_step`(cases "source_cached_whnf_step")) THEN
    ASM_MESON_TAC[SOURCE_PROMISE_LIFT_REFINES]]);;
let SOURCE_PROMISE_CORE_BODY = new_definition
 `source_promiseCoreBody mode fe size sync actor io wh infer eq core cheap d e=
   source_promiseCoreLoop source_whnfCoreLoopFuel mode fe size sync actor io wh infer eq core cheap d e`;;
let SOURCE_PROMISE_CORE_BODY_REFINES = prove
 (`!mode fe size sync actor io wh infer eq core r.
   (!d e.source_promiseRefines size sync(io d e)(\slots.source_cachedCallIO(r slots)d e)) /\
   (!d e.source_promiseRefines size sync(wh d e)(\slots.source_cachedCallWhnf(r slots)d e)) /\
   (!d e.source_promiseRefines size sync(infer d e)(\slots.source_cachedCallInfer(r slots)d e)) /\
   (!d a b.source_promiseRefines size sync(eq d a b)(\slots.source_cachedCallDefeq(r slots)d a b)) /\
   (!cheap d e.source_promiseRefines size sync(core cheap d e)(\slots.source_cachedCallWhnfCore(r slots)cheap d e)) ==>
   !cheap d e.source_promiseRefines size sync
    (source_promiseCoreBody mode fe size sync actor io wh infer eq core cheap d e)
    (\slots.source_cachedCoreBody mode(r slots)(source_promiseIndex fe slots)cheap d e)`,
  REWRITE_TAC[SOURCE_PROMISE_CORE_BODY;SOURCE_CACHED_CORE_BODY] THEN
  MESON_TAC[SOURCE_PROMISE_CORE_LOOP_REFINES]);;
let SOURCE_PROMISE_MEMO_CORE_REFINES = prove
 (`!mode fe size sync actor io wh infer eq core r.
   (!d e.source_promiseRefines size sync(io d e)(\slots.source_cachedCallIO(r slots)d e)) /\
   (!d e.source_promiseRefines size sync(wh d e)(\slots.source_cachedCallWhnf(r slots)d e)) /\
   (!d e.source_promiseRefines size sync(infer d e)(\slots.source_cachedCallInfer(r slots)d e)) /\
   (!d a b.source_promiseRefines size sync(eq d a b)(\slots.source_cachedCallDefeq(r slots)d a b)) /\
   (!cheap d e.source_promiseRefines size sync(core cheap d e)(\slots.source_cachedCallWhnfCore(r slots)cheap d e)) ==>
   !cheap d e.source_promiseRefines size sync
    (source_promiseMemoUnary(SourceMemoCore cheap)
      (source_promiseCoreBody mode fe size sync actor io wh infer eq core cheap)d e)
    (\slots.source_cachedMemoUnary(SourceMemoCore cheap)
      (source_cachedCoreBody mode(r slots)(source_promiseIndex fe slots)cheap)d e)`,
  MESON_TAC[SOURCE_PROMISE_MEMO_UNARY_REFINES;SOURCE_PROMISE_CORE_BODY_REFINES]);;
let source_actual_promise_core_loop_theorems=[
 "SOURCE_PROMISE_CORE_STEP_REFINES",SOURCE_PROMISE_CORE_STEP_REFINES;
 "SOURCE_PROMISE_CORE_LOOP_REFINES",SOURCE_PROMISE_CORE_LOOP_REFINES;
 "SOURCE_PROMISE_CORE_BODY_REFINES",SOURCE_PROMISE_CORE_BODY_REFINES;
 "SOURCE_PROMISE_MEMO_CORE_REFINES",SOURCE_PROMISE_MEMO_CORE_REFINES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL PROMISE CORE LOOP VERIFIED] %s\n%!" name)source_actual_promise_core_loop_theorems;;
