(* Literal application-spine control with dynamic FEnv reads. The arity
   precheck and the iota body's own lookup are separate reads, as upstream.
   The local iota/body relation parameters represent code continuations;
   their refinement hypotheses are discharged by the later six-slot body
   induction, never used as executable guards or final worker premises. *)
open Con_leche;;
open Source_inference;;
open Source_actual_promise_protocol;;
open Source_actual_promise_force;;
open Source_actual_promise_index_reads;;
open Source_actual_promise_state_composition;;
open Source_cached_calls;;
open Source_cached_beta_peel;;
open Source_cached_iota_run;;
open Source_cached_major_rescue;;
open Source_cached_iota_selected;;
open Source_cached_core_spine;;
let SOURCE_PROMISE_FIND_CACHED = new_definition
 `source_promiseFindCached fe size sync actor name st before commands result after <=>
   ?answer.source_promiseIndexFindRun fe size sync actor name before commands answer after /\
    result=INR(answer,st)`;;
let SOURCE_PROMISE_FIND_CACHED_REFINES = prove
 (`!fe size sync actor name.source_promiseRefines size sync
   (source_promiseFindCached fe size sync actor name)
   (\slots.source_cachedPure(source_indexedFind(source_promiseIndex fe slots)name))`,
  REWRITE_TAC[SOURCE_PROMISE_REFINES;SOURCE_PROMISE_FIND_CACHED;SOURCE_CACHED_PURE] THEN
  MESON_TAC[SOURCE_PROMISE_INDEX_FIND_PROGRESS;SOURCE_PROMISE_INDEX_FIND_FINAL]);;
let SOURCE_PROMISE_IOTA_ARITY = new_definition
 `source_promiseIotaArity fe size sync actor e=match getAppFn e with
   EConst name us -> source_promiseBind(source_promiseFindCached fe size sync actor name)
    (\ci.source_promiseLift(source_cachedPure(match ci with
      SOME(CIRec cv mI rP rules) ->
       source_cachedIotaNumArgs e 0=mI+1 /\ LENGTH us=LENGTH(cv_lparams cv)
      | _ -> F)))
  | _ -> source_promiseLift(source_cachedPure F)`;;
let SOURCE_PROMISE_IOTA_ARITY_REFINES = prove
 (`!fe size sync actor e.source_promiseRefines size sync
   (source_promiseIotaArity fe size sync actor e)
   (\slots.source_cachedPure(source_cachedIotaArityOk(source_promiseIndex fe slots)e))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROMISE_IOTA_ARITY;SOURCE_CACHED_IOTA_ARITY_OK] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn e`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_PROMISE_REFINES;SOURCE_PROMISE_BIND;SOURCE_PROMISE_LIFT;
   SOURCE_PROMISE_FIND_CACHED;SOURCE_CACHED_PURE;SOURCE_FORCE_RUN;
   distinctness "sum";injectivity "sum";PAIR_EQ;APPEND_NIL] THEN
  MESON_TAC[SOURCE_PROMISE_INDEX_FIND_PROGRESS;SOURCE_PROMISE_INDEX_FIND_FINAL;
    SOURCE_FORCE_RUN_APPEND;SOURCE_FORCE_RUN_GOOD]);;
let SOURCE_PROMISE_RUN_IOTA = new_definition
 `source_promiseRunIota fe size sync actor prepare fire d e=match getAppFn e with
   EConst c us -> source_promiseBind(source_promiseFindCached fe size sync actor c)
    (\info.match info with SOME(CIRec cv mI rP rules) ->
      let args=getAppArgs e in
      if LENGTH args=mI+1 /\ LENGTH us=LENGTH(cv_lparams cv) /\
       ~(source_peelPis(mI+1)(cv_type cv)=NONE) then
       source_promiseBind(prepare d c rules(source_nth mI args))
        (fire d c cv mI rP rules us args)
      else source_promiseLift(source_cachedPure NONE)
     | _ -> source_promiseLift(source_cachedPure NONE))
   | _ -> source_promiseLift(source_cachedPure NONE)`;;
let SOURCE_PROMISE_RUN_IOTA_REFINES = prove
 (`!size sync actor fe mode r prepare fire.
   (!d c rules e.source_promiseRefines size sync(prepare d c rules e)
     (\slots.source_cachedPrepareMajor mode(r slots)(source_promiseIndex fe slots)d c rules e)) /\
   (!d c cv mI rP rules us args major.source_promiseRefines size sync
     (fire d c cv mI rP rules us args major)
     (\slots.source_cachedIotaPrepared mode(r slots)(source_promiseIndex fe slots)
       d c cv mI rP rules us args major)) ==>
   !d e.source_promiseRefines size sync
    (source_promiseRunIota fe size sync actor prepare fire d e)
    (\slots.source_cachedRunIota mode(r slots)(source_promiseIndex fe slots)d e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_RUN_IOTA;SOURCE_CACHED_RUN_IOTA] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn e`(cases "kexpr")) THEN
  TRY(REWRITE_TAC[SOURCE_PROMISE_LIFT_REFINES]) THEN
  REWRITE_TAC[SOURCE_PROMISE_REFINES;SOURCE_PROMISE_BIND;SOURCE_PROMISE_FIND_CACHED;
   SOURCE_PROMISE_LIFT;SOURCE_CACHED_PURE;SOURCE_CACHED_BIND;SOURCE_BIND_INR;FST;SND;
   distinctness "sum";injectivity "sum";PAIR_EQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC)) THEN
  ASM_MESON_TAC[SOURCE_PROMISE_REFINES;SOURCE_PROMISE_INDEX_FIND_PROGRESS;
   SOURCE_PROMISE_INDEX_FIND_FINAL;SOURCE_FORCE_RUN;SOURCE_FORCE_RUN_APPEND;
   SOURCE_FORCE_RUN_GOOD;SOURCE_CACHED_BIND;SOURCE_BIND_INL;SOURCE_BIND_INR;FST;SND;
   LET_DEF;LET_END_DEF]);;
let SOURCE_PROMISE_WHNF_APP = new_recursive_definition list_RECURSION
 `(!fe size sync actor iota d v.source_promiseWhnfApp [] fe size sync actor iota d v=
    source_promiseLift(source_cachedPure(SourceCachedWhnfDone v))) /\
  (!a rest fe size sync actor iota d v.source_promiseWhnfApp(CONS a rest)fe size sync actor iota d v=
    match v with ELam ty body -> source_promiseLift(source_cachedBetaPeel rest body[a])
    | _ -> source_promiseBind(source_promiseIotaArity fe size sync actor(EApp v a))
      (\ready.source_promiseBind
       (if ready then iota d(EApp v a) else source_promiseLift(source_cachedPure NONE))
       (\step.match step with SOME reduct ->
         source_promiseLift(source_cachedPure(SourceCachedWhnfContinue(mkAppN reduct rest)))
        | NONE -> source_promiseWhnfApp rest fe size sync actor iota d(EApp v a))))`;;
let SOURCE_PROMISE_WHNF_APP_REFINES = prove
 (`!args size sync actor fe mode r iota.
   (!d e.source_promiseRefines size sync(iota d e)
     (\slots.source_cachedRunIota mode(r slots)(source_promiseIndex fe slots)d e)) ==>
   !d v.source_promiseRefines size sync(source_promiseWhnfApp args fe size sync actor iota d v)
    (\slots.source_cachedWhnfApp args mode(r slots)(source_promiseIndex fe slots)d v)`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_PROMISE_WHNF_APP;SOURCE_CACHED_WHNF_APP;SOURCE_PROMISE_LIFT_REFINES];
    REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
    STRUCT_CASES_TAC(ISPEC `v:kexpr`(cases "kexpr")) THEN
    REWRITE_TAC[SOURCE_PROMISE_WHNF_APP;SOURCE_CACHED_WHNF_APP] THEN
    TRY(REWRITE_TAC[SOURCE_PROMISE_LIFT_REFINES]) THEN
    REWRITE_TAC[SOURCE_PROMISE_REFINES;SOURCE_PROMISE_BIND;SOURCE_PROMISE_LIFT;
     SOURCE_CACHED_PURE;distinctness "sum";injectivity "sum";PAIR_EQ] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC)) THEN
    ASM_MESON_TAC[SOURCE_PROMISE_REFINES;SOURCE_PROMISE_IOTA_ARITY_REFINES;
      SOURCE_FORCE_RUN_APPEND;SOURCE_FORCE_RUN_GOOD;SOURCE_FORCE_RUN;
      SOURCE_CACHED_BIND;SOURCE_BIND_INL;SOURCE_BIND_INR;FST;SND]]);;
let SOURCE_PROMISE_WHNF_APP_COMPLETE_READS = prove
 (`!args size sync actor fe mode r prepare fire.
   (!d c rules e.source_promiseRefines size sync(prepare d c rules e)
     (\slots.source_cachedPrepareMajor mode(r slots)(source_promiseIndex fe slots)d c rules e)) /\
   (!d c cv mI rP rules us input major.source_promiseRefines size sync
     (fire d c cv mI rP rules us input major)
     (\slots.source_cachedIotaPrepared mode(r slots)(source_promiseIndex fe slots)
       d c cv mI rP rules us input major)) ==>
   !d v.source_promiseRefines size sync
    (source_promiseWhnfApp args fe size sync actor
      (source_promiseRunIota fe size sync actor prepare fire)d v)
    (\slots.source_cachedWhnfApp args mode(r slots)(source_promiseIndex fe slots)d v)`,
  MESON_TAC[SOURCE_PROMISE_RUN_IOTA_REFINES;SOURCE_PROMISE_WHNF_APP_REFINES]);;
let source_actual_promise_core_spine_theorems=[
 "SOURCE_PROMISE_FIND_CACHED_REFINES",SOURCE_PROMISE_FIND_CACHED_REFINES;
 "SOURCE_PROMISE_IOTA_ARITY_REFINES",SOURCE_PROMISE_IOTA_ARITY_REFINES;
 "SOURCE_PROMISE_RUN_IOTA_REFINES",SOURCE_PROMISE_RUN_IOTA_REFINES;
 "SOURCE_PROMISE_WHNF_APP_REFINES",SOURCE_PROMISE_WHNF_APP_REFINES;
 "SOURCE_PROMISE_WHNF_APP_COMPLETE_READS",SOURCE_PROMISE_WHNF_APP_COMPLETE_READS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL PROMISE CORE SPINE VERIFIED] %s\n%!" name)source_actual_promise_core_spine_theorems;;
