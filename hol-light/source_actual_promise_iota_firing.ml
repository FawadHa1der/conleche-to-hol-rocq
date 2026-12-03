(* The complete selected iota firing path, including conditional native
   reads, universe-cache effects, telescope certificates, index comparison
   and lazy rule RHS lookup. Only actual recursive infer/defeq calls are
   parameters; their local refinement is the six-slot induction hypothesis. *)
open Con_leche;;
open Plain_rule;;
open Source_inference;;
open Source_refinement_inference;;
open Source_actual_promise_protocol;;
open Source_actual_promise_force;;
open Source_actual_promise_index_reads;;
open Source_actual_promise_cached_reads;;
open Source_actual_promise_state_composition;;
open Source_actual_promise_core_spine;;
open Source_cached_calls;;
open Source_cached_instantiation_cache;;
open Source_cached_comparison_lists;;
open Source_cached_iota_inputs;;
open Source_cached_iota_certificates;;
open Source_cached_iota_fire;;
open Source_cached_iota_selected;;
let SOURCE_PROMISE_DEFEQ_LIST = new_recursive_definition list_RECURSION
 `(!eq d ys.source_promiseDefeqList [] eq d ys=source_promiseLift(source_cachedPure(ys=[]))) /\
  (!a rest eq d ys.source_promiseDefeqList(CONS a rest)eq d ys=match ys with
    [] -> source_promiseLift(source_cachedPure F)
   | CONS b tail -> source_promiseBind(eq d a b)
     (\ok.if ok then source_promiseDefeqList rest eq d tail else source_promiseLift(source_cachedPure F)))`;;
let SOURCE_PROMISE_DEFEQ_LIST_REFINES = prove
 (`!xs size sync eq r.
   (!d a b.source_promiseRefines size sync(eq d a b)(\slots.source_cachedCallDefeq(r slots)d a b)) ==>
   !d ys.source_promiseRefines size sync(source_promiseDefeqList xs eq d ys)
    (\slots.source_cachedDefeqList xs(r slots)d ys)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_PROMISE_DEFEQ_LIST;SOURCE_CACHED_DEFEQ_LIST;SOURCE_PROMISE_LIFT_REFINES];
    STRUCT_CASES_TAC(ISPEC `ys:kexpr list`(cases "list")) THEN
    REWRITE_TAC[SOURCE_PROMISE_DEFEQ_LIST;SOURCE_CACHED_DEFEQ_LIST] THEN
    TRY(REWRITE_TAC[SOURCE_PROMISE_LIFT_REFINES]) THEN
    MATCH_MP_TAC SOURCE_PROMISE_BIND_REFINES THEN
    ASM_MESON_TAC[SOURCE_PROMISE_LIFT_REFINES]]);;
let SOURCE_PROMISE_IOTA_CERT_BINDER = new_definition
 `source_promiseIotaCertBinder tail infer eq d arg dom body acc=
   source_promiseBind(source_promiseLift(source_cachedInstList dom acc 0))(\openedDom.
    source_promiseBind(infer d arg)(\ta.
     source_promiseBind(eq d ta openedDom)(\ok.
      if ok then tail body(CONS arg acc) else source_promiseLift(source_cachedPure F))))`;;
let SOURCE_PROMISE_IOTA_CERT_HEAD = new_definition
 `source_promiseIotaCertHead tail infer eq d arg ty acc=match ty with
   EForall dom body -> source_promiseIotaCertBinder tail infer eq d arg dom body acc
  | _ -> source_promiseLift(source_cachedPure F)`;;
let SOURCE_PROMISE_IOTA_CERTS = new_recursive_definition list_RECURSION
 `(!infer eq d ty acc.source_promiseIotaCerts [] infer eq d ty acc=source_promiseLift(source_cachedPure T)) /\
  (!arg rest infer eq d ty acc.source_promiseIotaCerts(CONS arg rest)infer eq d ty acc=
   let tail=(\nextTy nextAcc.source_promiseIotaCerts rest infer eq d nextTy nextAcc) in
   match ty with
    EForall dom body -> source_promiseIotaCertBinder tail infer eq d arg dom body acc
   | EBVar i -> if acc=[] then source_promiseLift(source_cachedPure F) else
     source_promiseBind(source_promiseLift(source_cachedInstList ty acc 0))
      (\opened.source_promiseIotaCertHead tail infer eq d arg opened [])
   | _ -> source_promiseLift(source_cachedPure F))`;;
let SOURCE_PROMISE_IOTA_CERT_BINDER_REFINES = prove
 (`!size sync infer eq r tail pure d arg dom body acc.
   (!e.source_promiseRefines size sync(infer d e)(\slots.source_cachedCallInfer(r slots)d e)) /\
   (!a b.source_promiseRefines size sync(eq d a b)(\slots.source_cachedCallDefeq(r slots)d a b)) /\
   (!ty vs.source_promiseRefines size sync(tail ty vs)(\slots.pure slots ty vs)) ==>
   source_promiseRefines size sync(source_promiseIotaCertBinder tail infer eq d arg dom body acc)
    (\slots.source_cachedIotaCertBinder(pure slots)(r slots)d arg dom body acc)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_IOTA_CERT_BINDER;SOURCE_CACHED_IOTA_CERT_BINDER] THEN
  MATCH_MP_TAC SOURCE_PROMISE_BIND_REFINES THEN CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_PROMISE_LIFT_REFINES];GEN_TAC] THEN
  MATCH_MP_TAC SOURCE_PROMISE_BIND_REFINES THEN CONJ_TAC THENL
   [ASM_MESON_TAC[];GEN_TAC] THEN
  MATCH_MP_TAC SOURCE_PROMISE_BIND_REFINES THEN
  ASM_MESON_TAC[SOURCE_PROMISE_LIFT_REFINES]);;
let SOURCE_PROMISE_IOTA_CERT_HEAD_REFINES = prove
 (`!size sync infer eq r tail pure d arg ty acc.
   (!e.source_promiseRefines size sync(infer d e)(\slots.source_cachedCallInfer(r slots)d e)) /\
   (!a b.source_promiseRefines size sync(eq d a b)(\slots.source_cachedCallDefeq(r slots)d a b)) /\
   (!nextTy vs.source_promiseRefines size sync(tail nextTy vs)(\slots.pure slots nextTy vs)) ==>
   source_promiseRefines size sync(source_promiseIotaCertHead tail infer eq d arg ty acc)
    (\slots.source_cachedIotaCertHead(pure slots)(r slots)d arg ty acc)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN STRUCT_CASES_TAC(ISPEC `ty:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_PROMISE_IOTA_CERT_HEAD;SOURCE_CACHED_IOTA_CERT_HEAD] THEN
  ASM_MESON_TAC[SOURCE_PROMISE_IOTA_CERT_BINDER_REFINES;SOURCE_PROMISE_LIFT_REFINES]);;
let SOURCE_PROMISE_IOTA_CERTS_REFINES = prove
 (`!args size sync infer eq r.
   (!d e.source_promiseRefines size sync(infer d e)(\slots.source_cachedCallInfer(r slots)d e)) /\
   (!d a b.source_promiseRefines size sync(eq d a b)(\slots.source_cachedCallDefeq(r slots)d a b)) ==>
   !d ty acc.source_promiseRefines size sync(source_promiseIotaCerts args infer eq d ty acc)
    (\slots.source_cachedIotaCerts args(r slots)d ty acc)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_PROMISE_IOTA_CERTS;SOURCE_CACHED_IOTA_CERTS;SOURCE_PROMISE_LIFT_REFINES];
    REWRITE_TAC[SOURCE_PROMISE_IOTA_CERTS;SOURCE_CACHED_IOTA_CERTS;LET_DEF;LET_END_DEF] THEN
    STRUCT_CASES_TAC(ISPEC `ty:kexpr`(cases "kexpr")) THEN
    REWRITE_TAC[] THEN TRY(COND_CASES_TAC THEN REWRITE_TAC[]) THEN
    ASM_MESON_TAC[SOURCE_PROMISE_IOTA_CERT_BINDER_REFINES;SOURCE_PROMISE_IOTA_CERT_HEAD_REFINES;
      SOURCE_PROMISE_BIND_REFINES;SOURCE_PROMISE_LIFT_REFINES]]);;
let SOURCE_PROMISE_IOTA_INDEX = new_definition
 `source_promiseIotaIndex eq d mI rP cnP ty margs idx=
   if mI=rP then source_promiseLift(source_cachedPure T) else
    source_promiseBind(source_promiseLift(source_cachedPiResidual ty margs))(\residual.
     match residual with NONE -> source_promiseLift(source_cachedPure F) | SOME result ->
      source_promiseDefeqList(rule_drop cnP(getAppArgs result))eq d idx)`;;
let SOURCE_PROMISE_IOTA_INDEX_REFINES = prove
 (`!size sync eq r.
   (!d a b.source_promiseRefines size sync(eq d a b)(\slots.source_cachedCallDefeq(r slots)d a b)) ==>
   !d mI rP cnP ty margs idx.source_promiseRefines size sync
    (source_promiseIotaIndex eq d mI rP cnP ty margs idx)
    (\slots.source_cachedIotaIndex(r slots)d mI rP cnP ty margs idx)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_IOTA_INDEX;SOURCE_CACHED_IOTA_INDEX] THEN
  COND_CASES_TAC THEN REWRITE_TAC[SOURCE_PROMISE_LIFT_REFINES] THEN
  MATCH_MP_TAC SOURCE_PROMISE_BIND_REFINES THEN CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_PROMISE_LIFT_REFINES];MATCH_MP_TAC option_INDUCT] THEN
  ASM_MESON_TAC[SOURCE_PROMISE_DEFEQ_LIST_REFINES;SOURCE_PROMISE_LIFT_REFINES]);;
let SOURCE_PROMISE_IOTA_CASE3 = new_definition
 `source_promiseIotaCase3 fe size sync actor rl cv us=
   if rr_k rl then source_promiseLift(source_cachedPure F) else
    match getAppFn(source_piResult(cv_type cv)) with
     EConst tn tus -> source_promiseBind(source_promiseFindCached fe size sync actor tn)
      (\info.source_promiseLift(source_cachedPure(~(match info with
        SOME(CIIndAll it caps) -> LENGTH(cv_lparams it)=LENGTH us /\ source_capsNeverZero(cv_lparams it)us caps
       | _ -> F))))
    | _ -> source_promiseLift(source_cachedPure T)`;;
let SOURCE_PROMISE_IOTA_CASE3_REFINES = prove
 (`!fe size sync actor rl cv us.source_promiseRefines size sync
   (source_promiseIotaCase3 fe size sync actor rl cv us)
   (\slots.source_cachedPure(source_indexedIotaCase3(source_promiseIndex fe slots)rl cv us))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROMISE_IOTA_CASE3;SOURCE_INDEXED_IOTA_CASE3;
    SOURCE_INDEXED_IOTA_NEVER_PROP] THEN COND_CASES_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_LIFT_REFINES] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn(source_piResult(cv_type cv))`(cases "kexpr")) THEN
  REWRITE_TAC[] THEN TRY(REWRITE_TAC[SOURCE_PROMISE_LIFT_REFINES]) THEN
  REWRITE_TAC[SOURCE_PROMISE_REFINES;SOURCE_PROMISE_BIND;SOURCE_PROMISE_FIND_CACHED;
    SOURCE_PROMISE_LIFT;SOURCE_CACHED_PURE;distinctness "sum";injectivity "sum";PAIR_EQ] THEN
  MESON_TAC[SOURCE_PROMISE_INDEX_FIND_PROGRESS;SOURCE_PROMISE_INDEX_FIND_FINAL;
    SOURCE_FORCE_RUN;SOURCE_FORCE_RUN_APPEND;SOURCE_FORCE_RUN_GOOD]);;
let SOURCE_PROMISE_FIRE_TYPED = new_definition
 `source_promiseFireTyped fe size sync actor infer eq d cj usj mI rP cnP margs idx=
   source_promiseBind(source_promiseTypeRun fe size sync actor cj usj)(\ty.
    source_promiseBind(source_promiseIotaCerts margs infer eq d ty [])(\certified.
     if certified then source_promiseIotaIndex eq d mI rP cnP ty margs idx
     else source_promiseLift(source_cachedPure F)))`;;
let SOURCE_PROMISE_FIRE_TYPED_REFINES = prove
 (`!fe size sync actor infer eq r.
   (!d e.source_promiseRefines size sync(infer d e)(\slots.source_cachedCallInfer(r slots)d e)) /\
   (!d a b.source_promiseRefines size sync(eq d a b)(\slots.source_cachedCallDefeq(r slots)d a b)) ==>
   !d cj usj mI rP cnP margs idx.source_promiseRefines size sync
    (source_promiseFireTyped fe size sync actor infer eq d cj usj mI rP cnP margs idx)
    (\slots.source_cachedFireTyped(r slots)(source_promiseIndex fe slots)d cj usj mI rP cnP margs idx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_FIRE_TYPED;SOURCE_CACHED_FIRE_TYPED] THEN
  MATCH_MP_TAC SOURCE_PROMISE_BIND_REFINES THEN CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_PROMISE_TYPE_REFINES];GEN_TAC] THEN
  MATCH_MP_TAC SOURCE_PROMISE_BIND_REFINES THEN
  ASM_MESON_TAC[SOURCE_PROMISE_IOTA_CERTS_REFINES;SOURCE_PROMISE_IOTA_INDEX_REFINES;SOURCE_PROMISE_LIFT_REFINES]);;
let SOURCE_PROMISE_FIRE_CHECK = new_definition
 `source_promiseFireCheck mode fe size sync actor infer eq d cv mI rP rl cvj cj us usj args margs=
   if source_verifiedChecks mode then
    source_promiseBind(source_promiseLift(source_cachedFireLevels rl(cv_lparams cv)us(cv_lparams cvj)))(\cmpLvls.
     source_promiseBind(source_promiseIotaCase3 fe size sync actor rl cvj cmpLvls)(\case3.
      if case3 then source_promiseBind(source_promiseLift(source_cachedEquivList usj cmpLvls))(\levelResult.
       source_promiseBind(source_promiseLift(source_cachedLiftFueled SourceUniverseMismatch levelResult))(\levelOk.
        if levelOk then
         source_promiseBind(source_promiseLift(source_cachedFireArgs rl(cv_lparams cv)us args rP))(\cmpArgs.
          source_promiseBind(source_promiseDefeqList(rule_take(rr_ctorParams rl)margs)eq d cmpArgs)(\paramsOk.
           if paramsOk then source_promiseFireTyped fe size sync actor infer eq d cj usj mI rP
            (rr_ctorParams rl)margs(rule_drop rP(rule_take mI args)) else source_promiseLift(source_cachedPure F)))
        else source_promiseLift(source_cachedPure F)))
      else source_promiseLift(source_cachedPure T)))
   else source_promiseLift(source_cachedPure T)`;;
let SOURCE_PROMISE_FIRE_CHECK_REFINES = prove
 (`!mode fe size sync actor infer eq r.
   (!d e.source_promiseRefines size sync(infer d e)(\slots.source_cachedCallInfer(r slots)d e)) /\
   (!d a b.source_promiseRefines size sync(eq d a b)(\slots.source_cachedCallDefeq(r slots)d a b)) ==>
   !d cv mI rP rl cvj cj us usj args margs.source_promiseRefines size sync
    (source_promiseFireCheck mode fe size sync actor infer eq d cv mI rP rl cvj cj us usj args margs)
    (\slots.source_cachedFireCheck mode(r slots)(source_promiseIndex fe slots)d cv mI rP rl cvj cj us usj args margs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_FIRE_CHECK;SOURCE_CACHED_FIRE_CHECK;SOURCE_CACHED_CERT_AT] THEN
  COND_CASES_TAC THEN REWRITE_TAC[SOURCE_PROMISE_LIFT_REFINES] THEN
  REWRITE_TAC[SOURCE_PROMISE_REFINES;SOURCE_PROMISE_BIND;SOURCE_PROMISE_LIFT;
    SOURCE_CACHED_PURE;SOURCE_CACHED_BIND;SOURCE_BIND_INL;SOURCE_BIND_INR;FST;SND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC)) THEN
  ASM_MESON_TAC[SOURCE_PROMISE_REFINES;SOURCE_PROMISE_IOTA_CASE3_REFINES;
    SOURCE_PROMISE_DEFEQ_LIST_REFINES;SOURCE_PROMISE_FIRE_TYPED_REFINES;
    SOURCE_FORCE_RUN;SOURCE_FORCE_RUN_APPEND;SOURCE_FORCE_RUN_GOOD]);;
let SOURCE_PROMISE_IOTA_SELECTED = new_definition
 `source_promiseIotaSelected mode fe size sync actor infer eq d c cv mI rP rl cj cvj us usj args margs=
   source_promiseBind(source_promiseFireCheck mode fe size sync actor infer eq d cv mI rP rl cvj cj us usj args margs)
    (\ok.if ok then source_promiseBind(source_promiseRuleRun fe size sync actor c cj us)(\rhs.
      source_promiseLift(source_cachedPure(SOME(mkAppN rhs(APPEND(rule_take rP args)(rule_drop(rr_ctorParams rl)margs))))))
     else source_promiseLift(source_cachedPure NONE))`;;
let SOURCE_PROMISE_IOTA_SELECTED_REFINES = prove
 (`!mode fe size sync actor infer eq r.
   (!d e.source_promiseRefines size sync(infer d e)(\slots.source_cachedCallInfer(r slots)d e)) /\
   (!d a b.source_promiseRefines size sync(eq d a b)(\slots.source_cachedCallDefeq(r slots)d a b)) ==>
   !d c cv mI rP rl cj cvj us usj args margs.source_promiseRefines size sync
    (source_promiseIotaSelected mode fe size sync actor infer eq d c cv mI rP rl cj cvj us usj args margs)
    (\slots.source_cachedIotaSelected mode(r slots)(source_promiseIndex fe slots)d c cv mI rP rl cj cvj us usj args margs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_IOTA_SELECTED;SOURCE_CACHED_IOTA_SELECTED] THEN
  MATCH_MP_TAC SOURCE_PROMISE_BIND_REFINES THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_PROMISE_FIRE_CHECK_REFINES];GEN_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[SOURCE_PROMISE_LIFT_REFINES] THEN
  MATCH_MP_TAC SOURCE_PROMISE_BIND_REFINES THEN
  REWRITE_TAC[SOURCE_PROMISE_RULE_REFINES;SOURCE_PROMISE_LIFT_REFINES]);;
let SOURCE_PROMISE_IOTA_PREPARED = new_definition
 `source_promiseIotaPrepared mode fe size sync actor infer eq d c cv mI rP rules us args major=
   match getAppFn major with EConst cj usj ->
    source_promiseBind(source_promiseFindCached fe size sync actor cj)(\info.match info with
      SOME(CICtor cvj np nf) ->
       (match source_findRecRule rules cj with SOME rl ->
         let margs=getAppArgs major in
         if LENGTH margs=rr_ctorParams rl+rr_nfields rl then
          source_promiseIotaSelected mode fe size sync actor infer eq d c cv mI rP rl cj cvj us usj args margs
         else source_promiseLift(source_cachedPure NONE)
        | NONE -> source_promiseLift(source_cachedPure NONE))
     | _ -> source_promiseLift(source_cachedPure NONE))
   | _ -> source_promiseLift(source_cachedPure NONE)`;;
let SOURCE_PROMISE_IOTA_PREPARED_REFINES = prove
 (`!mode fe size sync actor infer eq r.
   (!d e.source_promiseRefines size sync(infer d e)(\slots.source_cachedCallInfer(r slots)d e)) /\
   (!d a b.source_promiseRefines size sync(eq d a b)(\slots.source_cachedCallDefeq(r slots)d a b)) ==>
   !d c cv mI rP rules us args major.source_promiseRefines size sync
    (source_promiseIotaPrepared mode fe size sync actor infer eq d c cv mI rP rules us args major)
    (\slots.source_cachedIotaPrepared mode(r slots)(source_promiseIndex fe slots)d c cv mI rP rules us args major)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_IOTA_PREPARED;SOURCE_CACHED_IOTA_PREPARED] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn major`(cases "kexpr")) THEN
  REWRITE_TAC[] THEN TRY(REWRITE_TAC[SOURCE_PROMISE_LIFT_REFINES]) THEN
  REWRITE_TAC[SOURCE_PROMISE_REFINES;SOURCE_PROMISE_BIND;SOURCE_PROMISE_FIND_CACHED;
    SOURCE_PROMISE_LIFT;SOURCE_CACHED_PURE;distinctness "sum";injectivity "sum";PAIR_EQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC)) THEN
  ASM_MESON_TAC[SOURCE_PROMISE_REFINES;SOURCE_PROMISE_INDEX_FIND_PROGRESS;
    SOURCE_PROMISE_INDEX_FIND_FINAL;SOURCE_PROMISE_IOTA_SELECTED_REFINES;
    SOURCE_FORCE_RUN;SOURCE_FORCE_RUN_APPEND;SOURCE_FORCE_RUN_GOOD;LET_DEF;LET_END_DEF]);;
let source_actual_promise_iota_firing_theorems=[
 "SOURCE_PROMISE_DEFEQ_LIST_REFINES",SOURCE_PROMISE_DEFEQ_LIST_REFINES;
 "SOURCE_PROMISE_IOTA_CERT_BINDER_REFINES",SOURCE_PROMISE_IOTA_CERT_BINDER_REFINES;
 "SOURCE_PROMISE_IOTA_CERT_HEAD_REFINES",SOURCE_PROMISE_IOTA_CERT_HEAD_REFINES;
 "SOURCE_PROMISE_IOTA_CERTS_REFINES",SOURCE_PROMISE_IOTA_CERTS_REFINES;
 "SOURCE_PROMISE_IOTA_INDEX_REFINES",SOURCE_PROMISE_IOTA_INDEX_REFINES;
 "SOURCE_PROMISE_IOTA_CASE3_REFINES",SOURCE_PROMISE_IOTA_CASE3_REFINES;
 "SOURCE_PROMISE_FIRE_TYPED_REFINES",SOURCE_PROMISE_FIRE_TYPED_REFINES;
 "SOURCE_PROMISE_FIRE_CHECK_REFINES",SOURCE_PROMISE_FIRE_CHECK_REFINES;
 "SOURCE_PROMISE_IOTA_SELECTED_REFINES",SOURCE_PROMISE_IOTA_SELECTED_REFINES;
 "SOURCE_PROMISE_IOTA_PREPARED_REFINES",SOURCE_PROMISE_IOTA_PREPARED_REFINES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL PROMISE IOTA FIRING VERIFIED] %s\n%!" name)source_actual_promise_iota_firing_theorems;;
