(* Source-only draft: not compiled or kernel checked.
   The two inference helpers that call recursive slots. The eager flag is
   tested on the argument expression, exactly as CoreC.defeqArgI does.
   ensureSortI keeps the entire recursive result, including an error and
   its ordered force trace. These are body lemmas for the later knot
   induction; the callback contracts are not executable preconditions. *)
open Con_leche;;
open Source_inference;;
open Source_refinement_inference;;
open Source_cached_calls;;
open Source_cached_inference_operations;;
open Source_actual_promise_state_composition;;

(* Structural composition only. A candidate fact/assumption must discharge
   all of its premises before this tactic accepts it. Case splitting is on
   shared syntax or booleans, never on an assumed successful callback. *)
let rec source_promise_infer_body_tac facts : tactic = fun goal ->
 (FIRST[
   MATCH_ACCEPT_TAC SOURCE_PROMISE_LIFT_REFINES;
   FIRST_ASSUM MATCH_ACCEPT_TAC;
   FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] THEN NO_TAC);
   FIRST(List.map(fun th -> MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] THEN NO_TAC)facts);
   MATCH_MP_TAC SOURCE_PROMISE_BIND_REFINES THEN CONJ_TAC THENL
    [source_promise_infer_body_tac facts;
     GEN_TAC THEN source_promise_infer_body_tac facts];
   source_refinement_cond_tac THEN ASM_REWRITE_TAC[] THEN
    source_promise_infer_body_tac facts;
   source_refinement_match_case_tac THEN ASM_REWRITE_TAC[] THEN
    source_promise_infer_body_tac facts])goal;;

let SOURCE_PROMISE_INFER_DEFEQ_ARG = new_definition
 `source_promiseInferDefeqArg eq eager depth a ta ty=
   if source_isEagerReduce a then eager depth ta ty else eq depth ta ty`;;
let SOURCE_PROMISE_INFER_DEFEQ_ARG_REFINES = prove
 (`!size sync eq eager r.
   (!d a b.source_promiseRefines size sync(eq d a b)
     (\slots.source_cachedCallDefeq(r slots)d a b)) /\
   (!d a b.source_promiseRefines size sync(eager d a b)
     (\slots.source_cachedCallEager(r slots)d a b)) ==>
   !d a ta ty.source_promiseRefines size sync
    (source_promiseInferDefeqArg eq eager d a ta ty)
    (\slots.source_cachedDefeqArg(r slots)d a ta ty)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_INFER_DEFEQ_ARG;SOURCE_CACHED_DEFEQ_ARG] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let SOURCE_PROMISE_INFER_ENSURE_SORT = new_definition
 `source_promiseInferEnsureSort wh depth e=
   source_promiseBind(wh depth e)(\w.
    match w with ESort u -> source_promiseLift(source_cachedPure u)
    | _ -> source_promiseLift(source_cachedThrow
      (MK_source_error SourceInvalid SourceFormerSort)))`;;
let SOURCE_PROMISE_INFER_ENSURE_SORT_REFINES = prove
 (`!size sync wh r.
   (!d e.source_promiseRefines size sync(wh d e)
     (\slots.source_cachedCallWhnf(r slots)d e)) ==>
   !d e.source_promiseRefines size sync(source_promiseInferEnsureSort wh d e)
    (\slots.source_cachedEnsureSort(r slots)d e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_INFER_ENSURE_SORT;SOURCE_CACHED_ENSURE_SORT] THEN
  MATCH_MP_TAC SOURCE_PROMISE_BIND_REFINES THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    X_GEN_TAC `w:kexpr` THEN STRUCT_CASES_TAC(ISPEC `w:kexpr`(cases "kexpr")) THEN
    REWRITE_TAC[SOURCE_PROMISE_LIFT_REFINES]]);;

let source_actual_promise_infer_body_ops_theorems=[
 "SOURCE_PROMISE_INFER_DEFEQ_ARG_REFINES",SOURCE_PROMISE_INFER_DEFEQ_ARG_REFINES;
 "SOURCE_PROMISE_INFER_ENSURE_SORT_REFINES",SOURCE_PROMISE_INFER_ENSURE_SORT_REFINES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then
 failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROMISE INFER BODY OPS VERIFIED] %s\n%!" name)
 source_actual_promise_infer_body_ops_theorems;;
