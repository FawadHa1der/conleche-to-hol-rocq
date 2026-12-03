(* Mono.lean's success-refinement relation at the existing pure source
   monad. These rules preserve successful values, not failure messages. *)
open Con_leche;;
open Source_inference;;
open Source_lambda;;
let SOURCE_RESULT_REFINES = new_definition
 `source_resultRefines (left:source_error+A) right <=>
   !value. left=INR value ==> right=INR value`;;
let SOURCE_RESULT_REFINES_REFL = prove
 (`!left:source_error+A. source_resultRefines left left`,
  REWRITE_TAC[SOURCE_RESULT_REFINES]);;
let SOURCE_RESULT_REFINES_TRANS = prove
 (`!left middle right:source_error+A.
   source_resultRefines left middle /\ source_resultRefines middle right ==>
   source_resultRefines left right`,
  REWRITE_TAC[SOURCE_RESULT_REFINES] THEN MESON_TAC[]);;
let SOURCE_RESULT_REFINES_THROW = prove
 (`!err:source_error. !right:source_error+A. source_resultRefines(INL err)right`,
  REWRITE_TAC[SOURCE_RESULT_REFINES;distinctness "sum"]);;
let SOURCE_RESULT_REFINES_BIND = prove
 (`!left right:source_error+A. !f g:A->source_error+B.
   source_resultRefines left right /\
   (!value. source_resultRefines(f value)(g value)) ==>
   source_resultRefines(source_bind left f)(source_bind right g)`,
  REWRITE_TAC[SOURCE_RESULT_REFINES;SOURCE_BIND_SUCCESS] THEN MESON_TAC[]);;
let SOURCE_RESULT_REFINES_IF = prove
 (`!condition:bool. !left right other other':source_error+A.
   (condition ==> source_resultRefines left right) /\
   (~condition ==> source_resultRefines other other') ==>
   source_resultRefines(if condition then left else other)(if condition then right else other')`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let SOURCE_CALLS_REFINES = new_definition
 `source_callsRefines env left right <=>
   (!cheap d e. source_resultRefines(source_call_whnfcore left cheap env d e)
     (source_call_whnfcore right cheap env d e)) /\
   (!d e. source_resultRefines(source_call_whnf left env d e)(source_call_whnf right env d e)) /\
   (!d e. source_resultRefines(source_call_infer left env d e)(source_call_infer right env d e)) /\
   (!d a b. source_resultRefines(source_call_defeq left env d a b)(source_call_defeq right env d a b)) /\
   (!d a b. source_resultRefines(source_call_defeqe left env d a b)(source_call_defeqe right env d a b)) /\
   (!d e. source_resultRefines(source_call_inferio left env d e)(source_call_inferio right env d e))`;;
let SOURCE_CALLS_REFINES_REFL = prove
 (`!env r. source_callsRefines env r r`,
  REWRITE_TAC[SOURCE_CALLS_REFINES;SOURCE_RESULT_REFINES_REFL]);;
let SOURCE_CALLS_REFINES_TRANS = prove
 (`!env r s t. source_callsRefines env r s /\ source_callsRefines env s t ==>
   source_callsRefines env r t`,
  REWRITE_TAC[SOURCE_CALLS_REFINES] THEN MESON_TAC[SOURCE_RESULT_REFINES_TRANS]);;
let SOURCE_CALLS_REFINES_IO = prove
 (`!env left right. source_callsRefines env left right ==>
   source_callsRefines env(source_ioView left)(source_ioView right)`,
  REWRITE_TAC[SOURCE_CALLS_REFINES;SOURCE_IO_VIEW;SOURCE_CALL_WHNFCORE;SOURCE_CALL_WHNF;
    SOURCE_CALL_INFER;SOURCE_CALL_DEFEQ;SOURCE_CALL_DEFEQE;SOURCE_CALL_INFERIO] THEN MESON_TAC[]);;
let SOURCE_ENSURE_SORT_REFINES = prove
 (`!env left right d e. source_callsRefines env left right ==>
   source_resultRefines(source_ensureSort left env d e)(source_ensureSort right env d e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_ENSURE_SORT] THEN
  MATCH_MP_TAC SOURCE_RESULT_REFINES_BIND THEN
  ASM_MESON_TAC[SOURCE_CALLS_REFINES;SOURCE_RESULT_REFINES_REFL]);;
let SOURCE_DEFEQ_ARG_REFINES = prove
 (`!env left right d a ta ty. source_callsRefines env left right ==>
   source_resultRefines(source_defeqArg left env d a ta ty)(source_defeqArg right env d a ta ty)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_DEFEQ_ARG] THEN
  COND_CASES_TAC THEN ASM_MESON_TAC[SOURCE_CALLS_REFINES]);;
let source_success_refinement_theorems=[
 "SOURCE_RESULT_REFINES_REFL",SOURCE_RESULT_REFINES_REFL;
 "SOURCE_RESULT_REFINES_TRANS",SOURCE_RESULT_REFINES_TRANS;
 "SOURCE_RESULT_REFINES_THROW",SOURCE_RESULT_REFINES_THROW;
 "SOURCE_RESULT_REFINES_BIND",SOURCE_RESULT_REFINES_BIND;
 "SOURCE_RESULT_REFINES_IF",SOURCE_RESULT_REFINES_IF;
 "SOURCE_CALLS_REFINES_REFL",SOURCE_CALLS_REFINES_REFL;
 "SOURCE_CALLS_REFINES_TRANS",SOURCE_CALLS_REFINES_TRANS;
 "SOURCE_CALLS_REFINES_IO",SOURCE_CALLS_REFINES_IO;
 "SOURCE_ENSURE_SORT_REFINES",SOURCE_ENSURE_SORT_REFINES;
 "SOURCE_DEFEQ_ARG_REFINES",SOURCE_DEFEQ_ARG_REFINES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SUCCESS REFINEMENT VERIFIED] %s\n%!" name)source_success_refinement_theorems;;
