(* Actual iota firing success refinement, including constructor argument
   certificates and the selected recursor rule. *)
open Con_leche;;
open Source_inference;;
open Source_iota;;
open Source_success_refinement;;
open Source_refinement_inference;;
open Source_refinement_primitives;;
let SOURCE_IOTA_CERTS_REFINES = prove
 (`!args env left right d ty. source_callsRefines env left right ==>
   source_resultRefines(source_iotaCertsFull args left env d ty)(source_iotaCertsFull args right env d ty)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_IOTA_CERTS_FULL] THEN source_refinement_tac[]);;
let SOURCE_IOTA_INDEX_REFINES = prove
 (`!env left right d mI rP cnP ty margs idx. source_callsRefines env left right ==>
   source_resultRefines(source_iotaIndexOk left env d mI rP cnP ty margs idx)(source_iotaIndexOk right env d mI rP cnP ty margs idx)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_IOTA_INDEX_OK;LET_DEF;LET_END_DEF] THEN
  source_refinement_tac[SOURCE_DEFEQ_LIST_REFINES]);;
let SOURCE_FIRE_CHECK_REFINES = prove
 (`!mode env left right d cv mI rP rl cvj us usj args margs. source_callsRefines env left right ==>
   source_resultRefines(source_fireCheck mode left env d cv mI rP rl cvj us usj args margs)(source_fireCheck mode right env d cv mI rP rl cvj us usj args margs)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_FIRE_CHECK;LET_DEF;LET_END_DEF] THEN
  source_refinement_tac[SOURCE_DEFEQ_LIST_REFINES;SOURCE_IOTA_CERTS_REFINES;SOURCE_IOTA_INDEX_REFINES]);;
let SOURCE_IOTA_PREPARED_REFINES = prove
 (`!mode env left right d cv mI rP rules us args major. source_callsRefines env left right ==>
   source_resultRefines(source_iotaPrepared mode left env d cv mI rP rules us args major)(source_iotaPrepared mode right env d cv mI rP rules us args major)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_IOTA_PREPARED;LET_DEF;LET_END_DEF] THEN
  source_refinement_tac[SOURCE_FIRE_CHECK_REFINES]);;
let SOURCE_IOTA_REC_REFINES = prove
 (`!mode env left right prepare prepare' d e.
   source_callsRefines env left right /\
   (!depth name rules major. source_resultRefines(prepare env depth name rules major)
      (prepare' env depth name rules major)) ==>
   source_resultRefines(source_iotaRec mode left prepare env d e)
    (source_iotaRec mode right prepare' env d e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_IOTA_REC;LET_DEF;LET_END_DEF] THEN
  source_refinement_tac[SOURCE_IOTA_PREPARED_REFINES]);;
let source_refinement_iota_theorems=[
 "SOURCE_IOTA_CERTS_REFINES",SOURCE_IOTA_CERTS_REFINES;
 "SOURCE_IOTA_INDEX_REFINES",SOURCE_IOTA_INDEX_REFINES;
 "SOURCE_FIRE_CHECK_REFINES",SOURCE_FIRE_CHECK_REFINES;
 "SOURCE_IOTA_PREPARED_REFINES",SOURCE_IOTA_PREPARED_REFINES;
 "SOURCE_IOTA_REC_REFINES",SOURCE_IOTA_REC_REFINES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE REFINEMENT IOTA VERIFIED] %s\n%!" name)source_refinement_iota_theorems;;

