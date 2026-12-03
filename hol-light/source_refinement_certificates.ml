(* Actual equality certificate branches. No semantic eta or
   proof-irrelevance claim is required for operational success refinement. *)
open Con_leche;;
open Source_inference;;
open Source_certificates;;
open Source_eta;;
open Source_success_refinement;;
open Source_refinement_inference;;
open Source_refinement_primitives;;
let SOURCE_PROP_IRREL_REFINES = prove
 (`!env left right d a b. source_callsRefines env left right ==>
   source_resultRefines(source_propIrrel left env d a b)(source_propIrrel right env d a b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_PROP_IRREL;LET_DEF;LET_END_DEF] THEN
  source_refinement_tac[SOURCE_PROOF_IRREL_REFINES]);;
let SOURCE_STRUCT_ETA_WITH_REFINES = prove
 (`!env left right d a b wtb. source_callsRefines env left right ==>
   source_resultRefines(source_structEtaCertWith left env d a b wtb)(source_structEtaCertWith right env d a b wtb)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_STRUCT_ETA_WITH;LET_DEF;LET_END_DEF] THEN
  source_refinement_tac[SOURCE_DEFEQ_LIST_REFINES]);;
let SOURCE_STRUCT_ETA_CERT_REFINES = prove
 (`!env left right d a b. source_callsRefines env left right ==>
   source_resultRefines(source_structEtaCert left env d a b)(source_structEtaCert right env d a b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_STRUCT_ETA_CERT;LET_DEF;LET_END_DEF] THEN
  source_refinement_tac[SOURCE_STRUCT_ETA_WITH_REFINES]);;
let SOURCE_STRUCT_UNIT_CERT_REFINES = prove
 (`!env left right d a b. source_callsRefines env left right ==>
   source_resultRefines(source_structUnitCert left env d a b)(source_structUnitCert right env d a b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_STRUCT_UNIT_CERT;LET_DEF;LET_END_DEF] THEN
  source_refinement_tac[]);;
let SOURCE_STUCK_IRREL_REFINES = prove
 (`!env left right d a b. source_callsRefines env left right ==>
   source_resultRefines(source_stuckIrrel left env d a b)(source_stuckIrrel right env d a b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_STUCK_IRREL;LET_DEF;LET_END_DEF] THEN
  source_refinement_tac[SOURCE_STRUCT_ETA_CERT_REFINES;SOURCE_STRUCT_UNIT_CERT_REFINES;SOURCE_PROOF_IRREL_REFINES]);;
let SOURCE_ETA_CERT_REFINES = prove
 (`!mode env left right d A body b. source_callsRefines env left right ==>
   source_resultRefines(source_etaCert mode left env d A body b)(source_etaCert mode right env d A body b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_ETA_CERT;LET_DEF;LET_END_DEF] THEN
  source_refinement_tac[]);;
let source_refinement_certificates_theorems=[
 "SOURCE_PROP_IRREL_REFINES",SOURCE_PROP_IRREL_REFINES;
 "SOURCE_STRUCT_ETA_WITH_REFINES",SOURCE_STRUCT_ETA_WITH_REFINES;
 "SOURCE_STRUCT_ETA_CERT_REFINES",SOURCE_STRUCT_ETA_CERT_REFINES;
 "SOURCE_STRUCT_UNIT_CERT_REFINES",SOURCE_STRUCT_UNIT_CERT_REFINES;
 "SOURCE_STUCK_IRREL_REFINES",SOURCE_STUCK_IRREL_REFINES;
 "SOURCE_ETA_CERT_REFINES",SOURCE_ETA_CERT_REFINES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE REFINEMENT CERTIFICATES VERIFIED] %s\n%!" name)source_refinement_certificates_theorems;;

