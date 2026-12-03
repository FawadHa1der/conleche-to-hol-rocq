(* Concrete leaf and list/telescope refinements for the knot monotonicity
   induction. The original operations and their bounded loops are unchanged. *)
open Con_leche;;
open Source_inference;;
open Source_lambda;;
open Source_quick;;
open Source_literal_ops;;
open Source_native;;
open Source_proof_irrel;;
open Source_success_refinement;;
open Source_refinement_inference;;
let SOURCE_LAMS_INNER_REFINES = prove
 (`!mode env left right d b1 b2. source_callsRefines env left right ==>
   source_resultRefines(source_defeqLamsInner mode left env d b1 b2)(source_defeqLamsInner mode right env d b1 b2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_DEFEQ_LAMS_INNER;LET_DEF;LET_END_DEF] THEN
  source_refinement_tac[]);;
let SOURCE_LAMS_REFINES = prove
 (`!fuel mode env left right d A1 b1 A2 b2. source_callsRefines env left right ==>
   source_resultRefines(source_defeqLams mode left env fuel d A1 b1 A2 b2)
    (source_defeqLams mode right env fuel d A1 b1 A2 b2)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_DEFEQ_LAMS;LET_DEF;LET_END_DEF] THEN
  source_refinement_tac[SOURCE_LAMS_INNER_REFINES]);;
let SOURCE_QUICK_REFINES = prove
 (`!mode env left right d a b. source_callsRefines env left right ==>
   source_resultRefines(source_quickDefEq mode left env d a b)(source_quickDefEq mode right env d a b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_QUICK_DEFEQ;LET_DEF;LET_END_DEF] THEN
  source_refinement_tac[SOURCE_LAMS_REFINES]);;
let SOURCE_DEFEQ_LIST_REFINES = prove
 (`!xs env left right d ys. source_callsRefines env left right ==>
   source_resultRefines(source_defEqList left env d xs ys)(source_defEqList right env d xs ys)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_DEFEQ_LIST] THEN source_refinement_tac[]);;
let SOURCE_DEFEQ_SPINE_REFINES = prove
 (`!env left right d a b. source_callsRefines env left right ==>
   source_resultRefines(source_defeqSpine left env d a b)(source_defeqSpine right env d a b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_DEFEQ_SPINE;LET_DEF;LET_END_DEF] THEN
  source_refinement_tac[SOURCE_DEFEQ_LIST_REFINES]);;
let SOURCE_MAJOR_LITERAL_REFINES = prove
 (`!lit env left right d. source_callsRefines env left right ==>
   source_resultRefines(source_majorLiteral left env d lit)(source_majorLiteral right env d lit)`,
  MATCH_MP_TAC literal_INDUCT THEN CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_MAJOR_LITERAL] THEN source_refinement_tac[]);;
let SOURCE_LIT_MAJOR_REFINES = prove
 (`!env left right d e. source_callsRefines env left right ==>
   source_resultRefines(source_litMajorToCtor left env d e)(source_litMajorToCtor right env d e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_LIT_MAJOR_TO_CTOR;LET_DEF;LET_END_DEF] THEN
  source_refinement_tac[SOURCE_MAJOR_LITERAL_REFINES]);;
let SOURCE_PROJ_LIT_REFINES = prove
 (`!env left right d e. source_callsRefines env left right ==>
   source_resultRefines(source_projLitToCtor left env d e)(source_projLitToCtor right env d e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_PROJ_LIT_TO_CTOR;LET_DEF;LET_END_DEF] THEN
  source_refinement_tac[]);;
let SOURCE_REDUCE_NAT_REFINES = prove
 (`!env left right d e. source_callsRefines env left right ==>
   source_resultRefines(source_reduceNat left env d e)(source_reduceNat right env d e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_REDUCE_NAT;LET_DEF;LET_END_DEF] THEN
  source_refinement_tac[]);;
let SOURCE_PROOF_IRREL_REFINES = prove
 (`!env left right d a b. source_callsRefines env left right ==>
   source_resultRefines(source_proofIrrel left env d a b)(source_proofIrrel right env d a b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_PROOF_IRREL;LET_DEF;LET_END_DEF] THEN
  source_refinement_tac[]);;
let source_refinement_primitives_theorems=[
 "SOURCE_LAMS_INNER_REFINES",SOURCE_LAMS_INNER_REFINES;
 "SOURCE_LAMS_REFINES",SOURCE_LAMS_REFINES;
 "SOURCE_QUICK_REFINES",SOURCE_QUICK_REFINES;
 "SOURCE_DEFEQ_LIST_REFINES",SOURCE_DEFEQ_LIST_REFINES;
 "SOURCE_DEFEQ_SPINE_REFINES",SOURCE_DEFEQ_SPINE_REFINES;
 "SOURCE_MAJOR_LITERAL_REFINES",SOURCE_MAJOR_LITERAL_REFINES;
 "SOURCE_LIT_MAJOR_REFINES",SOURCE_LIT_MAJOR_REFINES;
 "SOURCE_PROJ_LIT_REFINES",SOURCE_PROJ_LIT_REFINES;
 "SOURCE_REDUCE_NAT_REFINES",SOURCE_REDUCE_NAT_REFINES;
 "SOURCE_PROOF_IRREL_REFINES",SOURCE_PROOF_IRREL_REFINES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE REFINEMENT PRIMITIVES VERIFIED] %s\n%!" name)source_refinement_primitives_theorems;;

