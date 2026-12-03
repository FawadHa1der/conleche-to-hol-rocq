(* The actual major rescue and preparation chain preserves successes.
   Rule-k, recursive eta, And rescue and literal conversion remain in their
   original order, with every stored guard retained. *)
open Con_leche;;
open Source_inference;;
open Source_major;;
open Source_success_refinement;;
open Source_refinement_inference;;
open Source_refinement_primitives;;
open Source_refinement_iota;;
let SOURCE_CHECKED_FABRICATION_REFINES = prove
 (`!mode env left right d tmaj major fab. source_callsRefines env left right ==>
   source_resultRefines(source_checkedFabrication mode left env d tmaj major fab)(source_checkedFabrication mode right env d tmaj major fab)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_CHECKED_FABRICATION;LET_DEF;LET_END_DEF] THEN
  source_refinement_tac[SOURCE_PROOF_IRREL_REFINES]);;
let SOURCE_MAJOR_TO_CTOR_REFINES = prove
 (`!mode env left right d recName rules major. source_callsRefines env left right ==>
   source_resultRefines(source_majorToCtor mode left env d recName rules major)(source_majorToCtor mode right env d recName rules major)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_MAJOR_TO_CTOR;LET_DEF;LET_END_DEF] THEN
  source_refinement_tac[SOURCE_CHECKED_FABRICATION_REFINES]);;
let SOURCE_PREPARE_MAJOR_REFINES = prove
 (`!mode env left right d recName rules major. source_callsRefines env left right ==>
   source_resultRefines(source_prepareMajor mode left env d recName rules major)(source_prepareMajor mode right env d recName rules major)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_PREPARE_MAJOR;LET_DEF;LET_END_DEF] THEN
  source_refinement_tac[SOURCE_MAJOR_TO_CTOR_REFINES;SOURCE_LIT_MAJOR_REFINES]);;
let SOURCE_RUN_IOTA_REFINES = prove
 (`!mode env left right d e. source_callsRefines env left right ==>
   source_resultRefines(source_runIota mode left env d e)(source_runIota mode right env d e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_RUN_IOTA] THEN
  MATCH_MP_TAC SOURCE_IOTA_REC_REFINES THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_PREPARE_MAJOR_REFINES]);;
let source_refinement_major_theorems=[
 "SOURCE_CHECKED_FABRICATION_REFINES",SOURCE_CHECKED_FABRICATION_REFINES;
 "SOURCE_MAJOR_TO_CTOR_REFINES",SOURCE_MAJOR_TO_CTOR_REFINES;
 "SOURCE_PREPARE_MAJOR_REFINES",SOURCE_PREPARE_MAJOR_REFINES;
 "SOURCE_RUN_IOTA_REFINES",SOURCE_RUN_IOTA_REFINES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE REFINEMENT MAJOR VERIFIED] %s\n%!" name)source_refinement_major_theorems;;

