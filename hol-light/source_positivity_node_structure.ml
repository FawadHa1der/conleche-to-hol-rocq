(* Finite forest depth and occurrence-stack facts derived from the actual
   positivity derivation, before any semantic interpretation is assigned. *)
open Con_leche;;
open Source_positivity_tree;;
open Source_positivity_derivation;;
let SOURCE_POS_FOREST_APPEND = prove
 (`!ts ts'. source_posForest(APPEND ts ts')=APPEND(source_posForest ts)(source_posForest ts')`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND;SOURCE_POS_NODES;APPEND_ASSOC]);;
let SOURCE_POS_FOREST_HEIGHT_BOUND = prove
 (`!ts t. MEM t ts ==> source_posHeight t<=source_posForestHeight ts`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM;SOURCE_POS_HEIGHT] THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN REWRITE_TAC[MAX] THEN COND_CASES_TAC THEN
  ASM_MESON_TAC[LE_REFL;LE_TRANS;NOT_LE;LT_IMP_LE]);;
let SOURCE_POS_CHILD_HEIGHT = prove
 (`!t k. MEM k(source_posKids t) ==> source_posHeight k<source_posHeight t`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `t:source_pos_tree`(CONJUNCT1(cases "source_pos_tree"))) THEN
  REWRITE_TAC[SOURCE_POS_KIDS;SOURCE_POS_HEIGHT;LT_SUC_LE] THEN
  MATCH_ACCEPT_TAC(SPECL[`a4:source_pos_tree list`;`k:source_pos_tree`]SOURCE_POS_FOREST_HEIGHT_BOUND));;
let SOURCE_POS_J_OCC = new_recursive_definition source_pos_judgement_RECURSION
 `(!ctx prog dep kb e kind nf. source_posJOcc ctx(SourcePosField prog dep kb e kind nf)=prog) /\
  (!ctx prog base n j cur kinds nds body. source_posJOcc ctx(SourcePosTele prog base n j cur kinds nds body)=prog) /\
  (!ctx prog hi us ds names holes cs. source_posJOcc ctx(SourcePosCtors prog hi us ds names holes cs)=prog) /\
  (!ctx prog us ds grp. source_posJOcc ctx(SourcePosFrame prog us ds grp)=source_posGroupStack ctx prog us ds grp)`;;
let SOURCE_POS_DERIV_TOP = prove
 (`!r env ctx j ts. source_posDeriv r env ctx j ts ==>
   ALL(\t. source_posOcc t=source_posJOcc ctx j)ts`,
  MATCH_MP_TAC SOURCE_POS_DERIV_INDUCT THEN
  REWRITE_TAC[SOURCE_POS_J_OCC;ALL;ALL_APPEND;SOURCE_POS_OCC] THEN MESON_TAC[]);;
let source_positivity_node_structure_theorems=[
 "SOURCE_POS_FOREST_APPEND",SOURCE_POS_FOREST_APPEND;
 "SOURCE_POS_FOREST_HEIGHT_BOUND",SOURCE_POS_FOREST_HEIGHT_BOUND;
 "SOURCE_POS_CHILD_HEIGHT",SOURCE_POS_CHILD_HEIGHT;
 "SOURCE_POS_DERIV_TOP",SOURCE_POS_DERIV_TOP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY NODE STRUCTURE VERIFIED] %s\n%!" name)source_positivity_node_structure_theorems;;
