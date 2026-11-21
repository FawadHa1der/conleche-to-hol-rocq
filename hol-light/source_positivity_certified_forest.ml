(* A concrete forest certificate keeps the checked frame, occurrence
   stack, and exact final constructor records of every reachable node. *)
open Con_leche;;
open Source_positivity_tree;;
open Source_positivity_node_structure;;
open Source_positivity_node_frames;;
open Source_positivity_recorded_frames;;
let SOURCE_POS_CERTIFIED_FOREST = new_definition
 `source_posCertifiedForest r env ctx tbl roots <=>
   ALL(\t. source_posOcc t=[])roots /\
   ALL(source_posNodeFrame r env ctx)(source_posForest roots) /\
   source_posTreeRecords r env ctx tbl roots`;;
let SOURCE_POS_CERTIFIED_NIL = prove
 (`!r env ctx tbl. source_posCertifiedForest r env ctx tbl[]`,
  REWRITE_TAC[SOURCE_POS_CERTIFIED_FOREST;SOURCE_POS_NODES;ALL;SOURCE_POS_TREE_RECORDS_NIL]);;
let SOURCE_POS_CERTIFIED_APPEND = prove
 (`!r env ctx tbl xs ys.
   source_posCertifiedForest r env ctx tbl(APPEND xs ys) <=>
   source_posCertifiedForest r env ctx tbl xs /\ source_posCertifiedForest r env ctx tbl ys`,
  REWRITE_TAC[SOURCE_POS_CERTIFIED_FOREST;SOURCE_POS_FOREST_APPEND;ALL_APPEND;SOURCE_POS_TREE_RECORDS_APPEND] THEN
  MESON_TAC[]);;
let SOURCE_POS_CERTIFIED_MAP = prove
 (`!xs:A list. !r env ctx tbl f. ALL(\x. source_posCertifiedForest r env ctx tbl[f x])xs ==>
   source_posCertifiedForest r env ctx tbl(MAP f xs)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[MAP;SOURCE_POS_CERTIFIED_NIL];ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "IH") THEN REPEAT GEN_TAC THEN REWRITE_TAC[MAP;ALL] THEN STRIP_TAC THEN
  REMOVE_THEN "IH" (MP_TAC o SPECL
   [`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`tbl:source_nest_ctor_nf list`;`f:A->source_pos_tree`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`tbl:source_nest_ctor_nf list`;
    `[(f:A->source_pos_tree)h]`;`MAP(f:A->source_pos_tree)t`] SOURCE_POS_CERTIFIED_APPEND) THEN
  REWRITE_TAC[APPEND] THEN ASM_REWRITE_TAC[]);;
let source_positivity_certified_forest_theorems=[
 "SOURCE_POS_CERTIFIED_NIL",SOURCE_POS_CERTIFIED_NIL;
 "SOURCE_POS_CERTIFIED_APPEND",SOURCE_POS_CERTIFIED_APPEND;
 "SOURCE_POS_CERTIFIED_MAP",SOURCE_POS_CERTIFIED_MAP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY CERTIFIED FOREST VERIFIED] %s\n%!" name)source_positivity_certified_forest_theorems;;
