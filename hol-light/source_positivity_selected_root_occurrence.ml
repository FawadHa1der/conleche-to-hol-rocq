(* A root leaf is assigned an actual preorder occurrence with parent
   zero; equal or cached trees remain distinct possible occurrences. *)
open Con_leche;;
open Source_positivity_annotation;;
open Source_positivity_occurrence_edges;;
open Source_positivity_occurrence_domain;;
open Source_positivity_owner_domain;;
open Source_positivity_owner_parent_frame;;
open Source_positivity_node_frames;;
open Source_positivity_forest_depth;;
open Source_positivity_admissible_values;;
open Source_positivity_true_admissible;;
let SOURCE_POS_SELECTED_ROOT_OCCURRENCE = prove
 (`!roots rows r env ctx u.
   rows=source_posAnnotateForest roots 1 0 /\
   ALL(source_posNodeFrame r env ctx)(source_posForest roots) /\
   MEM u roots /\ source_posOcc u=[] ==>
   ?child. 0<child /\ child<1+LENGTH(source_posForest roots) /\
    source_posIndexedNode rows child=u /\ source_posParent rows child=0 /\
    source_posDepth roots rows 0<source_posDepth roots rows child /\
    source_posAncestor rows child=[] /\ source_posAnc u=[]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?child:num. MEM(u,child,0)(rows:(source_pos_tree#num#num)list)` (X_CHOOSE_THEN `child:num` ASSUME_TAC) THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_POS_ANNOTATE_ROOT THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `1<=child /\ child<1+LENGTH(source_posForest roots)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_POS_OCCURRENCE_DOMAIN];ALL_TAC] THEN
  SUBGOAL_THEN `0<child /\ ~(child=0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LE_1;LT_NZ];ALL_TAC] THEN
  MP_TAC(ISPECL[`roots:source_pos_tree list`;`u:source_pos_tree`;`child:num`;`0`]SOURCE_POS_CONSTRUCTED_PARENT_POINTERS) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[];
   DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th)))] THEN
  SUBGOAL_THEN `source_posIndexedNode rows child=u /\ source_posParent rows child=0` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `MEM u(source_posForest roots)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_POS_ROW_NODE_MEMBER];ALL_TAC] THEN
  SUBGOAL_THEN `source_posAnc u=[]` ASSUME_TAC THENL
   [SUBGOAL_THEN `source_posNodeFrame r env ctx u` MP_TAC THENL
     [ASM_MESON_TAC[ALL_MEM];REWRITE_TAC[SOURCE_POS_NODE_FRAME] THEN ASM_MESON_TAC[]];ALL_TAC] THEN
  EXISTS_TAC `child:num` THEN ASM_REWRITE_TAC[SOURCE_POS_ANCESTOR;SOURCE_POS_DEPTH] THEN
  ASM_MESON_TAC[SOURCE_POS_DEPTH_BOUND]);;
let source_positivity_selected_root_occurrence_theorems=[
 "SOURCE_POS_SELECTED_ROOT_OCCURRENCE",SOURCE_POS_SELECTED_ROOT_OCCURRENCE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY SELECTED ROOT OCCURRENCE VERIFIED] %s\n%!" name)source_positivity_selected_root_occurrence_theorems;;
