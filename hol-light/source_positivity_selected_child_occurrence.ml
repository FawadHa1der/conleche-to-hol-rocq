(* A selected child is located under the particular indexed parent visit.
   Its frame either extends that parent's group or executes a cache reset. *)
open Con_leche;;
open Source_positivity_occurrence_edges;;
open Source_positivity_occurrence_domain;;
open Source_positivity_owner_domain;;
open Source_positivity_owner_parent_frame;;
open Source_positivity_node_frames;;
open Source_positivity_forest_depth;;
open Source_positivity_admissible_values;;
open Source_positivity_true_admissible;;
let SOURCE_POS_SELECTED_CHILD_OCCURRENCE = prove
 (`!roots rows r env ctx b u.
   rows=source_posAnnotateForest roots 1 0 /\ 1<=b /\ b<1+LENGTH(source_posForest roots) /\
   ALL(source_posNodeFrame r env ctx)(source_posForest roots) /\
   MEM u(source_posKids(source_posIndexedNode rows b)) ==>
   ?child. b<child /\ child<1+LENGTH(source_posForest roots) /\
    source_posIndexedNode rows child=u /\ source_posParent rows child=b /\
    source_posDepth roots rows b<source_posDepth roots rows child /\
    (source_posAncestor rows child=source_posGroupStack ctx(source_posAnc(source_posIndexedNode rows b))
      (source_keyLevels(source_posKey(source_posIndexedNode rows b)))
      (source_keyArgs(source_posKey(source_posIndexedNode rows b)))(source_posGroup(source_posIndexedNode rows b)) \/
     source_posAncestor rows child=[])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?t:source_pos_tree. ?p:num. MEM(t,b,p)(rows:(source_pos_tree#num#num)list)` (X_CHOOSE_THEN `t:source_pos_tree`(X_CHOOSE_THEN `p:num` ASSUME_TAC)) THENL
   [ASM_REWRITE_TAC[SOURCE_POS_OCCURRENCE_DOMAIN];ALL_TAC] THEN
  MP_TAC(ISPECL[`roots:source_pos_tree list`;`t:source_pos_tree`;`b:num`;`p:num`]SOURCE_POS_CONSTRUCTED_PARENT_POINTERS) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[];
   DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN ASSUME_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2 th))))] THEN
  SUBGOAL_THEN `?child. MEM(u,child,b)rows /\ source_posIndexedNode rows child=u /\ source_posParent rows child=b`
   (X_CHOOSE_THEN `child:num` STRIP_ASSUME_TAC) THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `~(b=0) /\ 1<=child /\ child<1+LENGTH(source_posForest roots)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[LE_1];ASM_MESON_TAC[SOURCE_POS_OCCURRENCE_DOMAIN]];ALL_TAC] THEN
  SUBGOAL_THEN `b<child` ASSUME_TAC THENL
   [MP_TAC(ISPECL[`roots:source_pos_tree list`;`u:source_pos_tree`;`child:num`;`b:num`]SOURCE_POS_CONSTRUCTED_PARENT_POINTERS) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[];ASM_MESON_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `~(child=0) /\ MEM(source_posIndexedNode rows b)(source_posForest roots) /\ MEM u(source_posForest roots)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[LE_1];CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_POS_ROW_NODE_MEMBER];
      ASM_MESON_TAC[SOURCE_POS_ROW_NODE_MEMBER]]];ALL_TAC] THEN
  SUBGOAL_THEN `source_posNodeFrame r env ctx(source_posIndexedNode rows b) /\ source_posNodeFrame r env ctx u` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
  EXISTS_TAC `child:num` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_POS_DEPTH] THEN MATCH_MP_TAC SOURCE_POS_CHILD_DEPTH THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    MP_TAC(ASSUME `source_posNodeFrame r env ctx(source_posIndexedNode rows b)`) THEN
    MP_TAC(ASSUME `source_posNodeFrame r env ctx u`) THEN
    REWRITE_TAC[SOURCE_POS_NODE_FRAME] THEN ASM_REWRITE_TAC[SOURCE_POS_ANCESTOR] THEN
    ASM_MESON_TAC[ALL_MEM]]);;
let source_positivity_selected_child_occurrence_theorems=["SOURCE_POS_SELECTED_CHILD_OCCURRENCE",SOURCE_POS_SELECTED_CHILD_OCCURRENCE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY SELECTED CHILD OCCURRENCE VERIFIED] %s\n%!" name)source_positivity_selected_child_occurrence_theorems;;
