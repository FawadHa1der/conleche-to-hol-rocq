(* The concrete preorder annotation induces functional parent pointers.
   Child occurrences retain the exact calling parent occurrence. *)
open Con_leche;;
open Source_positivity_tree;;
open Source_positivity_annotation_spec;;
open Source_positivity_annotation_links;;
open Source_positivity_annotation_unique;;
open Source_positivity_occurrence_lookup;;
let SOURCE_POS_INDEXED_PARENT = prove
 (`!rows roots u i p. source_posAnnParent 0 1 roots rows /\ source_posAnnUnique rows /\ MEM(u,i,p)rows ==>
   (p=0 /\ MEM u roots) \/
   (1<=p /\ p<i /\ MEM u(source_posKids(source_posIndexedNode rows p)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_POS_ANN_PARENT] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`u:source_pos_tree`;`i:num`;`p:num`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `v:source_pos_tree`(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC))))) THENL
   [ASM_REWRITE_TAC[];DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `source_posIndexedNode rows p=v` SUBST1_TAC THENL
     [ASM_MESON_TAC[SOURCE_POS_OCCURRENCE_SELECTED];ASM_REWRITE_TAC[]]]);;
let SOURCE_POS_INDEXED_CHILD = prove
 (`!rows u i p k. source_posAnnChildren rows /\ source_posAnnUnique rows /\ MEM(u,i,p)rows /\ MEM k(source_posKids u) ==>
   ?j. MEM(k,j,i)rows /\ source_posIndexedNode rows j=k /\ source_posParent rows j=i`,
  REWRITE_TAC[SOURCE_POS_ANN_CHILDREN] THEN MESON_TAC[SOURCE_POS_OCCURRENCE_SELECTED]);;
let SOURCE_POS_CONSTRUCTED_PARENT_POINTERS = prove
 (`!ts u i p. MEM(u,i,p)(source_posAnnotateForest ts 1 0) ==>
   source_posIndexedNode(source_posAnnotateForest ts 1 0)i=u /\
   source_posParent(source_posAnnotateForest ts 1 0)i=p /\
   ((p=0 /\ MEM u ts) \/
    (1<=p /\ p<i /\ MEM u(source_posKids(source_posIndexedNode(source_posAnnotateForest ts 1 0)p)))) /\
   (!k. MEM k(source_posKids u) ==> ?j.
     MEM(k,j,i)(source_posAnnotateForest ts 1 0) /\
     source_posIndexedNode(source_posAnnotateForest ts 1 0)j=k /\
     source_posParent(source_posAnnotateForest ts 1 0)j=i)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_posAnnUnique(source_posAnnotateForest ts 1 0) /\
    source_posAnnParent 0 1 ts(source_posAnnotateForest ts 1 0) /\
    source_posAnnChildren(source_posAnnotateForest ts 1 0)` STRIP_ASSUME_TAC THENL
   [MESON_TAC[SOURCE_POS_ANNOTATE_UNIQUE;SOURCE_POS_ANNOTATE_SPEC];ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_POS_OCCURRENCE_SELECTED];
    ASM_MESON_TAC[SOURCE_POS_OCCURRENCE_SELECTED];
    MATCH_MP_TAC SOURCE_POS_INDEXED_PARENT THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[SOURCE_POS_INDEXED_CHILD]]);;
let source_positivity_occurrence_edges_theorems=[
 "SOURCE_POS_INDEXED_PARENT",SOURCE_POS_INDEXED_PARENT;
 "SOURCE_POS_INDEXED_CHILD",SOURCE_POS_INDEXED_CHILD;
 "SOURCE_POS_CONSTRUCTED_PARENT_POINTERS",SOURCE_POS_CONSTRUCTED_PARENT_POINTERS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY OCCURRENCE EDGES VERIFIED] %s\n%!" name)source_positivity_occurrence_edges_theorems;;
