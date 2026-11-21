(* The actual preorder construction supplies both directions of the
   parent relation, not merely an unindexed existence of a parent. *)
open Con_leche;;
open Source_positivity_tree;;
open Source_positivity_annotation;;
open Source_positivity_annotation_range;;
open Source_positivity_annotation_links;;
let SOURCE_POS_ANNOTATE_SPEC = prove
 (`(!t off par. source_posAnnParent par off[t](source_posAnnotate t off par) /\
     source_posAnnChildren(source_posAnnotate t off par)) /\
   (!ts off par. source_posAnnParent par off ts(source_posAnnotateForest ts off par) /\
     source_posAnnChildren(source_posAnnotateForest ts off par))`,
  MATCH_MP_TAC source_pos_tree_INDUCT THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_POS_ANNOTATE] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_POS_ANN_PARENT_NODE THEN REWRITE_TAC[SOURCE_POS_KIDS] THEN
      ASM_MESON_TAC[SOURCE_POS_ANNOTATE_RANGE];
      MATCH_MP_TAC SOURCE_POS_ANN_CHILDREN_NODE THEN REWRITE_TAC[SOURCE_POS_KIDS] THEN
      ASM_MESON_TAC[SOURCE_POS_ANNOTATE_ROOT]];
    REWRITE_TAC[SOURCE_POS_ANNOTATE;SOURCE_POS_ANN_PARENT;SOURCE_POS_ANN_CHILDREN;MEM];
    MAP_EVERY X_GEN_TAC[`t:source_pos_tree`;`ts:source_pos_tree list`] THEN STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC[`off:num`;`par:num`] THEN REWRITE_TAC[SOURCE_POS_ANNOTATE] THEN CONJ_TAC THENL
     [MP_TAC(SPECL[`par:num`;`off:num`;`[t:source_pos_tree]`;`ts:source_pos_tree list`;
       `source_posAnnotate t off par`;`source_posAnnotateForest ts(off+LENGTH(source_posNodes t))par`]
       SOURCE_POS_ANN_PARENT_APPEND) THEN
      ASM_REWRITE_TAC[APPEND;SOURCE_POS_ANNOTATE_LENGTH];
      MATCH_MP_TAC SOURCE_POS_ANN_CHILDREN_APPEND THEN ASM_REWRITE_TAC[]]]);;
let SOURCE_POS_FOREST_OCCURRENCE_LINKS = prove
 (`!ts.
   MAP FST(source_posAnnotateForest ts 1 0)=source_posForest ts /\
   source_posAnnParent 0 1 ts(source_posAnnotateForest ts 1 0) /\
   source_posAnnChildren(source_posAnnotateForest ts 1 0) /\
   (!u i p. MEM(u,i,p)(source_posAnnotateForest ts 1 0) ==>
     1<=i /\ i<1+LENGTH(source_posForest ts))`,
  REWRITE_TAC[SOURCE_POS_ANNOTATE_NODES] THEN MESON_TAC[SOURCE_POS_ANNOTATE_SPEC;SOURCE_POS_ANNOTATE_RANGE]);;
let source_positivity_annotation_spec_theorems=[
 "SOURCE_POS_ANNOTATE_SPEC",SOURCE_POS_ANNOTATE_SPEC;
 "SOURCE_POS_FOREST_OCCURRENCE_LINKS",SOURCE_POS_FOREST_OCCURRENCE_LINKS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY ANNOTATION SPEC VERIFIED] %s\n%!" name)source_positivity_annotation_spec_theorems;;
