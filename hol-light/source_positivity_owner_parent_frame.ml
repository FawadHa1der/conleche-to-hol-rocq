(* A nonempty ancestor stack belongs to an actual parent occurrence.
   Cached nodes reset to the empty stack and therefore cannot introduce
   a spurious owner edge. *)
open Con_leche;;
open Source_positivity_tree;;
open Source_positivity_annotation;;
open Source_positivity_occurrence_lookup;;
open Source_positivity_annotation_spec;;
open Source_positivity_occurrence_edges;;
open Source_positivity_owner_domain;;
open Source_positivity_stack_induction;;
open Source_positivity_node_frames;;
open Source_positivity_forest_depth;;
let SOURCE_POS_ROW_NODE_MEMBER = prove
 (`!ts t b p. MEM(t,b,p)(source_posAnnotateForest ts 1 0) ==> MEM t(source_posForest ts)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  GEN_REWRITE_TAC RAND_CONV[GSYM(SPECL[`ts:source_pos_tree list`;`1`;`0`](CONJUNCT2 SOURCE_POS_ANNOTATE_NODES))] THEN
  REWRITE_TAC[MEM_MAP] THEN EXISTS_TAC `(t:source_pos_tree,b:num,p:num)` THEN ASM_REWRITE_TAC[FST]);;
let SOURCE_POS_ROW_ANCESTOR_PARENT = prove
 (`!ts r env ctx t b p.
   ALL(\t. source_posOcc t=[])ts /\ ALL(source_posNodeFrame r env ctx)(source_posForest ts) /\
   MEM(t,b,p)(source_posAnnotateForest ts 1 0) /\ ~(source_posAnc t=[]) ==>
   1<=p /\ p<b /\ MEM(source_posIndexedNode(source_posAnnotateForest ts 1 0)p)(source_posForest ts) /\
   MEM t(source_posKids(source_posIndexedNode(source_posAnnotateForest ts 1 0)p)) /\
   source_posAnc t=source_posGroupStack ctx(source_posAnc(source_posIndexedNode(source_posAnnotateForest ts 1 0)p))
    (source_keyLevels(source_posKey(source_posIndexedNode(source_posAnnotateForest ts 1 0)p)))
    (source_keyArgs(source_posKey(source_posIndexedNode(source_posAnnotateForest ts 1 0)p)))
    (source_posGroup(source_posIndexedNode(source_posAnnotateForest ts 1 0)p)) /\
   source_posNodeDepth ts(source_posIndexedNode(source_posAnnotateForest ts 1 0)p)<source_posNodeDepth ts t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM t(source_posForest ts) /\ source_posAnc t=source_posOcc t` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_POS_ROW_NODE_MEMBER;SOURCE_POS_NODE_ANCESTOR;ALL_MEM];ALL_TAC] THEN
  MP_TAC(SPECL[`ts:source_pos_tree list`;`t:source_pos_tree`;`b:num`;`p:num`]SOURCE_POS_CONSTRUCTED_PARENT_POINTERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN `1<=p /\ p<b /\ MEM t(source_posKids(source_posIndexedNode(source_posAnnotateForest ts 1 0)p))`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
  SUBGOAL_THEN `MEM(source_posIndexedNode(source_posAnnotateForest ts 1 0)p)(source_posForest ts)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_POS_INDEXED_NODE_MEMBER THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `ts:source_pos_tree list`SOURCE_POS_FOREST_OCCURRENCE_LINKS) THEN ASM_MESON_TAC[LT_TRANS];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `source_posNodeFrame r env ctx(source_posIndexedNode(source_posAnnotateForest ts 1 0)p)` MP_TAC THENL
     [ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
    REWRITE_TAC[SOURCE_POS_NODE_FRAME] THEN STRIP_TAC THEN ASM_MESON_TAC[ALL_MEM];
    MATCH_MP_TAC SOURCE_POS_CHILD_DEPTH THEN ASM_REWRITE_TAC[]]);;
let source_positivity_owner_parent_frame_theorems=[
 "SOURCE_POS_ROW_NODE_MEMBER",SOURCE_POS_ROW_NODE_MEMBER;
 "SOURCE_POS_ROW_ANCESTOR_PARENT",SOURCE_POS_ROW_ANCESTOR_PARENT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY OWNER PARENT FRAME VERIFIED] %s\n%!" name)source_positivity_owner_parent_frame_theorems;;
