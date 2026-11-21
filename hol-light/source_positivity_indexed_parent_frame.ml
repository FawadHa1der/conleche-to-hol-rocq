(* The actual indexed parent extends exactly the stack in which a
   non-root hole is interpreted, and has strictly smaller depth. *)
open Con_leche;;
open Source_positivity_tree;;
open Source_positivity_annotation;;
open Source_positivity_occurrence_lookup;;
open Source_positivity_occurrence_domain;;
open Source_positivity_occurrence_edges;;
open Source_positivity_hole_owner;;
open Source_positivity_forest_depth;;
open Source_positivity_owner_parent_frame;;
let SOURCE_POS_EXTENDED_STACK = new_definition
 `source_posExtendedStack ctx t=source_posGroupStack ctx(source_posAnc t)
   (source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))(source_posGroup t)`;;
let SOURCE_POS_INDEXED_PARENT_FRAME = prove
 (`!ts r env ctx rows b i.
   rows=source_posAnnotateForest ts 1 0 /\
   ALL(\t. source_posOcc t=[])ts /\ ALL(source_posNodeFrame r env ctx)(source_posForest ts) /\
   1<=b /\ b<1+LENGTH(source_posForest ts) /\ i<LENGTH(source_posAnc(source_posIndexedNode rows b)) ==>
   1<=source_posOwnerParent rows b /\ source_posOwnerParent rows b<b /\
   source_posOwnerParent rows b<1+LENGTH(source_posForest ts) /\
   source_posAnc(source_posIndexedNode rows b)=source_posExtendedStack ctx(source_posIndexedNode rows(source_posOwnerParent rows b)) /\
   source_posNodeDepth ts(source_posIndexedNode rows(source_posOwnerParent rows b))<source_posNodeDepth ts(source_posIndexedNode rows b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?t p. MEM(t,b,p)(source_posAnnotateForest ts 1 0)`
   (X_CHOOSE_THEN `t:source_pos_tree`(X_CHOOSE_THEN `p:num` ASSUME_TAC)) THENL
   [ASM_REWRITE_TAC[SOURCE_POS_OCCURRENCE_DOMAIN];ALL_TAC] THEN
  SUBGOAL_THEN `source_posIndexedNode rows b=t /\ source_posOwnerParent rows b=p` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `~(b=0)` ASSUME_TAC THENL [ASM_MESON_TAC[LE_1];ALL_TAC] THEN
    ASM_REWRITE_TAC[SOURCE_POS_OWNER_PARENT] THEN ASM_MESON_TAC[SOURCE_POS_CONSTRUCTED_PARENT_POINTERS];ALL_TAC] THEN
  MP_TAC(SPECL[`ts:source_pos_tree list`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
    `t:source_pos_tree`;`b:num`;`p:num`]SOURCE_POS_ROW_ANCESTOR_PARENT) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LENGTH;LT];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_POS_EXTENDED_STACK] THEN ASM_MESON_TAC[LT_TRANS]);;
let source_positivity_indexed_parent_frame_theorems=["SOURCE_POS_INDEXED_PARENT_FRAME",SOURCE_POS_INDEXED_PARENT_FRAME];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY INDEXED PARENT FRAME VERIFIED] %s\n%!" name)source_positivity_indexed_parent_frame_theorems;;
