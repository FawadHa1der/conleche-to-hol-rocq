(* Actual forest ancestors retain the original parameter range, including
   the cache branch that resets the ancestor stack. *)
open Con_leche;;
open Source_positivity_stack_induction;;
open Source_positivity_node_frames;;
open Source_positivity_tree;;
open Source_nested_range;;
open Source_restored_range;;
open Source_nested_image_closure;;
let SOURCE_POS_FOREST_STACK_RANGE = prove
 (`!r env ctx roots.
   ALL(\t. source_posOcc t=[])roots /\ ALL(source_posNodeFrame r env ctx)(source_posForest roots) ==>
   ALL(\t. source_nestStackRange ctx(source_posAnc t))(source_posForest roots)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`roots:source_pos_tree list`;
   `source_nestStackRange ctx`]SOURCE_POS_ROOT_STACK_INDUCTION) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [REWRITE_TAC[SOURCE_NEST_STACK_RANGE];
      X_GEN_TAC `t:source_pos_tree` THEN STRIP_TAC THEN
      REWRITE_TAC[SOURCE_POS_GROUP_STACK] THEN MATCH_MP_TAC SOURCE_NEST_FRAME_STACK_RANGE THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
       MP_TAC(MATCH_MP(SPEC `t:source_pos_tree`(REWRITE_RULE[GSYM ALL_MEM]
        (ASSUME `ALL(source_posNodeFrame r env ctx)(source_posForest roots)`)))(ASSUME `MEM t(source_posForest roots)`)) THEN
       REWRITE_TAC[SOURCE_POS_NODE_FRAME] THEN
       DISCH_THEN(fun th->MP_TAC(List.nth(CONJUNCTS th)3)) THEN
       REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]]];
    DISCH_THEN ACCEPT_TAC]);;
let SOURCE_POS_FOREST_STACK_CLOSED = prove
 (`!r env ctx roots.
   ALL(\t. source_posOcc t=[])roots /\ ALL(source_posNodeFrame r env ctx)(source_posForest roots) ==>
   ALL(\t. source_nestStackClosed(source_posAnc t))(source_posForest roots)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`roots:source_pos_tree list`;
   `source_nestStackClosed`]SOURCE_POS_ROOT_STACK_INDUCTION) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [REWRITE_TAC[SOURCE_NEST_STACK_CLOSED;ALL];
      X_GEN_TAC `t:source_pos_tree` THEN STRIP_TAC THEN
      REWRITE_TAC[SOURCE_POS_GROUP_STACK] THEN MATCH_MP_TAC SOURCE_NEST_FRAME_STACK_CLOSED THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
       MP_TAC(MATCH_MP(SPEC `t:source_pos_tree`(REWRITE_RULE[GSYM ALL_MEM]
        (ASSUME `ALL(source_posNodeFrame r env ctx)(source_posForest roots)`)))(ASSUME `MEM t(source_posForest roots)`)) THEN
       REWRITE_TAC[SOURCE_POS_NODE_FRAME] THEN
       DISCH_THEN(fun th->MP_TAC(List.nth(CONJUNCTS th)3)) THEN
       REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]]];
    DISCH_THEN ACCEPT_TAC]);;
let source_positivity_forest_stack_range_theorems=["SOURCE_POS_FOREST_STACK_RANGE",SOURCE_POS_FOREST_STACK_RANGE;
 "SOURCE_POS_FOREST_STACK_CLOSED",SOURCE_POS_FOREST_STACK_CLOSED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY FOREST STACK RANGE VERIFIED] %s\n%!" name)source_positivity_forest_stack_range_theorems;;
