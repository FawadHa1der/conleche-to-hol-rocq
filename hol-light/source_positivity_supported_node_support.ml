(* Actual accepted forest support provides resolved selected arguments
   and ancestor images for every indexed nonroot occurrence. *)
open Con_leche;;
open Source_positivity_certified_support;;
open Source_positivity_forest_resolution;;
open Source_positivity_resolution_inputs;;
open Source_positivity_owner_domain;;
let SOURCE_POS_SUPPORTED_NODE_SUPPORT = prove
 (`!env ctx roots rows b node.
   source_posForestSupport env ctx roots /\
   rows=source_posAnnotateForest roots 1 0 /\ 1<=b /\ b<1+LENGTH(source_posForest roots) /\
   node=source_posIndexedNode rows b ==>
   ALL(source_constsResolve env)(source_keyArgs(source_posKey node)) /\
   ALL(\h. source_resolved env(source_keyName(source_holeKey h)) /\
    ALL(source_constsResolve env)(source_keyArgs(source_holeKey h)))(source_posAnc node)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM(node:source_pos_tree)(source_posForest roots)` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `node=source_posIndexedNode rows b`;ASSUME `rows=source_posAnnotateForest roots 1 0`] THEN
    MATCH_MP_TAC SOURCE_POS_INDEXED_NODE_MEMBER THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(ASSUME `source_posForestSupport env ctx roots`) THEN
  REWRITE_TAC[SOURCE_POS_FOREST_SUPPORT] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(MATCH_MP(SPEC `node:source_pos_tree`(REWRITE_RULE[GSYM ALL_MEM]
     (ASSUME `ALL(source_posKeyResolved env)(source_posForest roots)`)))
     (ASSUME `MEM(node:source_pos_tree)(source_posForest roots)`)) THEN
    REWRITE_TAC[SOURCE_POS_KEY_RESOLVED] THEN MESON_TAC[];
    MP_TAC(MATCH_MP(BETA_RULE(SPEC `node:source_pos_tree`(GEN_REWRITE_RULE I [GSYM ALL_MEM]
     (ASSUME `ALL(\t. ALL(\h. source_resolved env(source_keyName(source_holeKey h)) /\
      ALL(source_constsResolve env)(source_keyArgs(source_holeKey h)))(source_posAnc t))(source_posForest roots)`))))
     (ASSUME `MEM(node:source_pos_tree)(source_posForest roots)`)) THEN DISCH_THEN ACCEPT_TAC]);;
let source_positivity_supported_node_support_theorems=[
 "SOURCE_POS_SUPPORTED_NODE_SUPPORT",SOURCE_POS_SUPPORTED_NODE_SUPPORT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY SUPPORTED NODE SUPPORT VERIFIED] %s\n%!" name)source_positivity_supported_node_support_theorems;;
