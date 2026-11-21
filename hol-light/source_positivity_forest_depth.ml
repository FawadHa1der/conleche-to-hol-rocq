(* A concrete finite depth assignment for the extracted nodes. Every
   actual child has strictly larger assigned depth, including cached
   subforests, whose occurrence and frame stacks are kept separately. *)
open Con_leche;;
open Source_positivity_tree;;
open Source_positivity_node_structure;;
open Source_positivity_forest_members;;
let SOURCE_POS_DESCENDANT_HEIGHT = prove
 (`(!t u. MEM u(source_posNodes t) ==> source_posHeight u<=source_posHeight t) /\
   (!ts u. MEM u(source_posForest ts) ==> source_posHeight u<=source_posForestHeight ts)`,
  MATCH_MP_TAC source_pos_tree_INDUCT THEN
  REWRITE_TAC[SOURCE_POS_NODES;SOURCE_POS_HEIGHT;MEM;MEM_APPEND] THEN
  REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN REPEAT(FIRST_X_ASSUM SUBST_VAR_TAC) THEN
  ASM_REWRITE_TAC[SOURCE_POS_HEIGHT;LE_REFL] THEN REWRITE_TAC[MAX] THEN
  TRY COND_CASES_TAC THEN ASM_MESON_TAC[LT_SUC_LE;LE_REFL;LE_TRANS;NOT_LE;LT_IMP_LE]);;
let SOURCE_POS_HEIGHT_POSITIVE = prove
 (`!t. 0<source_posHeight t`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `t:source_pos_tree`(CONJUNCT1(cases "source_pos_tree"))) THEN
  REWRITE_TAC[SOURCE_POS_HEIGHT;LT_0]);;
let SOURCE_POS_NODE_DEPTH = new_definition
 `source_posNodeDepth ts t=SUC(source_posForestHeight ts-source_posHeight t)`;;
let SOURCE_POS_REVERSE_HEIGHT = prove
 (`!a b D. a<b /\ b<=D ==> D-b<D-a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `D-a+a=D /\ D-b+b=D` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUB_ADD;LT_IMP_LE;LE_TRANS];ALL_TAC] THEN
  GEN_REWRITE_TAC I [GSYM(SPECL[`D-b`;`D-a`;`b:num`]LT_ADD_RCANCEL)] THEN
  ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV[GSYM(ASSUME `D-a+a=D`)] THEN
  ASM_REWRITE_TAC[LT_ADD_LCANCEL]);;
let SOURCE_POS_DEPTH_BOUND = prove
 (`!ts t. MEM t(source_posForest ts) ==>
   0<source_posNodeDepth ts t /\ source_posNodeDepth ts t<SUC(source_posForestHeight ts)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_POS_NODE_DEPTH] THEN
  MP_TAC(SPECL[`ts:source_pos_tree list`;`t:source_pos_tree`](CONJUNCT2 SOURCE_POS_DESCENDANT_HEIGHT)) THEN
  MP_TAC(SPEC `t:source_pos_tree`SOURCE_POS_HEIGHT_POSITIVE) THEN ASM_REWRITE_TAC[LT_0;LT_SUC] THEN
  MESON_TAC[SOURCE_POS_REVERSE_HEIGHT;SUB_0]);;
let SOURCE_POS_CHILD_DEPTH = prove
 (`!ts t k. MEM t(source_posForest ts) /\ MEM k(source_posKids t) ==>
   source_posNodeDepth ts t<source_posNodeDepth ts k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_POS_NODE_DEPTH] THEN
  MP_TAC(SPECL[`ts:source_pos_tree list`;`t:source_pos_tree`](CONJUNCT2 SOURCE_POS_DESCENDANT_HEIGHT)) THEN
  MP_TAC(SPECL[`t:source_pos_tree`;`k:source_pos_tree`]SOURCE_POS_CHILD_HEIGHT) THEN
  ASM_REWRITE_TAC[LT_SUC] THEN MESON_TAC[SOURCE_POS_REVERSE_HEIGHT]);;
let source_positivity_forest_depth_theorems=[
 "SOURCE_POS_DESCENDANT_HEIGHT",SOURCE_POS_DESCENDANT_HEIGHT;
 "SOURCE_POS_HEIGHT_POSITIVE",SOURCE_POS_HEIGHT_POSITIVE;
 "SOURCE_POS_REVERSE_HEIGHT",SOURCE_POS_REVERSE_HEIGHT;
 "SOURCE_POS_DEPTH_BOUND",SOURCE_POS_DEPTH_BOUND;
 "SOURCE_POS_CHILD_DEPTH",SOURCE_POS_CHILD_DEPTH];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY FOREST DEPTH VERIFIED] %s\n%!" name)source_positivity_forest_depth_theorems;;
