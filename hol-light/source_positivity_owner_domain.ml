(* Parent and owner functions remain inside the actual finite node list.
   The interval premises are discharged by the constructed annotation,
   including the distinguished block root at position zero. *)
open Con_leche;;
open Source_positivity_tree;;
open Source_positivity_annotation;;
open Source_positivity_annotation_unique;;
open Source_positivity_occurrence_lookup;;
open Source_positivity_occurrence_edges;;
open Source_positivity_occurrence_domain;;
open Source_positivity_hole_owner;;
let SOURCE_POS_INDEXED_NODE_MEMBER = prove
 (`!ts b. 1<=b /\ b<1+LENGTH(source_posForest ts) ==>
   MEM(source_posIndexedNode(source_posAnnotateForest ts 1 0)b)(source_posForest ts)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`ts:source_pos_tree list`;`b:num`]SOURCE_POS_OCCURRENCE_DOMAIN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:source_pos_tree`(X_CHOOSE_THEN `p:num` ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_posIndexedNode(source_posAnnotateForest ts 1 0)b=u` SUBST1_TAC THENL
   [ASM_MESON_TAC[SOURCE_POS_ANNOTATE_UNIQUE;SOURCE_POS_OCCURRENCE_SELECTED];ALL_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV[GSYM(SPECL[`ts:source_pos_tree list`;`1`;`0`](CONJUNCT2 SOURCE_POS_ANNOTATE_NODES))] THEN
  REWRITE_TAC[MEM_MAP] THEN EXISTS_TAC `(u:source_pos_tree,b:num,p:num)` THEN ASM_REWRITE_TAC[FST]);;
let SOURCE_POS_CONSTRUCTED_PARENT_BOUND = prove
 (`!ts b. b<1+LENGTH(source_posForest ts) ==>
   source_posOwnerParent(source_posAnnotateForest ts 1 0)b<=b`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `b=0` THEN ASM_REWRITE_TAC[SOURCE_POS_OWNER_PARENT;LE_REFL] THEN
  SUBGOAL_THEN `1<=b` ASSUME_TAC THENL [ASM_MESON_TAC[LE_1];ALL_TAC] THEN
  MP_TAC(SPECL[`ts:source_pos_tree list`;`b:num`]SOURCE_POS_OCCURRENCE_DOMAIN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:source_pos_tree`(X_CHOOSE_THEN `p:num` ASSUME_TAC)) THEN
  MP_TAC(SPECL[`ts:source_pos_tree list`;`u:source_pos_tree`;`b:num`;`p:num`]SOURCE_POS_CONSTRUCTED_PARENT_POINTERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LE_0;LT_IMP_LE]);;
let SOURCE_POS_CONSTRUCTED_OWNER_BOUND = prove
 (`!ts b i. b<1+LENGTH(source_posForest ts) ==>
   source_posOwner(source_posAnnotateForest ts 1 0)b i<=b /\
   source_posOwner(source_posAnnotateForest ts 1 0)b i<1+LENGTH(source_posForest ts)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_posOwner(source_posAnnotateForest ts 1 0)b i<=b` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_POS_OWNER_BOUND THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC SOURCE_POS_CONSTRUCTED_PARENT_BOUND THEN ASM_MESON_TAC[LET_TRANS];
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LET_TRANS]]);;
let source_positivity_owner_domain_theorems=[
 "SOURCE_POS_INDEXED_NODE_MEMBER",SOURCE_POS_INDEXED_NODE_MEMBER;
 "SOURCE_POS_CONSTRUCTED_PARENT_BOUND",SOURCE_POS_CONSTRUCTED_PARENT_BOUND;
 "SOURCE_POS_CONSTRUCTED_OWNER_BOUND",SOURCE_POS_CONSTRUCTED_OWNER_BOUND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY OWNER DOMAIN VERIFIED] %s\n%!" name)source_positivity_owner_domain_theorems;;
