(* The extracted list is closed under actual child edges, and every
   non-root occurrence has a parent in that same finite forest. *)
open Con_leche;;
open Source_positivity_tree;;
open Source_positivity_node_structure;;
let SOURCE_POS_NODE_SELF = prove
 (`!t. MEM t(source_posNodes t)`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `t:source_pos_tree`(CONJUNCT1(cases "source_pos_tree"))) THEN
  REWRITE_TAC[SOURCE_POS_NODES;MEM]);;
let SOURCE_POS_FOREST_ROOT = prove
 (`!ts t. MEM t ts ==> MEM t(source_posForest ts)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM;SOURCE_POS_NODES;MEM_APPEND] THEN
  ASM_MESON_TAC[SOURCE_POS_NODE_SELF]);;
let SOURCE_POS_FOREST_CHILDREN = prove
 (`(!t p k. MEM p(source_posNodes t) /\ MEM k(source_posKids p) ==> MEM k(source_posNodes t)) /\
   (!ts p k. MEM p(source_posForest ts) /\ MEM k(source_posKids p) ==> MEM k(source_posForest ts))`,
  MATCH_MP_TAC source_pos_tree_INDUCT THEN
  REWRITE_TAC[SOURCE_POS_NODES;SOURCE_POS_KIDS;MEM;MEM_APPEND] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM SUBST_VAR_TAC) THEN RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_POS_KIDS]) THEN
  ASM_REWRITE_TAC[SOURCE_POS_KIDS] THEN
  ASM_MESON_TAC[SOURCE_POS_FOREST_ROOT]);;
let SOURCE_POS_FOREST_PARENTS = prove
 (`(!t u. MEM u(source_posNodes t) ==> u=t \/
     ?p. MEM p(source_posNodes t) /\ MEM u(source_posKids p)) /\
   (!ts u. MEM u(source_posForest ts) ==> MEM u ts \/
     ?p. MEM p(source_posForest ts) /\ MEM u(source_posKids p))`,
  MATCH_MP_TAC source_pos_tree_INDUCT THEN
  REWRITE_TAC[SOURCE_POS_NODES;SOURCE_POS_KIDS;MEM;MEM_APPEND] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_MESON_TAC[SOURCE_POS_KIDS]);;
let source_positivity_forest_members_theorems=[
 "SOURCE_POS_NODE_SELF",SOURCE_POS_NODE_SELF;
 "SOURCE_POS_FOREST_ROOT",SOURCE_POS_FOREST_ROOT;
 "SOURCE_POS_FOREST_CHILDREN",SOURCE_POS_FOREST_CHILDREN;
 "SOURCE_POS_FOREST_PARENTS",SOURCE_POS_FOREST_PARENTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY FOREST MEMBERS VERIFIED] %s\n%!" name)source_positivity_forest_members_theorems;;
