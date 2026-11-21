(* Explicit occurrence positions stay inside their finite preorder
   segment. These bounds separate equal subtrees at distinct visits. *)
open Con_leche;;
open Source_positivity_tree;;
open Source_positivity_annotation;;
let SOURCE_POS_RANGE_LEFT = prove
 (`!off a b i. off<=i /\ i<off+a ==> off<=i /\ i<off+(a+b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `off+a` THEN ASM_REWRITE_TAC[ADD_ASSOC;LE_ADD]);;
let SOURCE_POS_RANGE_RIGHT = prove
 (`!off a b i. off+a<=i /\ i<(off+a)+b ==> off<=i /\ i<off+(a+b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ADD_ASSOC] THEN ASM_MESON_TAC[LE_ADD;LE_TRANS]);;
let SOURCE_POS_RANGE_CHILD = prove
 (`!off n i. SUC off<=i /\ i<SUC off+n ==> off<=i /\ i<off+SUC n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES]) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `SUC off` THEN
  ASM_REWRITE_TAC[LE;LE_REFL]);;
let SOURCE_POS_ANNOTATE_RANGE = prove
 (`(!t off par u i p. MEM(u,i,p)(source_posAnnotate t off par) ==>
     off<=i /\ i<off+LENGTH(source_posNodes t)) /\
   (!ts off par u i p. MEM(u,i,p)(source_posAnnotateForest ts off par) ==>
     off<=i /\ i<off+LENGTH(source_posForest ts))`,
  MATCH_MP_TAC source_pos_tree_INDUCT THEN
  REWRITE_TAC[SOURCE_POS_ANNOTATE;SOURCE_POS_NODES;MEM;MEM_APPEND;PAIR_EQ;LENGTH;LENGTH_APPEND] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM SUBST_VAR_TAC) THEN ASM_REWRITE_TAC[LE_REFL;LT_ADD;LT_0] THEN
  ASM_MESON_TAC[SOURCE_POS_RANGE_LEFT;SOURCE_POS_RANGE_RIGHT;SOURCE_POS_RANGE_CHILD]);;
let source_positivity_annotation_range_theorems=[
 "SOURCE_POS_RANGE_LEFT",SOURCE_POS_RANGE_LEFT;
 "SOURCE_POS_RANGE_RIGHT",SOURCE_POS_RANGE_RIGHT;
 "SOURCE_POS_RANGE_CHILD",SOURCE_POS_RANGE_CHILD;
 "SOURCE_POS_ANNOTATE_RANGE",SOURCE_POS_ANNOTATE_RANGE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY ANNOTATION RANGE VERIFIED] %s\n%!" name)source_positivity_annotation_range_theorems;;
