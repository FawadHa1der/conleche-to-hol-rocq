(* Preorder occurrences carry an explicit position and parent position.
   Equal trees visited twice remain separate occurrences. Position zero
   is reserved for the block; a root forest starts at position one. *)
open Con_leche;;
open Source_positivity_tree;;
let SOURCE_POS_ANNOTATE = new_recursive_definition source_pos_tree_RECURSION
 `(!occ anc key grp kids off par.
    source_posAnnotate(SourcePosNode occ anc key grp kids)off par=
     CONS(SourcePosNode occ anc key grp kids,off,par)(source_posAnnotateForest kids(SUC off)off)) /\
  (!off par. source_posAnnotateForest[]off par=[]) /\
  (!t ts off par. source_posAnnotateForest(CONS t ts)off par=
    APPEND(source_posAnnotate t off par)(source_posAnnotateForest ts(off+LENGTH(source_posNodes t))par))`;;
let SOURCE_POS_ANNOTATE_NODES = prove
 (`(!t off par. MAP FST(source_posAnnotate t off par)=source_posNodes t) /\
   (!ts off par. MAP FST(source_posAnnotateForest ts off par)=source_posForest ts)`,
  MATCH_MP_TAC source_pos_tree_INDUCT THEN REWRITE_TAC[SOURCE_POS_ANNOTATE;MAP;MAP_APPEND;FST;SOURCE_POS_NODES] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;
let SOURCE_POS_ANNOTATE_LENGTH = prove
 (`(!t off par. LENGTH(source_posAnnotate t off par)=LENGTH(source_posNodes t)) /\
   (!ts off par. LENGTH(source_posAnnotateForest ts off par)=LENGTH(source_posForest ts))`,
  MESON_TAC[SOURCE_POS_ANNOTATE_NODES;LENGTH_MAP]);;
let SOURCE_POS_ANNOTATE_ROOT = prove
 (`!ts off par u. MEM u ts ==> ?i. MEM(u,i,par)(source_posAnnotateForest ts off par)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[MEM];ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "root_induction") THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[MEM;SOURCE_POS_ANNOTATE;MEM_APPEND] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THENL
   [EXISTS_TAC `off:num` THEN STRUCT_CASES_TAC(ISPEC `h:source_pos_tree`(CONJUNCT1(cases "source_pos_tree"))) THEN
    REWRITE_TAC[SOURCE_POS_ANNOTATE;MEM];
    REMOVE_THEN "root_induction"(MP_TAC o SPECL[`off+LENGTH(source_posNodes h)`;`par:num`;`u:source_pos_tree`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `i:num`) THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]]);;
let source_positivity_annotation_theorems=[
 "SOURCE_POS_ANNOTATE_NODES",SOURCE_POS_ANNOTATE_NODES;
 "SOURCE_POS_ANNOTATE_LENGTH",SOURCE_POS_ANNOTATE_LENGTH;
 "SOURCE_POS_ANNOTATE_ROOT",SOURCE_POS_ANNOTATE_ROOT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY ANNOTATION VERIFIED] %s\n%!" name)source_positivity_annotation_theorems;;
