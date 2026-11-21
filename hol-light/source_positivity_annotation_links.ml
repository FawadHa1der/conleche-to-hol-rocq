(* Parent and child laws for a finite occurrence segment. Each edge uses
   an explicit position, so repeated equal trees are not identified. *)
open Con_leche;;
open Source_positivity_tree;;
open Source_positivity_annotation;;
open Source_positivity_annotation_range;;
let SOURCE_POS_ANN_PARENT = new_definition
 `source_posAnnParent par off roots rows <=>
   !u i p. MEM(u,i,p)rows ==>
    (p=par /\ MEM u roots) \/
    (off<=p /\ p<i /\ ?v q. MEM(v,p,q)rows /\ MEM u(source_posKids v))`;;
let SOURCE_POS_ANN_CHILDREN = new_definition
 `source_posAnnChildren rows <=>
   !u i p k. MEM(u,i,p)rows /\ MEM k(source_posKids u) ==> ?j. MEM(k,j,i)rows`;;
let SOURCE_POS_ANN_PARENT_APPEND = prove
 (`!par off roots roots' rows rows'.
   source_posAnnParent par off roots rows /\
   source_posAnnParent par(off+LENGTH rows)roots' rows' ==>
   source_posAnnParent par off(APPEND roots roots')(APPEND rows rows')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_POS_ANN_PARENT;MEM_APPEND] THEN
  STRIP_TAC THEN MAP_EVERY X_GEN_TAC[`u:source_pos_tree`;`i:num`;`p:num`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `off<=off+LENGTH(rows:(source_pos_tree#num#num)list)` ASSUME_TAC THENL
   [REWRITE_TAC[LE_ADD];ASM_MESON_TAC[LE_TRANS]]);;
let SOURCE_POS_ANN_CHILDREN_APPEND = prove
 (`!rows rows'. source_posAnnChildren rows /\ source_posAnnChildren rows' ==>
   source_posAnnChildren(APPEND rows rows')`,
  REWRITE_TAC[SOURCE_POS_ANN_CHILDREN;MEM_APPEND] THEN MESON_TAC[]);;
let SOURCE_POS_ANN_PARENT_NODE = prove
 (`!t rows off par.
   source_posAnnParent off(SUC off)(source_posKids t)rows /\
   (!u i p. MEM(u,i,p)rows ==> SUC off<=i) ==>
   source_posAnnParent par off[t](CONS(t,off,par)rows)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_POS_ANN_PARENT;MEM;PAIR_EQ] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC[`u:source_pos_tree`;`i:num`;`p:num`] THEN
  DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `off<=SUC off` ASSUME_TAC THENL [REWRITE_TAC[LE;LE_REFL];ALL_TAC] THEN
  ASM_MESON_TAC[LE_REFL;LE_TRANS;LE_SUC_LT]);;
let SOURCE_POS_ANN_CHILDREN_NODE = prove
 (`!t rows off par. source_posAnnChildren rows /\
   (!k. MEM k(source_posKids t) ==> ?j. MEM(k,j,off)rows) ==>
   source_posAnnChildren(CONS(t,off,par)rows)`,
  REWRITE_TAC[SOURCE_POS_ANN_CHILDREN;MEM;PAIR_EQ] THEN MESON_TAC[]);;
let source_positivity_annotation_links_theorems=[
 "SOURCE_POS_ANN_PARENT_APPEND",SOURCE_POS_ANN_PARENT_APPEND;
 "SOURCE_POS_ANN_CHILDREN_APPEND",SOURCE_POS_ANN_CHILDREN_APPEND;
 "SOURCE_POS_ANN_PARENT_NODE",SOURCE_POS_ANN_PARENT_NODE;
 "SOURCE_POS_ANN_CHILDREN_NODE",SOURCE_POS_ANN_CHILDREN_NODE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY ANNOTATION LINKS VERIFIED] %s\n%!" name)source_positivity_annotation_links_theorems;;
