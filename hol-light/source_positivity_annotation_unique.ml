(* Distinct preorder positions identify distinct visits, even when the
   underlying trees are equal. This supplies a functional owner lookup. *)
open Con_leche;;
open Source_positivity_tree;;
open Source_positivity_annotation;;
open Source_positivity_annotation_range;;
let SOURCE_POS_ANN_UNIQUE = new_definition
 `source_posAnnUnique(rows:(source_pos_tree#num#num)list) <=>
   !u v i p q. MEM(u,i,p)rows /\ MEM(v,i,q)rows ==> u=v /\ p=q`;;
let SOURCE_POS_ANN_UNIQUE_APPEND = prove
 (`!xs ys. source_posAnnUnique xs /\ source_posAnnUnique ys /\
   (!u v i p q. ~(MEM(u,i,p)xs /\ MEM(v,i,q)ys)) ==>
   source_posAnnUnique(APPEND xs ys)`,
  REWRITE_TAC[SOURCE_POS_ANN_UNIQUE;MEM_APPEND] THEN MESON_TAC[]);;
let SOURCE_POS_ANN_UNIQUE_NODE = prove
 (`!t off par rows. source_posAnnUnique rows /\ (!u p. ~MEM(u,off,p)rows) ==>
   source_posAnnUnique(CONS(t,off,par)rows)`,
  REWRITE_TAC[SOURCE_POS_ANN_UNIQUE;MEM;PAIR_EQ] THEN MESON_TAC[]);;
let SOURCE_POS_ANNOTATE_UNIQUE = prove
 (`(!t off par. source_posAnnUnique(source_posAnnotate t off par)) /\
   (!ts off par. source_posAnnUnique(source_posAnnotateForest ts off par))`,
  MATCH_MP_TAC source_pos_tree_INDUCT THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC[`occ:source_nest_hole list`;`anc:source_nest_hole list`;`key:source_nest_key`;
      `grp:(kname#kexpr)list`;`kids:source_pos_tree list`] THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC[`off:num`;`par:num`] THEN REWRITE_TAC[SOURCE_POS_ANNOTATE] THEN
    MATCH_MP_TAC SOURCE_POS_ANN_UNIQUE_NODE THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC[`u:source_pos_tree`;`p:num`] THEN DISCH_TAC THEN
    MP_TAC(SPECL[`kids:source_pos_tree list`;`SUC off`;`off:num`;`u:source_pos_tree`;`off:num`;`p:num`]
      (CONJUNCT2 SOURCE_POS_ANNOTATE_RANGE)) THEN ASM_REWRITE_TAC[LE_SUC_LT;LT_REFL];
    REWRITE_TAC[SOURCE_POS_ANNOTATE;SOURCE_POS_ANN_UNIQUE;MEM];
    MAP_EVERY X_GEN_TAC[`t:source_pos_tree`;`ts:source_pos_tree list`] THEN STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC[`off:num`;`par:num`] THEN REWRITE_TAC[SOURCE_POS_ANNOTATE] THEN
    MATCH_MP_TAC SOURCE_POS_ANN_UNIQUE_APPEND THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC[`u:source_pos_tree`;`v:source_pos_tree`;`i:num`;`p:num`;`q:num`] THEN STRIP_TAC THEN
    MP_TAC(SPECL[`t:source_pos_tree`;`off:num`;`par:num`;`u:source_pos_tree`;`i:num`;`p:num`]
      (CONJUNCT1 SOURCE_POS_ANNOTATE_RANGE)) THEN
    MP_TAC(SPECL[`ts:source_pos_tree list`;`off+LENGTH(source_posNodes t)`;`par:num`;`v:source_pos_tree`;`i:num`;`q:num`]
      (CONJUNCT2 SOURCE_POS_ANNOTATE_RANGE)) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[NOT_LT]]);;
let source_positivity_annotation_unique_theorems=[
 "SOURCE_POS_ANN_UNIQUE_APPEND",SOURCE_POS_ANN_UNIQUE_APPEND;
 "SOURCE_POS_ANN_UNIQUE_NODE",SOURCE_POS_ANN_UNIQUE_NODE;
 "SOURCE_POS_ANNOTATE_UNIQUE",SOURCE_POS_ANNOTATE_UNIQUE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY ANNOTATION UNIQUE VERIFIED] %s\n%!" name)source_positivity_annotation_unique_theorems;;
