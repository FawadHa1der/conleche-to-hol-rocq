(* Every position in the finite preorder interval has an actual visit.
   Together with uniqueness this removes any default-entry premise from
   the indexed node and hole-owner interpretation. *)
open Con_leche;;
open Source_positivity_tree;;
open Source_positivity_annotation;;
open Source_positivity_annotation_range;;
let SOURCE_POS_ANNOTATE_COMPLETE = prove
 (`(!t off par i. off<=i /\ i<off+LENGTH(source_posNodes t) ==>
     ?u p. MEM(u,i,p)(source_posAnnotate t off par)) /\
   (!ts off par i. off<=i /\ i<off+LENGTH(source_posForest ts) ==>
     ?u p. MEM(u,i,p)(source_posAnnotateForest ts off par))`,
  MATCH_MP_TAC source_pos_tree_INDUCT THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC[`occ:source_nest_hole list`;`anc:source_nest_hole list`;`key:source_nest_key`;
      `grp:(kname#kexpr)list`;`kids:source_pos_tree list`] THEN DISCH_THEN(LABEL_TAC "kids_complete") THEN
    MAP_EVERY X_GEN_TAC[`off:num`;`par:num`;`i:num`] THEN
    REWRITE_TAC[SOURCE_POS_NODES;LENGTH;ADD_CLAUSES;SOURCE_POS_ANNOTATE;MEM;PAIR_EQ] THEN STRIP_TAC THEN
    ASM_CASES_TAC `i:num=off` THENL
     [MAP_EVERY EXISTS_TAC[`SourcePosNode occ anc key grp kids`;`par:num`] THEN ASM_REWRITE_TAC[];
      REMOVE_THEN "kids_complete"(MP_TAC o SPECL[`SUC off`;`off:num`;`i:num`]) THEN
      REWRITE_TAC[ADD_CLAUSES] THEN ANTS_TAC THENL [ASM_MESON_TAC[LT_LE;LE_SUC_LT];MESON_TAC[]]];
    REWRITE_TAC[SOURCE_POS_NODES;LENGTH;ADD_CLAUSES] THEN MESON_TAC[NOT_LT];
    MAP_EVERY X_GEN_TAC[`t:source_pos_tree`;`ts:source_pos_tree list`] THEN
    DISCH_THEN(CONJUNCTS_THEN2(LABEL_TAC "tree_complete")(LABEL_TAC "tail_complete")) THEN
    MAP_EVERY X_GEN_TAC[`off:num`;`par:num`;`i:num`] THEN
    REWRITE_TAC[SOURCE_POS_NODES;LENGTH_APPEND;SOURCE_POS_ANNOTATE;MEM_APPEND;ADD_ASSOC] THEN STRIP_TAC THEN
    ASM_CASES_TAC `i<off+LENGTH(source_posNodes t)` THENL
     [REMOVE_THEN "tree_complete"(MP_TAC o SPECL[`off:num`;`par:num`;`i:num`]) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
      REMOVE_THEN "tail_complete"(MP_TAC o SPECL[`off+LENGTH(source_posNodes t)`;`par:num`;`i:num`]) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[NOT_LT];MESON_TAC[]]]]);;
let SOURCE_POS_OCCURRENCE_DOMAIN = prove
 (`!ts i. (?u p. MEM(u,i,p)(source_posAnnotateForest ts 1 0)) <=>
   1<=i /\ i<1+LENGTH(source_posForest ts)`,
  MESON_TAC[SOURCE_POS_ANNOTATE_COMPLETE;SOURCE_POS_ANNOTATE_RANGE]);;
let source_positivity_occurrence_domain_theorems=[
 "SOURCE_POS_ANNOTATE_COMPLETE",SOURCE_POS_ANNOTATE_COMPLETE;
 "SOURCE_POS_OCCURRENCE_DOMAIN",SOURCE_POS_OCCURRENCE_DOMAIN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY OCCURRENCE DOMAIN VERIFIED] %s\n%!" name)source_positivity_occurrence_domain_theorems;;
