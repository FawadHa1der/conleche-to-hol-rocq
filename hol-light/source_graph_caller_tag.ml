(* The disjoint graph tag is recovered from the actual caller point. This
   retains caller-sensitive predecessors when several class tags share
   the same semantic datum and parameter vector. *)
open Con_leche;;
open Source_union_rec;;
let SOURCE_GRAPH_CALLER_TAG = new_definition
 `source_graphCallerTag S u = @c. ?idx y. u=c_unionTagged(st_core S)c idx y`;;
let SOURCE_GRAPH_CALLER_TAG_TAGGED = prove
 (`!S c idx y. SetTheory S ==>
   source_graphCallerTag S(c_unionTagged(st_core S)c idx y)=c`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_GRAPH_CALLER_TAG] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `other:num` THEN BETA_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `idx':V`(X_CHOOSE_THEN `y':V` ASSUME_TAC)) THEN
    ASM_MESON_TAC[SOURCE_UNION_TAGGED_INJ;GSYM SET_THEORY];
    DISCH_THEN SUBST1_TAC THEN MAP_EVERY EXISTS_TAC[`idx:V`;`y:V`] THEN REFL_TAC]);;
let source_graph_caller_tag_theorems=["SOURCE_GRAPH_CALLER_TAG_TAGGED",SOURCE_GRAPH_CALLER_TAG_TAGGED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GRAPH CALLER TAG VERIFIED] %s\n%!" name)source_graph_caller_tag_theorems;;
