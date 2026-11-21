(* Owner lookups use the proved unique occurrence index, rather than a
   first match on an underlying tree which may occur more than once. *)
open Con_leche;;
open Source_positivity_annotation_unique;;
let SOURCE_POS_ENTRY = new_definition
 `source_posEntry(rows:(source_pos_tree#num#num)list)i =
   @entry. MEM entry rows /\ FST(SND entry)=i`;;
let SOURCE_POS_INDEXED_NODE = new_definition
 `source_posIndexedNode rows i=FST(source_posEntry rows i)`;;
let SOURCE_POS_PARENT = new_definition
 `source_posParent rows i=SND(SND(source_posEntry rows i))`;;
let SOURCE_POS_ENTRY_SELECTED = prove
 (`!rows u i p. source_posAnnUnique rows /\ MEM(u,i,p)rows ==>
   source_posEntry rows i=(u,i,p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM(source_posEntry rows i)rows /\ FST(SND(source_posEntry rows i))=i` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_POS_ENTRY] THEN CONV_TAC SELECT_CONV THEN EXISTS_TAC `(u:source_pos_tree,i:num,p:num)` THEN
    ASM_REWRITE_TAC[FST;SND];ALL_TAC] THEN
  MP_TAC(ISPEC `source_posEntry rows i`PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `v:source_pos_tree`(X_CHOOSE_THEN `tail:num#num` SUBST_ALL_TAC)) THEN
  MP_TAC(ISPEC `tail:num#num`PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `q:num` SUBST_ALL_TAC)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FST;SND]) THEN REPEAT(FIRST_X_ASSUM SUBST_VAR_TAC) THEN
  REWRITE_TAC[PAIR_EQ] THEN ASM_MESON_TAC[SOURCE_POS_ANN_UNIQUE]);;
let SOURCE_POS_OCCURRENCE_SELECTED = prove
 (`!rows u i p. source_posAnnUnique rows /\ MEM(u,i,p)rows ==>
   source_posIndexedNode rows i=u /\ source_posParent rows i=p`,
  SIMP_TAC[SOURCE_POS_INDEXED_NODE;SOURCE_POS_PARENT;SOURCE_POS_ENTRY_SELECTED;FST;SND]);;
let source_positivity_occurrence_lookup_theorems=[
 "SOURCE_POS_ENTRY_SELECTED",SOURCE_POS_ENTRY_SELECTED;
 "SOURCE_POS_OCCURRENCE_SELECTED",SOURCE_POS_OCCURRENCE_SELECTED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY OCCURRENCE LOOKUP VERIFIED] %s\n%!" name)source_positivity_occurrence_lookup_theorems;;
