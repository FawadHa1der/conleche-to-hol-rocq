(* Sorted multiplicity-preserving outputs are unique for a total key order. *)
open Con_leche;;
open Source_prepare_front;;
open Source_sort_merge;;
let SOURCE_SAME_COUNTS = new_definition
 `source_sameCounts(xs:A list)ys <=> !d. source_declCount d xs=source_declCount d ys`;;
let SOURCE_SAME_COUNTS_MEM = prove
 (`!xs ys (d:A). source_sameCounts xs ys ==> (MEM d xs <=> MEM d ys)`,
  REWRITE_TAC[SOURCE_SAME_COUNTS;SOURCE_DECL_COUNT_MEM] THEN MESON_TAC[]);;
let SOURCE_SAME_COUNTS_EMPTY = prove
 (`!xs:A list. source_sameCounts [] xs <=> xs=[]`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_SAME_COUNTS;SOURCE_DECL_COUNT;distinctness "list"] THEN
  DISCH_THEN(MP_TAC o SPEC `h:A`) THEN REWRITE_TAC[NOT_SUC]);;
let SOURCE_SAME_COUNTS_CONS = prove
 (`!h xs ys:A list. source_sameCounts(CONS h xs)(CONS h ys) <=> source_sameCounts xs ys`,
  REWRITE_TAC[SOURCE_SAME_COUNTS;SOURCE_DECL_COUNT] THEN REPEAT GEN_TAC THEN EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `d:A` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `d:A`) THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[SUC_INJ]);;
let SOURCE_SORTED_HEAD = prove
 (`!R:A->A->bool x xs y. (!a. R a a) /\ source_sorted R(CONS x xs) /\ MEM y(CONS x xs) ==> R x y`,
  REWRITE_TAC[SOURCE_SORTED;MEM;GSYM ALL_MEM] THEN MESON_TAC[]);;
let SOURCE_SORTED_UNIQUE = prove
 (`!xs:A list ys R. (!a. R a a) /\ (!a b. R a b /\ R b a ==> a=b) /\
   source_sameCounts xs ys /\ source_sorted R xs /\ source_sorted R ys ==> xs=ys`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN MESON_TAC[SOURCE_SAME_COUNTS_EMPTY];
    LIST_INDUCT_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(SPECL[`CONS(h:A)t`;`[]:A list`;`h:A`]SOURCE_SAME_COUNTS_MEM) THEN ASM_REWRITE_TAC[MEM];
      GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `(h:A)=h'` SUBST_ALL_TAC THENL
       [SUBGOAL_THEN `MEM(h':A)(CONS h t) /\ MEM(h:A)(CONS h' t')` STRIP_ASSUME_TAC THENL
         [ASM_MESON_TAC[SOURCE_SAME_COUNTS_MEM;MEM];
          ASM_MESON_TAC[SOURCE_SORTED_HEAD]];
        REWRITE_TAC[injectivity "list"] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `R:A->A->bool` THEN
        ASM_MESON_TAC[SOURCE_SAME_COUNTS_CONS;SOURCE_SORTED]]]]);;
let source_sort_unique_theorems = [
 "SOURCE_SAME_COUNTS_MEM",SOURCE_SAME_COUNTS_MEM;
 "SOURCE_SAME_COUNTS_EMPTY",SOURCE_SAME_COUNTS_EMPTY;
 "SOURCE_SAME_COUNTS_CONS",SOURCE_SAME_COUNTS_CONS;
 "SOURCE_SORTED_HEAD",SOURCE_SORTED_HEAD;
 "SOURCE_SORTED_UNIQUE",SOURCE_SORTED_UNIQUE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SORT UNIQUE VERIFIED] %s\n%!" name)source_sort_unique_theorems;;
