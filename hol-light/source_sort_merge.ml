(* Total merge implementation and exact multiplicity preservation. *)
open Con_leche;;
open Source_prepare_front;;
let SOURCE_SORTED = new_recursive_definition list_RECURSION
 `(source_sorted R [] <=> T) /\
  (!h t. source_sorted R(CONS h t) <=> ALL(R h)t /\ source_sorted R t)`;;
let SOURCE_MERGE_FUEL = new_recursive_definition num_RECURSION
 `(!R xs ys. source_mergeFuel 0 R xs ys=APPEND xs ys) /\
  (!n R xs ys. source_mergeFuel(SUC n)R xs ys=match xs with [] -> ys | CONS h t ->
   match ys with [] -> xs | CONS k u -> if R h k then CONS h(source_mergeFuel n R t ys)
   else CONS k(source_mergeFuel n R xs u))`;;
let SOURCE_MERGE = new_definition
 `source_merge R xs ys=source_mergeFuel(LENGTH xs+LENGTH ys)R xs ys`;;
let SOURCE_MERGE_COUNT = prove
 (`!n R xs ys (d:A). source_declCount d(source_mergeFuel n R xs ys)=source_declCount d xs+source_declCount d ys`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_MERGE_FUEL;SOURCE_DECL_COUNT_APPEND];
    GEN_TAC THEN LIST_INDUCT_TAC THENL
     [ASM_REWRITE_TAC[SOURCE_MERGE_FUEL;SOURCE_DECL_COUNT;ADD_CLAUSES];
      LIST_INDUCT_TAC THENL
       [ASM_REWRITE_TAC[SOURCE_MERGE_FUEL;SOURCE_DECL_COUNT;ADD_CLAUSES];
        GEN_TAC THEN REWRITE_TAC[SOURCE_MERGE_FUEL] THEN COND_CASES_TAC THEN
        ASM_REWRITE_TAC[SOURCE_DECL_COUNT] THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN ASM_MESON_TAC[]]]]);;
let SOURCE_MERGE_ALL = prove
 (`!n R xs ys P. ALL P xs /\ ALL P ys ==> ALL P(source_mergeFuel n R xs ys)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_MERGE_FUEL;ALL_APPEND];
    GEN_TAC THEN LIST_INDUCT_TAC THENL
     [REWRITE_TAC[SOURCE_MERGE_FUEL;ALL] THEN MESON_TAC[];
      LIST_INDUCT_TAC THENL
       [REWRITE_TAC[SOURCE_MERGE_FUEL;ALL] THEN MESON_TAC[];
        REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_MERGE_FUEL;ALL] THEN STRIP_TAC THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[ALL] THEN ASM_MESON_TAC[ALL]]]]);;
let SOURCE_ALL_TRANS = prove
 (`!R:A->A->bool x y xs. (!a b c. R a b /\ R b c ==> R a c) /\ R x y /\ ALL(R y)xs ==> ALL(R x)xs`,
  REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]);;
let SOURCE_MERGE_SORTED = prove
 (`!n (R:A->A->bool) xs ys. (!a b c. R a b /\ R b c ==> R a c) /\ (!a b. R a b \/ R b a) /\
   source_sorted R xs /\ source_sorted R ys /\ LENGTH xs+LENGTH ys<=n ==>
   source_sorted R(source_mergeFuel n R xs ys)`,
  INDUCT_TAC THENL
   [GEN_TAC THEN LIST_INDUCT_TAC THENL
     [SIMP_TAC[SOURCE_MERGE_FUEL;APPEND];
      REWRITE_TAC[LENGTH;ADD_CLAUSES;LE;NOT_SUC]];
    GEN_TAC THEN LIST_INDUCT_TAC THENL
     [SIMP_TAC[SOURCE_MERGE_FUEL];
      LIST_INDUCT_TAC THENL
       [SIMP_TAC[SOURCE_MERGE_FUEL];
        REWRITE_TAC[SOURCE_MERGE_FUEL;SOURCE_SORTED;LENGTH;ADD_CLAUSES;LE_SUC] THEN
        STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_SORTED] THEN CONJ_TAC THENL
         [MATCH_MP_TAC SOURCE_MERGE_ALL THEN ASM_REWRITE_TAC[ALL] THEN
          MATCH_MP_TAC SOURCE_ALL_TRANS THEN EXISTS_TAC `h':A` THEN ASM_REWRITE_TAC[];
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[SOURCE_SORTED;LENGTH;ADD_CLAUSES];
          MATCH_MP_TAC SOURCE_MERGE_ALL THEN ASM_REWRITE_TAC[ALL] THEN CONJ_TAC THENL
           [ASM_MESON_TAC[];MATCH_MP_TAC SOURCE_ALL_TRANS THEN EXISTS_TAC `h:A` THEN ASM_MESON_TAC[]];
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[SOURCE_SORTED;LENGTH;ADD_CLAUSES]]]]]);;
let SOURCE_MERGE_CORRECT = prove
 (`!R xs ys. (!a b c. R a b /\ R b c ==> R a c) /\ (!a b. R a b \/ R b a) /\
   source_sorted R xs /\ source_sorted R ys ==> source_sorted R(source_merge R xs ys)`,
  REWRITE_TAC[SOURCE_MERGE] THEN MESON_TAC[SOURCE_MERGE_SORTED;LE_REFL]);;
let source_sort_merge_theorems = [
 "SOURCE_MERGE_COUNT",SOURCE_MERGE_COUNT;
 "SOURCE_MERGE_ALL",SOURCE_MERGE_ALL;
 "SOURCE_ALL_TRANS",SOURCE_ALL_TRANS;
 "SOURCE_MERGE_SORTED",SOURCE_MERGE_SORTED;
 "SOURCE_MERGE_CORRECT",SOURCE_MERGE_CORRECT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SORT MERGE VERIFIED] %s\n%!" name)source_sort_merge_theorems;;
