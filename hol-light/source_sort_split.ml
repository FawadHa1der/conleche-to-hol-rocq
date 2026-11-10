(* Balanced split and a total merge-sort realization of the source order.
   Uniqueness of sorted permutations makes merge scheduling immaterial. *)
open Con_leche;;
open Source_prepare_front;;
open Source_sort_merge;;
let SOURCE_SPLIT = new_recursive_definition list_RECURSION
 `(source_split []=([],[])) /\
  (!h t. source_split(CONS h t)=(CONS h(SND(source_split t)),FST(source_split t)))`;;
let SOURCE_SPLIT_COUNT = prove
 (`!xs (d:A). source_declCount d(FST(source_split xs))+source_declCount d(SND(source_split xs))=source_declCount d xs`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_SPLIT;FST;SND;SOURCE_DECL_COUNT;ADD_CLAUSES] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN ASM_MESON_TAC[ADD_SYM]);;
let SOURCE_SPLIT_BOUND = prove
 (`!xs:A list. LENGTH(FST(source_split xs))<=LENGTH xs /\ LENGTH(SND(source_split xs))<=LENGTH xs`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_SPLIT;FST;SND;LENGTH;LE_REFL;LE_SUC] THEN
  ONCE_REWRITE_TAC[LE] THEN ASM_REWRITE_TAC[]);;
let SOURCE_SPLIT_SMALLER = prove
 (`!xs:A list. 1<LENGTH xs ==> LENGTH(FST(source_split xs))<LENGTH xs /\ LENGTH(SND(source_split xs))<LENGTH xs`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LENGTH;LT];
    SPEC_TAC(`t:A list`,`t:A list`) THEN LIST_INDUCT_TAC THENL
     [REWRITE_TAC[LENGTH;ONE;LT_REFL];
      REWRITE_TAC[SOURCE_SPLIT;FST;SND;LENGTH;LT_SUC;LT_SUC_LE] THEN
      MESON_TAC[SOURCE_SPLIT_BOUND]]]);;
let SOURCE_SORT_SMALL = prove
 (`!xs:A list R. LENGTH xs<=1 ==> source_sorted R xs`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_SORTED];
    SPEC_TAC(`t:A list`,`t:A list`) THEN LIST_INDUCT_TAC THEN
    REWRITE_TAC[SOURCE_SORTED;ALL;LENGTH;ONE;LE_SUC;LE;NOT_SUC]]);;
let SOURCE_MERGE_SORT_FUEL = new_recursive_definition num_RECURSION
 `(!R xs. source_mergeSortFuel 0 R xs=xs) /\
  (!n R xs. source_mergeSortFuel(SUC n)R xs=if LENGTH xs<=1 then xs else
   source_merge R(source_mergeSortFuel n R(FST(source_split xs)))(source_mergeSortFuel n R(SND(source_split xs))))`;;
let SOURCE_MERGE_SORT = new_definition
 `source_mergeSort R xs=source_mergeSortFuel(LENGTH xs)R xs`;;
let SOURCE_MERGE_SORT_COUNT = prove
 (`!n R xs (d:A). source_declCount d(source_mergeSortFuel n R xs)=source_declCount d xs`,
  INDUCT_TAC THEN REWRITE_TAC[SOURCE_MERGE_SORT_FUEL] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_MERGE;SOURCE_MERGE_COUNT;SOURCE_SPLIT_COUNT]);;
let SOURCE_MERGE_SORT_SORTED = prove
 (`!n (R:A->A->bool) xs. (!a b c. R a b /\ R b c ==> R a c) /\ (!a b. R a b \/ R b a) /\
   LENGTH xs<=n ==> source_sorted R(source_mergeSortFuel n R xs)`,
  INDUCT_TAC THENL
   [GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_MERGE_SORT_FUEL;SOURCE_SORTED;LENGTH;LE;NOT_SUC];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_MERGE_SORT_FUEL] THEN COND_CASES_TAC THENL
     [ASM_MESON_TAC[SOURCE_SORT_SMALL];
      MATCH_MP_TAC SOURCE_MERGE_CORRECT THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `LENGTH(FST(source_split(xs:A list)))<=n /\ LENGTH(SND(source_split xs))<=n` STRIP_ASSUME_TAC THENL
       [SUBGOAL_THEN `LENGTH(FST(source_split(xs:A list)))<LENGTH xs /\ LENGTH(SND(source_split xs))<LENGTH xs` STRIP_ASSUME_TAC THENL
         [MATCH_MP_TAC SOURCE_SPLIT_SMALLER THEN ASM_REWRITE_TAC[GSYM NOT_LE];
          REWRITE_TAC[GSYM LT_SUC_LE] THEN CONJ_TAC THEN MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `LENGTH(xs:A list)` THEN ASM_REWRITE_TAC[]];
        CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]]);;
let SOURCE_MERGE_SORT_CORRECT = prove
 (`!R xs. (!a b c. R a b /\ R b c ==> R a c) /\ (!a b. R a b \/ R b a) ==>
   source_sorted R(source_mergeSort R xs) /\ (!d. source_declCount d(source_mergeSort R xs)=source_declCount d xs)`,
  REWRITE_TAC[SOURCE_MERGE_SORT] THEN MESON_TAC[SOURCE_MERGE_SORT_COUNT;SOURCE_MERGE_SORT_SORTED;LE_REFL]);;
let source_sort_split_theorems = [
 "SOURCE_SPLIT_COUNT",SOURCE_SPLIT_COUNT;
 "SOURCE_SPLIT_BOUND",SOURCE_SPLIT_BOUND;
 "SOURCE_SPLIT_SMALLER",SOURCE_SPLIT_SMALLER;
 "SOURCE_SORT_SMALL",SOURCE_SORT_SMALL;
 "SOURCE_MERGE_SORT_COUNT",SOURCE_MERGE_SORT_COUNT;
 "SOURCE_MERGE_SORT_SORTED",SOURCE_MERGE_SORT_SORTED;
 "SOURCE_MERGE_SORT_CORRECT",SOURCE_MERGE_SORT_CORRECT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SORT SPLIT VERIFIED] %s\n%!" name)source_sort_split_theorems;;
