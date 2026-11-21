(* A successful image at every input retains source list positions. *)
open Con_leche;;
open Source_nest_syntax;;
open Source_field_checked;;
let SOURCE_FILTER_MAP_TOTAL_LENGTH = prove
 (`!xs:A list. !f:A->B option. ALL(\x. ?y. f x=SOME y)xs ==>
   LENGTH(source_filterMap f xs)=LENGTH xs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL;SOURCE_FILTER_MAP;LENGTH] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[LENGTH] THEN ASM_MESON_TAC[]);;
let SOURCE_FILTER_MAP_TOTAL_NTH = prove
 (`!xs:A list. !f:A->B option. !j x y.
   ALL(\a. ?b. f a=SOME b)xs /\ source_nthOption xs j=SOME x /\ f x=SOME y ==>
   source_nthOption(source_filterMap f xs)j=SOME y`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NTH_OPTION;LENGTH;LT;distinctness "option"];ALL_TAC] THEN
  GEN_TAC THEN INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL;SOURCE_NTH_OPTION_CONS] THEN STRIP_TAC THENL
   [SUBGOAL_THEN `x:A=h` SUBST_ALL_TAC THENL [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
    ASM_REWRITE_TAC[SOURCE_FILTER_MAP;SOURCE_NTH_OPTION_CONS] THEN ASM_MESON_TAC[injectivity "option"];
    ASM_REWRITE_TAC[SOURCE_FILTER_MAP;SOURCE_NTH_OPTION_CONS] THEN ASM_MESON_TAC[]]);;
let source_filter_map_positions_theorems=[
 "SOURCE_FILTER_MAP_TOTAL_LENGTH",SOURCE_FILTER_MAP_TOTAL_LENGTH;
 "SOURCE_FILTER_MAP_TOTAL_NTH",SOURCE_FILTER_MAP_TOTAL_NTH];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FILTER MAP POSITIONS VERIFIED] %s\n%!" name)source_filter_map_positions_theorems;;
