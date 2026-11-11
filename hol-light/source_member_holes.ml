(* Concrete semantic hole assignments, in the same member order as the
   source block. Stack lookup accounts for every parameter and field push. *)
open Con_leche;;
open Source_syntax;;
open Source_identity_reduction;;
open Source_hole_spines;;
open Source_hole_values;;
open Source_tuple_values;;
let SOURCE_MEMBER_HOLES = new_definition
 `source_memberHoles S cval env phi params k ids iws X=
   list_of_seq(\m. source_holeFamily S cval env phi params(ids m)
     (\ys. st_app S(X m)(source_tupW S(iws m)ys)))k`;;
let SOURCE_CONS_VALUES_APPEND = prove
 (`!xs ys rho. source_consValues(APPEND xs ys)rho=source_consValues ys(source_consValues xs rho)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND;SOURCE_CONS_VALUES]);;
let SOURCE_CONS_VALUES_SEQ = prove
 (`!k f rho m. m<k ==> source_consValues(list_of_seq f k)rho(k-1-m)=f m`,
  INDUCT_TAC THENL [REWRITE_TAC[LT];ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[list_of_seq;SOURCE_CONS_VALUES_APPEND;SOURCE_CONS_VALUES;SUC_SUB1] THEN
  ASM_CASES_TAC `m:num=k` THENL
   [ASM_REWRITE_TAC[SUB_REFL;vpush];ALL_TAC] THEN
  SUBGOAL_THEN `m:num<k` ASSUME_TAC THENL [ASM_MESON_TAC[LT];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_SUB_LAST_INDEX;vpush]);;
let SOURCE_BLOCK_HOLE_INDEX = prove
 (`!np k m. (np+k)-1-(np+m)=k-1-m`,
  REWRITE_TAC[SOURCE_SUB_ASSOC;ONE;ADD_CLAUSES] THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[ADD_CLAUSES;SUB_SUC]);;
let SOURCE_MEMBER_HOLES_LENGTH = prove
 (`!S cval env phi params k ids iws X. LENGTH(source_memberHoles S cval env phi params k ids iws X)=k`,
  REWRITE_TAC[SOURCE_MEMBER_HOLES;LENGTH_LIST_OF_SEQ]);;
let SOURCE_MEMBER_HOLES_AT = prove
 (`!S cval env phi params np k ids iws X m. m<k ==>
   source_consValues(source_memberHoles S cval env phi params k ids iws X)params((np+k)-1-(np+m))=
    source_holeFamily S cval env phi params(ids m)(\ys. st_app S(X m)(source_tupW S(iws m)ys))`,
  REWRITE_TAC[SOURCE_BLOCK_HOLE_INDEX;SOURCE_MEMBER_HOLES] THEN SIMP_TAC[SOURCE_CONS_VALUES_SEQ]);;
let source_member_holes_theorems = [
 "SOURCE_CONS_VALUES_APPEND",SOURCE_CONS_VALUES_APPEND;
 "SOURCE_CONS_VALUES_SEQ",SOURCE_CONS_VALUES_SEQ;
 "SOURCE_BLOCK_HOLE_INDEX",SOURCE_BLOCK_HOLE_INDEX;
 "SOURCE_MEMBER_HOLES_LENGTH",SOURCE_MEMBER_HOLES_LENGTH;
 "SOURCE_MEMBER_HOLES_AT",SOURCE_MEMBER_HOLES_AT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE MEMBER HOLES VERIFIED] %s\n%!" name)source_member_holes_theorems;;
