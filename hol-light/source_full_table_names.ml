(* Complete source declaration folds preserve resolved projection heads. *)
open Con_leche;;
open Source_inference;;
open Source_table_records;;
open Source_table_invariant;;
open Source_full_dispatch;;
open Source_result_geometry;;
open Source_full_invariant;;
open Source_table_names;;
open Source_table_ctor_retention;;
let SOURCE_FULL_BASIS_TABLE_CTORS = prove
 (`!fe kind out. source_fullTableCtors fe /\ source_fullLift fe(source_checkBasis(source_flattenEnv fe)kind)=INR out ==>
   source_fullTableCtors out`,
  REWRITE_TAC[SOURCE_FULL_LIFT_SUCCESS] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_FULL_SET_TABLE_CTORS THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_BASIS_RESULT_GEOMETRY]);;
let SOURCE_FULL_INDUCTIVE_TABLE_CTORS = prove
 (`!r fe block np out. source_fullTableCtors fe /\ source_checkFullInductive r fe block np=INR out ==>
   source_fullTableCtors out`,
  REWRITE_TAC[SOURCE_FULL_INDUCTIVE_RUN] THEN MESON_TAC[SOURCE_FULL_BASIS_TABLE_CTORS;SOURCE_CHECK_BLOCK_TABLE_CTORS]);;
let SOURCE_FULL_DECL_TABLE_CTORS = prove
 (`!d r pins fe out. source_fullTableCtors fe /\ source_checkFullDecl r pins fe d=INR out ==>
   source_fullTableCtors out`,
  MATCH_MP_TAC declaration_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CHECK_FULL_DECL] THENL
   [ALL_TAC;ALL_TAC;ALL_TAC;ALL_TAC;ALL_TAC;
    MESON_TAC[SOURCE_FULL_INDUCTIVE_TABLE_CTORS];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_FULL_LIFT_SUCCESS;SOURCE_BIND_SUCCESS] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_FULL_SET_TABLE_CTORS THEN ASM_REWRITE_TAC[] THENL
   [ASM_MESON_TAC[SOURCE_AXIOM_RESULT_GEOMETRY];
    ASM_MESON_TAC[SOURCE_DEFN_RESULT_GEOMETRY];
    ASM_MESON_TAC[SOURCE_THM_RESULT_GEOMETRY];
    ASM_MESON_TAC[SOURCE_OPAQUE_RESULT_GEOMETRY];
    ASM_MESON_TAC[SOURCE_BASIS_RESULT_GEOMETRY];
    ASM_MESON_TAC[SOURCE_QUOTIENT_RESULT_GEOMETRY]]);;
let SOURCE_FULL_FOLD_TABLE_CTORS = prove
 (`!ds r pins fe out. source_fullTableCtors fe /\ source_checkFullFold r pins fe ds=INR out ==>
   source_fullTableCtors out`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CHECK_FULL_FOLD;injectivity "sum"] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_CHECK_FULL_FOLD;SOURCE_BIND_SUCCESS] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `source_fullTableCtors x` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_FULL_DECL_TABLE_CTORS]; ASM_MESON_TAC[]]]);;
let SOURCE_FULL_FOLD_PROJECTION_NAMES = prove
 (`!ds r pins out. source_checkFullFold r pins source_fullEmpty ds=INR out ==>
   source_projectionNames(source_flattenEnv out)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_FULL_PROJECTION_NAMES THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_FULL_FOLD_WF;SOURCE_FULL_EMPTY_TABLES_WF];
    ASM_MESON_TAC[SOURCE_FULL_FOLD_TABLE_CTORS;SOURCE_FULL_EMPTY_TABLE_CTORS]]);;
let source_full_table_names_theorems = [
 "SOURCE_FULL_BASIS_TABLE_CTORS",SOURCE_FULL_BASIS_TABLE_CTORS;
 "SOURCE_FULL_INDUCTIVE_TABLE_CTORS",SOURCE_FULL_INDUCTIVE_TABLE_CTORS;
 "SOURCE_FULL_DECL_TABLE_CTORS",SOURCE_FULL_DECL_TABLE_CTORS;
 "SOURCE_FULL_FOLD_TABLE_CTORS",SOURCE_FULL_FOLD_TABLE_CTORS;
 "SOURCE_FULL_FOLD_PROJECTION_NAMES",SOURCE_FULL_FOLD_PROJECTION_NAMES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE FULL TABLE NAMES VERIFIED] %s\n%!" name)source_full_table_names_theorems;;
