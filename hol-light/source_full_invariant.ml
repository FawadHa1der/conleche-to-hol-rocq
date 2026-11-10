(* No semantic oracle: whole-table lookup refinement across actual declarations. *)
open Con_leche;;
open Source_inference;;
open Source_table_records;;
open Source_table_flatten;;
open Source_table_invariant;;
open Source_full_dispatch;;
open Source_block_retention;;
open Source_result_geometry;;
let SOURCE_FULL_RESULT_GEOMETRY = prove
 (`!fe env out. source_fullTablesWF fe /\ env_tables env=env_tables(source_flattenEnv fe) /\
   source_presentGrowth(source_flattenEnv fe)env /\ source_fullLift fe(INR env)=INR out ==>
   source_flattenEnv out=env /\ source_fullTablesWF out`,
  REWRITE_TAC[SOURCE_FULL_LIFT;SOURCE_BIND_INR;injectivity "sum"] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_FULL_LIFT_REFINEMENT;SOURCE_FULL_SET_RESULT_WF]);;
let SOURCE_FULL_BASIS_WF = prove
 (`!fe kind out. source_fullTablesWF fe /\ source_fullLift fe(source_checkBasis(source_flattenEnv fe)kind)=INR out ==>
   source_fullTablesWF out`,
  REWRITE_TAC[SOURCE_FULL_LIFT_SUCCESS] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_FULL_SET_RESULT_WF THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_BASIS_RESULT_GEOMETRY]);;
let SOURCE_FULL_INDUCTIVE_WF = prove
 (`!r fe block np out. source_fullTablesWF fe /\ source_checkFullInductive r fe block np=INR out ==>
   source_fullTablesWF out`,
  REWRITE_TAC[SOURCE_FULL_INDUCTIVE_RUN] THEN MESON_TAC[SOURCE_FULL_BASIS_WF;SOURCE_CHECK_BLOCK_WF]);;
let SOURCE_FULL_DECL_WF = prove
 (`!d r pins fe out. source_fullTablesWF fe /\ source_checkFullDecl r pins fe d=INR out ==>
   source_fullTablesWF out`,
  MATCH_MP_TAC declaration_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CHECK_FULL_DECL] THENL
   [ALL_TAC;ALL_TAC;ALL_TAC;ALL_TAC;ALL_TAC;
    MESON_TAC[SOURCE_FULL_INDUCTIVE_WF];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_FULL_LIFT_SUCCESS;SOURCE_BIND_SUCCESS] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_FULL_SET_RESULT_WF THEN ASM_REWRITE_TAC[] THENL
   [ASM_MESON_TAC[SOURCE_AXIOM_RESULT_GEOMETRY];
    ASM_MESON_TAC[SOURCE_DEFN_RESULT_GEOMETRY];
    ASM_MESON_TAC[SOURCE_THM_RESULT_GEOMETRY];
    ASM_MESON_TAC[SOURCE_OPAQUE_RESULT_GEOMETRY];
    ASM_MESON_TAC[SOURCE_BASIS_RESULT_GEOMETRY];
    ASM_MESON_TAC[SOURCE_QUOTIENT_RESULT_GEOMETRY]]);;
let SOURCE_FULL_FOLD_WF = prove
 (`!ds r pins fe out. source_fullTablesWF fe /\ source_checkFullFold r pins fe ds=INR out ==>
   source_fullTablesWF out`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CHECK_FULL_FOLD;injectivity "sum"] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_CHECK_FULL_FOLD;SOURCE_BIND_SUCCESS] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `source_fullTablesWF x` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_FULL_DECL_WF]; ASM_MESON_TAC[]]]);;
let SOURCE_FULL_FOLD_PROJECTION_REFINEMENT = prove
 (`!ds r pins out n i. source_checkFullFold r pins source_fullEmpty ds=INR out ==>
   Env_findProj(source_flattenEnv out)n i=source_fullFindProj out n i`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_FULL_PROJECTION_REFINEMENT THEN
  ASM_MESON_TAC[SOURCE_FULL_FOLD_WF;SOURCE_FULL_EMPTY_TABLES_WF]);;
let source_full_invariant_theorems = [
 "SOURCE_FULL_RESULT_GEOMETRY",SOURCE_FULL_RESULT_GEOMETRY;
 "SOURCE_FULL_BASIS_WF",SOURCE_FULL_BASIS_WF;
 "SOURCE_FULL_INDUCTIVE_WF",SOURCE_FULL_INDUCTIVE_WF;
 "SOURCE_FULL_DECL_WF",SOURCE_FULL_DECL_WF;
 "SOURCE_FULL_FOLD_WF",SOURCE_FULL_FOLD_WF;
 "SOURCE_FULL_FOLD_PROJECTION_REFINEMENT",SOURCE_FULL_FOLD_PROJECTION_REFINEMENT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE FULL INVARIANT VERIFIED] %s\n%!" name)source_full_invariant_theorems;;
