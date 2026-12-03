(* The full source basis, quotient and pinned-inductive branches preserve
   the exact native history and stored-container initialization state. *)
open Con_leche;;
open Source_container_history_installed_state;;
open Source_full_models;;
open Source_full_dispatch;;
open Source_result_geometry;;
let SOURCE_CONTAINER_HISTORY_FULL_BASIS = prove
 (`!kind S cval fe out r pins blocks.
   SetTheory S /\ source_containerHistoryInstalledState S(source_flattenEnv fe)cval blocks /\
   source_checkFullDecl r pins fe(DeclBasis kind)=INR out ==>
   source_containerHistoryInstalledState S(source_flattenEnv out)(source_basisReading kind S cval)
    (source_basisContainerData kind S cval(source_flattenEnv fe)blocks)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_FULL_DECL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_checkBasis(source_flattenEnv fe)kind=INR(source_flattenEnv out)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FULL_LIFT_RAW THEN EXISTS_TAC `fe:source_full_env` THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[SOURCE_BASIS_RESULT_GEOMETRY];
    ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_INSTALLED_BASIS]]);;
let SOURCE_CONTAINER_HISTORY_FULL_QUOTIENT = prove
 (`!kind cv S cval fe out r pins blocks.
   SetTheory S /\ source_containerHistoryInstalledState S(source_flattenEnv fe)cval blocks /\
   source_checkFullDecl r pins fe(DeclQuot kind cv)=INR out ==>
   source_containerHistoryInstalledState S(source_flattenEnv out)(source_quotientReading kind S cval)blocks`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_FULL_DECL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_checkQuotient(source_flattenEnv fe)kind cv=INR(source_flattenEnv out)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FULL_LIFT_RAW THEN EXISTS_TAC `fe:source_full_env` THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[SOURCE_QUOTIENT_RESULT_GEOMETRY];
    ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_INSTALLED_QUOTIENT]]);;
let SOURCE_CONTAINER_HISTORY_FULL_PINNED_INDUCTIVE = prove
 (`!kind S cval fe out r pins block np blocks.
   SetTheory S /\ source_containerHistoryInstalledState S(source_flattenEnv fe)cval blocks /\
   source_basisPinHit block=SOME kind /\ source_checkFullDecl r pins fe(DeclInd block np)=INR out ==>
   source_containerHistoryInstalledState S(source_flattenEnv out)(source_basisReading kind S cval)
    (source_basisContainerData kind S cval(source_flattenEnv fe)blocks)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_FULL_DECL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_checkFullDecl r pins fe(DeclBasis kind)=INR out` ASSUME_TAC THENL
   [UNDISCH_TAC `source_checkFullInductive r fe block np=INR out` THEN
    ASM_SIMP_TAC[SOURCE_FULL_INDUCTIVE_BASIS_FIRST;SOURCE_CHECK_FULL_DECL];
    ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_FULL_BASIS]]);;
let source_container_history_full_basis_theorems=[
 "SOURCE_CONTAINER_HISTORY_FULL_BASIS",SOURCE_CONTAINER_HISTORY_FULL_BASIS;
 "SOURCE_CONTAINER_HISTORY_FULL_QUOTIENT",SOURCE_CONTAINER_HISTORY_FULL_QUOTIENT;
 "SOURCE_CONTAINER_HISTORY_FULL_PINNED_INDUCTIVE",SOURCE_CONTAINER_HISTORY_FULL_PINNED_INDUCTIVE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NATIVE FULL BASIS DECLARATIONS VERIFIED] %s\n%!" name)source_container_history_full_basis_theorems;;
