(* Actual full-declaration acceptance supplies the runtime metadata and the
   exact source axiom branch; no external checker-service premise remains. *)
open Con_leche;;
open Source_result_geometry;;
open Source_full_dispatch;;
open Source_container_history_full_values;;
open Source_container_history_axioms;;
open Source_full_models;;
let SOURCE_CONTAINER_HISTORY_FULL_AXIOM = prove
 (`!S cval fe out mode pins cv ds blocks.
   SetTheory S /\ source_containerHistoryInstalledState S(source_flattenEnv fe)cval blocks /\
   source_verifiedChecks mode /\ source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR fe /\
   source_checkFullDecl(source_core mode)pins fe(DeclAxiom cv)=INR out ==>
   source_containerHistoryInstalledState S(source_flattenEnv out)
    (source_axiomStageReading S cval(source_flattenEnv fe)cv)blocks`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_runtimeIotaShape(source_flattenEnv out)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_FULL_DECL_RUNTIME];ALL_TAC] THEN
  MP_TAC(ASSUME `source_checkFullDecl(source_core mode)pins fe(DeclAxiom cv)=INR out`) THEN
  REWRITE_TAC[SOURCE_CHECK_FULL_DECL] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_checkAxiomStage(source_core mode)(source_flattenEnv fe)cv=INR(source_flattenEnv out)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FULL_LIFT_RAW THEN EXISTS_TAC `fe:source_full_env` THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[SOURCE_AXIOM_RESULT_GEOMETRY];
    ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_AXIOM_INSTALLED]]);;
let source_container_history_full_axiom_theorems=[
 "SOURCE_CONTAINER_HISTORY_FULL_AXIOM",SOURCE_CONTAINER_HISTORY_FULL_AXIOM];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NATIVE FULL AXIOM DECLARATION VERIFIED] %s\n%!" name)source_container_history_full_axiom_theorems;;
