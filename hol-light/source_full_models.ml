(* Checked whole-state adapters for the constructed ordinary declaration models.
   Source-call soundness remains explicit until all structural services close. *)
open Con_leche;;
open Graded_kernel;;
open Source_semantic_services;;
open Source_value_scope;;
open Source_value_install;;
open Source_axiom_model;;
open Source_nat_definition_stage;;
open Source_trust_stage;;
open Source_basis_model;;
open Source_quotient_stage;;
open Source_table_records;;
open Source_table_flatten;;
open Source_full_dispatch;;
open Source_result_geometry;;
open Source_full_invariant;;
let SOURCE_FULL_LIFT_RAW = prove
 (`!fe result out. source_fullLift fe result=INR out /\
   (!env. result=INR env ==> env_tables env=env_tables(source_flattenEnv fe)) ==>
   result=INR(source_flattenEnv out)`,
  REWRITE_TAC[SOURCE_FULL_LIFT_SUCCESS] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `source_flattenEnv out=env` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_FULL_LIFT_REFINEMENT THEN ASM_MESON_TAC[];
    ASM_REWRITE_TAC[]]);;
let SOURCE_FULL_BASIS_MODEL = prove
 (`!kind S cval fe out r pins. SetTheory S /\ GradedEnvModel S(source_flattenEnv fe)cval /\ source_envScoped(source_flattenEnv fe) /\
   source_checkFullDecl r pins fe(DeclBasis kind)=INR out ==>
   GradedEnvModel S(source_flattenEnv out)(source_basisReading kind S cval) /\ source_envScoped(source_flattenEnv out)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_FULL_DECL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_checkBasis(source_flattenEnv fe)kind=INR(source_flattenEnv out)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FULL_LIFT_RAW THEN EXISTS_TAC `fe:source_full_env` THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[SOURCE_BASIS_RESULT_GEOMETRY];
    ASM_MESON_TAC[SOURCE_BASIS_GRADED_SCOPED]]);;
let SOURCE_FULL_QUOTIENT_MODEL = prove
 (`!kind cv S cval fe out r pins. SetTheory S /\ GradedEnvModel S(source_flattenEnv fe)cval /\ source_envScoped(source_flattenEnv fe) /\
   source_checkFullDecl r pins fe(DeclQuot kind cv)=INR out ==>
   GradedEnvModel S(source_flattenEnv out)(source_quotientReading kind S cval) /\ source_envScoped(source_flattenEnv out)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_FULL_DECL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_checkQuotient(source_flattenEnv fe)kind cv=INR(source_flattenEnv out)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FULL_LIFT_RAW THEN EXISTS_TAC `fe:source_full_env` THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[SOURCE_QUOTIENT_RESULT_GEOMETRY];
    ASM_MESON_TAC[SOURCE_CHECK_QUOTIENT_GRADED]]);;
let SOURCE_FULL_AXIOM_MODEL = prove
 (`!S cval fe out r pins cv. SetTheory S /\ GradedEnvModel S(source_flattenEnv fe)cval /\ source_envScoped(source_flattenEnv fe) /\
   source_reduceInvariant S cval(source_flattenEnv fe) /\ (!phi. source_callsSound S cval(source_flattenEnv fe)phi r) /\
   source_checkFullDecl r pins fe(DeclAxiom cv)=INR out ==>
   GradedEnvModel S(source_flattenEnv out)(source_axiomStageReading S cval(source_flattenEnv fe)cv) /\ source_envScoped(source_flattenEnv out)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_FULL_DECL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_checkAxiomStage r(source_flattenEnv fe)cv=INR(source_flattenEnv out)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FULL_LIFT_RAW THEN EXISTS_TAC `fe:source_full_env` THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[SOURCE_AXIOM_RESULT_GEOMETRY];
    ASM_MESON_TAC[SOURCE_AXIOM_STAGE_MODEL]]);;
let SOURCE_FULL_DEFINITION_MODEL = prove
 (`!S cval fe out r pins cv value hint. SetTheory S /\ GradedEnvModel S(source_flattenEnv fe)cval /\ source_envScoped(source_flattenEnv fe) /\
   source_natCertified S cval(source_flattenEnv fe) /\ (!phi. source_callsSound S cval(source_flattenEnv fe)phi r) /\
   source_checkFullDecl r pins fe(DeclDefn cv value hint)=INR out ==>
   GradedEnvModel S(source_flattenEnv out)(extend_cval(cv_name cv)(source_valueReading S cval(source_flattenEnv fe)value)cval) /\
   source_envScoped(source_flattenEnv out) /\
   source_natCertified S(extend_cval(cv_name cv)(source_valueReading S cval(source_flattenEnv fe)value)cval)(source_flattenEnv out)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_FULL_DECL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_checkDefnNative r pins(source_flattenEnv fe)cv value hint=INR(source_flattenEnv out)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FULL_LIFT_RAW THEN EXISTS_TAC `fe:source_full_env` THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[SOURCE_DEFN_RESULT_GEOMETRY];
    ASM_MESON_TAC[SOURCE_DEFN_NATIVE_MODEL]]);;
let SOURCE_FULL_OPAQUE_MODEL = prove
 (`!S cval fe out r pins cv value. SetTheory S /\ GradedEnvModel S(source_flattenEnv fe)cval /\ source_envScoped(source_flattenEnv fe) /\
   (!phi. source_callsSound S cval(source_flattenEnv fe)phi r) /\
   source_checkFullDecl r pins fe(DeclOpaque cv value)=INR out ==>
   GradedEnvModel S(source_flattenEnv out)(extend_cval(cv_name cv)(source_valueReading S cval(source_flattenEnv fe)value)cval) /\
   source_envScoped(source_flattenEnv out)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_FULL_DECL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_checkOpaqueStage r(source_flattenEnv fe)cv value=INR(source_flattenEnv out)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FULL_LIFT_RAW THEN EXISTS_TAC `fe:source_full_env` THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[SOURCE_OPAQUE_RESULT_GEOMETRY];
    ASM_MESON_TAC[SOURCE_CHECK_OPAQUE_STAGE_MODEL]]);;
let SOURCE_FULL_THEOREM_MODEL = prove
 (`!S cval fe out r pins cv value. SetTheory S /\ GradedEnvModel S(source_flattenEnv fe)cval /\ source_envScoped(source_flattenEnv fe) /\
   (!phi. source_callsSound S cval(source_flattenEnv fe)phi r) /\
   source_checkFullDecl r pins fe(DeclThm cv value)=INR out ==>
   GradedEnvModel S(source_flattenEnv out)(extend_cval(cv_name cv)(source_valueReading S cval(source_flattenEnv fe)value)cval) /\
   source_envScoped(source_flattenEnv out)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_FULL_DECL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_bind(source_checkConstantVal r(source_flattenEnv fe)cv)
   (\unused. source_checkThmVal r(source_flattenEnv fe)cv value)=INR(source_flattenEnv out)` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_FULL_LIFT_RAW THEN EXISTS_TAC `fe:source_full_env` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SOURCE_BIND_SUCCESS] THEN MESON_TAC[SOURCE_THM_RESULT_GEOMETRY];
    REWRITE_TAC[SOURCE_BIND_SUCCESS] THEN DISCH_THEN(X_CHOOSE_THEN `unused:bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `source_checkConstantVal r(source_flattenEnv fe)cv=INR T` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_UNIT];
      ASM_MESON_TAC[SOURCE_THEOREM_INSTALL;SOURCE_SCOPE_THEOREM]]]);;
let SOURCE_FULL_PINNED_INDUCTIVE_MODEL = prove
 (`!kind S cval fe out r pins block np. SetTheory S /\ GradedEnvModel S(source_flattenEnv fe)cval /\ source_envScoped(source_flattenEnv fe) /\
   source_basisPinHit block=SOME kind /\ source_checkFullDecl r pins fe(DeclInd block np)=INR out ==>
   GradedEnvModel S(source_flattenEnv out)(source_basisReading kind S cval) /\ source_envScoped(source_flattenEnv out)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_FULL_DECL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_checkFullDecl r pins fe(DeclBasis kind)=INR out` ASSUME_TAC THENL
   [UNDISCH_TAC `source_checkFullInductive r fe block np=INR out` THEN ASM_SIMP_TAC[SOURCE_FULL_INDUCTIVE_BASIS_FIRST;SOURCE_CHECK_FULL_DECL];
    ASM_MESON_TAC[SOURCE_FULL_BASIS_MODEL]]);;
let source_full_models_theorems = [
 "SOURCE_FULL_LIFT_RAW",SOURCE_FULL_LIFT_RAW;
 "SOURCE_FULL_BASIS_MODEL",SOURCE_FULL_BASIS_MODEL;
 "SOURCE_FULL_QUOTIENT_MODEL",SOURCE_FULL_QUOTIENT_MODEL;
 "SOURCE_FULL_AXIOM_MODEL",SOURCE_FULL_AXIOM_MODEL;
 "SOURCE_FULL_DEFINITION_MODEL",SOURCE_FULL_DEFINITION_MODEL;
 "SOURCE_FULL_OPAQUE_MODEL",SOURCE_FULL_OPAQUE_MODEL;
 "SOURCE_FULL_THEOREM_MODEL",SOURCE_FULL_THEOREM_MODEL;
 "SOURCE_FULL_PINNED_INDUCTIVE_MODEL",SOURCE_FULL_PINNED_INDUCTIVE_MODEL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE FULL MODELS VERIFIED] %s\n%!" name)source_full_models_theorems;;
