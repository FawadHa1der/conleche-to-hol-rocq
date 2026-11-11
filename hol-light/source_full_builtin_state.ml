(* Exact full-environment adapters for the constructed primitive state. The
   general inductive arm is excluded unless canonical recognition selects a
   pinned basis package. *)
open Con_leche;;
open Source_full_models;;
open Source_builtin_state_axioms;;
let SOURCE_FULL_BUILTIN_BASIS = prove
 (`!kind S cval fe out r pins. SetTheory S /\ source_builtinState S cval(source_flattenEnv fe) /\
   source_checkFullDecl r pins fe(DeclBasis kind)=INR out ==>
   source_builtinState S(source_basisReading kind S cval)(source_flattenEnv out)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_FULL_DECL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_checkBasis(source_flattenEnv fe)kind=INR(source_flattenEnv out)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FULL_LIFT_RAW THEN EXISTS_TAC `fe:source_full_env` THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[SOURCE_BASIS_RESULT_GEOMETRY];
    ASM_MESON_TAC[SOURCE_BUILTIN_STATE_BASIS]]);;
let SOURCE_FULL_BUILTIN_QUOTIENT = prove
 (`!kind cv S cval fe out r pins. SetTheory S /\ source_builtinState S cval(source_flattenEnv fe) /\
   source_checkFullDecl r pins fe(DeclQuot kind cv)=INR out ==>
   source_builtinState S(source_quotientReading kind S cval)(source_flattenEnv out)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_FULL_DECL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_checkQuotient(source_flattenEnv fe)kind cv=INR(source_flattenEnv out)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FULL_LIFT_RAW THEN EXISTS_TAC `fe:source_full_env` THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[SOURCE_QUOTIENT_RESULT_GEOMETRY];
    ASM_MESON_TAC[SOURCE_BUILTIN_STATE_QUOTIENT]]);;
let SOURCE_FULL_BUILTIN_AXIOM = prove
 (`!S cval fe out mode fuel pins cv. SetTheory S /\ source_builtinState S cval(source_flattenEnv fe) /\ source_verifiedChecks mode /\
   source_checkFullDecl(source_pureKnot mode fuel)pins fe(DeclAxiom cv)=INR out ==>
   source_builtinState S(source_axiomStageReading S cval(source_flattenEnv fe)cv)(source_flattenEnv out)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_FULL_DECL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_checkAxiomStage(source_pureKnot mode fuel)(source_flattenEnv fe)cv=INR(source_flattenEnv out)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FULL_LIFT_RAW THEN EXISTS_TAC `fe:source_full_env` THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[SOURCE_AXIOM_RESULT_GEOMETRY];
    ASM_MESON_TAC[SOURCE_BUILTIN_STATE_AXIOM]]);;
let SOURCE_FULL_BUILTIN_DEFINITION = prove
 (`!S cval fe out mode fuel pins cv value hint. SetTheory S /\ source_builtinState S cval(source_flattenEnv fe) /\ source_verifiedChecks mode /\
   source_checkFullDecl(source_pureKnot mode fuel)pins fe(DeclDefn cv value hint)=INR out ==>
   source_builtinState S(extend_cval(cv_name cv)(source_valueReading S cval(source_flattenEnv fe)value)cval)(source_flattenEnv out)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_FULL_DECL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_checkDefnNative(source_pureKnot mode fuel)pins(source_flattenEnv fe)cv value hint=INR(source_flattenEnv out)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FULL_LIFT_RAW THEN EXISTS_TAC `fe:source_full_env` THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[SOURCE_DEFN_RESULT_GEOMETRY];
    ASM_MESON_TAC[SOURCE_BUILTIN_STATE_DEFINITION]]);;
let SOURCE_FULL_BUILTIN_OPAQUE = prove
 (`!S cval fe out mode fuel pins cv value. SetTheory S /\ source_builtinState S cval(source_flattenEnv fe) /\ source_verifiedChecks mode /\
   source_checkFullDecl(source_pureKnot mode fuel)pins fe(DeclOpaque cv value)=INR out ==>
   source_builtinState S(extend_cval(cv_name cv)(source_valueReading S cval(source_flattenEnv fe)value)cval)(source_flattenEnv out)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_FULL_DECL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_checkOpaqueStage(source_pureKnot mode fuel)(source_flattenEnv fe)cv value=INR(source_flattenEnv out)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FULL_LIFT_RAW THEN EXISTS_TAC `fe:source_full_env` THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[SOURCE_OPAQUE_RESULT_GEOMETRY];
    ASM_MESON_TAC[SOURCE_BUILTIN_STATE_OPAQUE]]);;
let SOURCE_FULL_BUILTIN_THEOREM = prove
 (`!S cval fe out mode fuel pins cv value. SetTheory S /\ source_builtinState S cval(source_flattenEnv fe) /\ source_verifiedChecks mode /\
   source_checkFullDecl(source_pureKnot mode fuel)pins fe(DeclThm cv value)=INR out ==>
   source_builtinState S(extend_cval(cv_name cv)(source_valueReading S cval(source_flattenEnv fe)value)cval)(source_flattenEnv out)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_FULL_DECL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_bind(source_checkConstantVal(source_pureKnot mode fuel)(source_flattenEnv fe)cv)
   (\unused. source_checkThmVal(source_pureKnot mode fuel)(source_flattenEnv fe)cv value)=INR(source_flattenEnv out)` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_FULL_LIFT_RAW THEN EXISTS_TAC `fe:source_full_env` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SOURCE_BIND_SUCCESS] THEN MESON_TAC[SOURCE_THM_RESULT_GEOMETRY];
    REWRITE_TAC[SOURCE_BIND_SUCCESS] THEN DISCH_THEN(X_CHOOSE_THEN `unused:bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `source_checkConstantVal(source_pureKnot mode fuel)(source_flattenEnv fe)cv=INR T` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_UNIT];
      ASM_MESON_TAC[SOURCE_BUILTIN_STATE_THEOREM]]]);;
let SOURCE_FULL_BUILTIN_PINNED_INDUCTIVE = prove
 (`!kind S cval fe out mode fuel pins block np. SetTheory S /\ source_builtinState S cval(source_flattenEnv fe) /\
   source_basisPinHit block=SOME kind /\ source_checkFullDecl(source_pureKnot mode fuel)pins fe(DeclInd block np)=INR out ==>
   source_builtinState S(source_basisReading kind S cval)(source_flattenEnv out)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_FULL_DECL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_checkFullDecl(source_pureKnot mode fuel)pins fe(DeclBasis kind)=INR out` ASSUME_TAC THENL
   [UNDISCH_TAC `source_checkFullInductive(source_pureKnot mode fuel)fe block np=INR out` THEN
    ASM_SIMP_TAC[SOURCE_FULL_INDUCTIVE_BASIS_FIRST;SOURCE_CHECK_FULL_DECL];
    ASM_MESON_TAC[SOURCE_FULL_BUILTIN_BASIS]]);;
let source_full_builtin_state_theorems = [
 "SOURCE_FULL_BUILTIN_BASIS",SOURCE_FULL_BUILTIN_BASIS;
 "SOURCE_FULL_BUILTIN_QUOTIENT",SOURCE_FULL_BUILTIN_QUOTIENT;
 "SOURCE_FULL_BUILTIN_AXIOM",SOURCE_FULL_BUILTIN_AXIOM;
 "SOURCE_FULL_BUILTIN_DEFINITION",SOURCE_FULL_BUILTIN_DEFINITION;
 "SOURCE_FULL_BUILTIN_OPAQUE",SOURCE_FULL_BUILTIN_OPAQUE;
 "SOURCE_FULL_BUILTIN_THEOREM",SOURCE_FULL_BUILTIN_THEOREM;
 "SOURCE_FULL_BUILTIN_PINNED_INDUCTIVE",SOURCE_FULL_BUILTIN_PINNED_INDUCTIVE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE FULL BUILTIN STATE VERIFIED] %s\n%!" name)source_full_builtin_state_theorems;;
