(* Each successful arbitrary-fuel value declaration preserves native history.
   Runtime metadata is derived directly from the preceding installed state. *)
open Con_leche;;
open Source_block_formers;;
open Source_inference;;
open Source_lambda;;
open Source_result_geometry;;
open Source_full_models;;
open Source_full_dispatch;;
open Source_runtime_iota_shape;;
open Source_fueled_history_value_installation;;
open Source_fueled_runtime;;
let SOURCE_FUELED_FULL_DEFINITION = prove
 (`!S cval fe out mode fuel pins cv value hint blocks.
   SetTheory S /\ source_containerHistoryInstalledState S(source_flattenEnv fe)cval blocks /\
   source_verifiedChecks mode /\
   source_checkFullDecl(source_pureKnot mode fuel)pins fe(DeclDefn cv value hint)=INR out ==>
   source_containerHistoryInstalledState S(source_flattenEnv out)
    (extend_cval(cv_name cv)(source_valueReading S cval(source_flattenEnv fe)value)cval)blocks`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_runtimeIotaShape(source_flattenEnv out)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FUELED_INSTALLED_RUNTIME];ALL_TAC] THEN
  MP_TAC(ASSUME `source_checkFullDecl(source_pureKnot mode fuel)pins fe(DeclDefn cv value hint)=INR out`) THEN REWRITE_TAC[SOURCE_CHECK_FULL_DECL] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_checkDefnNative(source_pureKnot mode fuel)pins(source_flattenEnv fe)cv value hint=INR(source_flattenEnv out)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FULL_LIFT_RAW THEN EXISTS_TAC `fe:source_full_env` THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[SOURCE_DEFN_RESULT_GEOMETRY];
    ASM_MESON_TAC[SOURCE_FUELED_HISTORY_DEFINITION_INSTALLED]]);;
let SOURCE_FUELED_FULL_OPAQUE = prove
 (`!S cval fe out mode fuel pins cv value blocks.
   SetTheory S /\ source_containerHistoryInstalledState S(source_flattenEnv fe)cval blocks /\
   source_verifiedChecks mode /\
   source_checkFullDecl(source_pureKnot mode fuel)pins fe(DeclOpaque cv value)=INR out ==>
   source_containerHistoryInstalledState S(source_flattenEnv out)
    (extend_cval(cv_name cv)(source_valueReading S cval(source_flattenEnv fe)value)cval)blocks`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_runtimeIotaShape(source_flattenEnv out)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FUELED_INSTALLED_RUNTIME];ALL_TAC] THEN
  MP_TAC(ASSUME `source_checkFullDecl(source_pureKnot mode fuel)pins fe(DeclOpaque cv value)=INR out`) THEN REWRITE_TAC[SOURCE_CHECK_FULL_DECL] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_checkOpaqueStage(source_pureKnot mode fuel)(source_flattenEnv fe)cv value=INR(source_flattenEnv out)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FULL_LIFT_RAW THEN EXISTS_TAC `fe:source_full_env` THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[SOURCE_OPAQUE_RESULT_GEOMETRY];
    ASM_MESON_TAC[SOURCE_FUELED_HISTORY_OPAQUE_INSTALLED]]);;
let SOURCE_FUELED_FULL_THEOREM = prove
 (`!S cval fe out mode fuel pins cv value blocks.
   SetTheory S /\ source_containerHistoryInstalledState S(source_flattenEnv fe)cval blocks /\
   source_verifiedChecks mode /\
   source_checkFullDecl(source_pureKnot mode fuel)pins fe(DeclThm cv value)=INR out ==>
   source_containerHistoryInstalledState S(source_flattenEnv out)
    (extend_cval(cv_name cv)(source_valueReading S cval(source_flattenEnv fe)value)cval)blocks`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_runtimeIotaShape(source_flattenEnv out)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FUELED_INSTALLED_RUNTIME];ALL_TAC] THEN
  MP_TAC(ASSUME `source_checkFullDecl(source_pureKnot mode fuel)pins fe(DeclThm cv value)=INR out`) THEN REWRITE_TAC[SOURCE_CHECK_FULL_DECL] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_bind(source_checkConstantVal(source_pureKnot mode fuel)(source_flattenEnv fe)cv)
   (\unused. source_checkThmVal(source_pureKnot mode fuel)(source_flattenEnv fe)cv value)=INR(source_flattenEnv out)` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_FULL_LIFT_RAW THEN EXISTS_TAC `fe:source_full_env` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SOURCE_BIND_SUCCESS] THEN MESON_TAC[SOURCE_THM_RESULT_GEOMETRY];
    REWRITE_TAC[SOURCE_BIND_SUCCESS] THEN DISCH_THEN(X_CHOOSE_THEN `unused:bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `source_checkConstantVal(source_pureKnot mode fuel)(source_flattenEnv fe)cv=INR T` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_UNIT];
      ASM_MESON_TAC[SOURCE_FUELED_HISTORY_THEOREM_INSTALLED]]]);;
let source_fueled_full_values_theorems=[
 "SOURCE_FUELED_FULL_DEFINITION",SOURCE_FUELED_FULL_DEFINITION;
 "SOURCE_FUELED_FULL_OPAQUE",SOURCE_FUELED_FULL_OPAQUE;
 "SOURCE_FUELED_FULL_THEOREM",SOURCE_FUELED_FULL_THEOREM];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FUELED FULL VALUE DECLARATIONS VERIFIED] %s\n%!" name)source_fueled_full_values_theorems;;
