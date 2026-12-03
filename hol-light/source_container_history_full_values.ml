(* The actual accepted prefix and full declaration branch supply runtime
   metadata and preserve native history through ordinary value declarations. *)
open Con_leche;;
open Source_block_formers;;
open Source_inference;;
open Source_lambda;;
open Source_result_geometry;;
open Source_full_models;;
open Source_full_dispatch;;
open Source_runtime_iota_shape;;
open Source_container_history_value_installation;;
let SOURCE_CONTAINER_HISTORY_FULL_DECL_RUNTIME = prove
 (`!ds pins fe mode decl out.
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR fe /\
   source_checkFullDecl(source_core mode)pins fe decl=INR out ==>
   source_runtimeIotaShape(source_flattenEnv out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_ACCEPTED_RUNTIME_IOTA_SHAPE THEN
  MAP_EVERY EXISTS_TAC[`APPEND(ds:kdeclaration list)[decl]`;`source_core mode`;`pins:nat_pin_set list`] THEN
  ASM_REWRITE_TAC[SOURCE_FULL_FOLD_APPEND;SOURCE_CHECK_FULL_FOLD;SOURCE_BIND_INR]);;
let SOURCE_CONTAINER_HISTORY_FULL_DEFINITION = prove
 (`!S cval fe out mode pins cv value hint ds blocks.
   SetTheory S /\ source_containerHistoryInstalledState S(source_flattenEnv fe)cval blocks /\
   source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR fe /\
   source_checkFullDecl(source_core mode)pins fe(DeclDefn cv value hint)=INR out ==>
   source_containerHistoryInstalledState S(source_flattenEnv out)
    (extend_cval(cv_name cv)(source_valueReading S cval(source_flattenEnv fe)value)cval)blocks`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_runtimeIotaShape(source_flattenEnv out)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_FULL_DECL_RUNTIME];ALL_TAC] THEN
  MP_TAC(ASSUME `source_checkFullDecl(source_core mode)pins fe(DeclDefn cv value hint)=INR out`) THEN REWRITE_TAC[SOURCE_CHECK_FULL_DECL] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_checkDefnNative(source_core mode)pins(source_flattenEnv fe)cv value hint=INR(source_flattenEnv out)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FULL_LIFT_RAW THEN EXISTS_TAC `fe:source_full_env` THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[SOURCE_DEFN_RESULT_GEOMETRY];
    ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_DEFINITION_INSTALLED]]);;
let SOURCE_CONTAINER_HISTORY_FULL_OPAQUE = prove
 (`!S cval fe out mode pins cv value ds blocks.
   SetTheory S /\ source_containerHistoryInstalledState S(source_flattenEnv fe)cval blocks /\
   source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR fe /\
   source_checkFullDecl(source_core mode)pins fe(DeclOpaque cv value)=INR out ==>
   source_containerHistoryInstalledState S(source_flattenEnv out)
    (extend_cval(cv_name cv)(source_valueReading S cval(source_flattenEnv fe)value)cval)blocks`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_runtimeIotaShape(source_flattenEnv out)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_FULL_DECL_RUNTIME];ALL_TAC] THEN
  MP_TAC(ASSUME `source_checkFullDecl(source_core mode)pins fe(DeclOpaque cv value)=INR out`) THEN REWRITE_TAC[SOURCE_CHECK_FULL_DECL] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_checkOpaqueStage(source_core mode)(source_flattenEnv fe)cv value=INR(source_flattenEnv out)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FULL_LIFT_RAW THEN EXISTS_TAC `fe:source_full_env` THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[SOURCE_OPAQUE_RESULT_GEOMETRY];
    ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_OPAQUE_INSTALLED]]);;
let SOURCE_CONTAINER_HISTORY_FULL_THEOREM = prove
 (`!S cval fe out mode pins cv value ds blocks.
   SetTheory S /\ source_containerHistoryInstalledState S(source_flattenEnv fe)cval blocks /\
   source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR fe /\
   source_checkFullDecl(source_core mode)pins fe(DeclThm cv value)=INR out ==>
   source_containerHistoryInstalledState S(source_flattenEnv out)
    (extend_cval(cv_name cv)(source_valueReading S cval(source_flattenEnv fe)value)cval)blocks`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_runtimeIotaShape(source_flattenEnv out)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_FULL_DECL_RUNTIME];ALL_TAC] THEN
  MP_TAC(ASSUME `source_checkFullDecl(source_core mode)pins fe(DeclThm cv value)=INR out`) THEN REWRITE_TAC[SOURCE_CHECK_FULL_DECL] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_bind(source_checkConstantVal(source_core mode)(source_flattenEnv fe)cv)
   (\unused. source_checkThmVal(source_core mode)(source_flattenEnv fe)cv value)=INR(source_flattenEnv out)` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_FULL_LIFT_RAW THEN EXISTS_TAC `fe:source_full_env` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SOURCE_BIND_SUCCESS] THEN MESON_TAC[SOURCE_THM_RESULT_GEOMETRY];
    REWRITE_TAC[SOURCE_BIND_SUCCESS] THEN DISCH_THEN(X_CHOOSE_THEN `unused:bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `source_checkConstantVal(source_core mode)(source_flattenEnv fe)cv=INR T` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_UNIT];
      ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_THEOREM_INSTALLED]]]);;
let source_container_history_full_values_theorems=[
 "SOURCE_CONTAINER_HISTORY_FULL_DECL_RUNTIME",SOURCE_CONTAINER_HISTORY_FULL_DECL_RUNTIME;
 "SOURCE_CONTAINER_HISTORY_FULL_DEFINITION",SOURCE_CONTAINER_HISTORY_FULL_DEFINITION;
 "SOURCE_CONTAINER_HISTORY_FULL_OPAQUE",SOURCE_CONTAINER_HISTORY_FULL_OPAQUE;
 "SOURCE_CONTAINER_HISTORY_FULL_THEOREM",SOURCE_CONTAINER_HISTORY_FULL_THEOREM];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NATIVE FULL VALUE DECLARATIONS VERIFIED] %s\n%!" name)source_container_history_full_values_theorems;;
