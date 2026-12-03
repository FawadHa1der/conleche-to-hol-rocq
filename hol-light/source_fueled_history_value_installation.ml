(* Actual ordinary value declarations preserve the complete native-safe
   history and stored-container state. The runtime shape premise is a syntax
   property supplied by the accepted full declaration fold. *)
open Con_leche;;
open Source_fueled_core;;
open Source_fueled_history_value_static;;
open Source_container_history_fresh_companions;;
open Source_container_history_installed_state;;
open Source_container_history_static_bridge;;
open Source_declaration_checks;;
open Source_nat_definition_stage;;
open Source_nat_structural;;
open Source_trust_stage;;
let SOURCE_FUELED_HISTORY_DEFINITION_INSTALLED = prove
 (`!S cval env mode fuel pins cv value hint out blocks.
   SetTheory S /\ source_containerHistoryInstalledState S env cval blocks /\ source_verifiedChecks mode /\
   source_runtimeIotaShape out /\ source_checkDefnNative(source_pureKnot mode fuel)pins env cv value hint=INR out ==>
   source_containerHistoryInstalledState S out
    (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)blocks`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `source_containerHistoryInstalledState S env cval blocks`) THEN
  REWRITE_TAC[SOURCE_CONTAINER_HISTORY_INSTALLED_STATE] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL SOURCE_FUELED_HISTORY_DEFINITION_STATIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  SUBGOAL_THEN `source_checkConstantVal(source_pureKnot mode fuel)env cv=INR T /\ source_checkDefnVal(source_pureKnot mode fuel)env cv value hint=INR out` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_DEFN_NATIVE_RUN;SOURCE_DEFN_STRUCTURAL_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `out=MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env)` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECK_DEFN_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `Env_find env(cv_name cv)=NONE` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_RUN];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`CIDefn cv value hint`;
    `source_valueReading S cval env value`;`blocks:source_lfp_datum list`]
    SOURCE_CONTAINER_HISTORY_FRESH_COMPANIONS) THEN
  ASM_REWRITE_TAC[ci_name;toConstantVal;distinctness "constant_info"] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_CONTAINER_HISTORY_INSTALLED_STATE] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_CONTAINER_HISTORY_FROM_STATIC THEN ASM_REWRITE_TAC[]);;
let SOURCE_FUELED_HISTORY_OPAQUE_INSTALLED = prove
 (`!S cval env mode fuel cv value out blocks.
   SetTheory S /\ source_containerHistoryInstalledState S env cval blocks /\ source_verifiedChecks mode /\
   source_runtimeIotaShape out /\ source_checkOpaqueStage(source_pureKnot mode fuel)env cv value=INR out ==>
   source_containerHistoryInstalledState S out
    (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)blocks`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `source_containerHistoryInstalledState S env cval blocks`) THEN
  REWRITE_TAC[SOURCE_CONTAINER_HISTORY_INSTALLED_STATE] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL SOURCE_FUELED_HISTORY_OPAQUE_STATIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  SUBGOAL_THEN `source_checkConstantVal(source_pureKnot mode fuel)env cv=INR T /\ source_checkOpaqueVal(source_pureKnot mode fuel)env cv value=INR out` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECK_OPAQUE_STAGE_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `out=MK_env(CONS(CIAxiom cv)(env_consts env))(env_tables env)` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECK_OPAQUE_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `Env_find env(cv_name cv)=NONE` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_RUN];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`CIAxiom cv`;
    `source_valueReading S cval env value`;`blocks:source_lfp_datum list`]
    SOURCE_CONTAINER_HISTORY_FRESH_COMPANIONS) THEN
  ASM_REWRITE_TAC[ci_name;toConstantVal;distinctness "constant_info"] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_CONTAINER_HISTORY_INSTALLED_STATE] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_CONTAINER_HISTORY_FROM_STATIC THEN ASM_REWRITE_TAC[]);;
let SOURCE_FUELED_HISTORY_THEOREM_INSTALLED = prove
 (`!S cval env mode fuel cv value out blocks.
   SetTheory S /\ source_containerHistoryInstalledState S env cval blocks /\ source_verifiedChecks mode /\
   source_runtimeIotaShape out /\ source_checkConstantVal(source_pureKnot mode fuel)env cv=INR T /\ source_checkThmVal(source_pureKnot mode fuel)env cv value=INR out ==>
   source_containerHistoryInstalledState S out
    (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)blocks`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `source_containerHistoryInstalledState S env cval blocks`) THEN
  REWRITE_TAC[SOURCE_CONTAINER_HISTORY_INSTALLED_STATE] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL SOURCE_FUELED_HISTORY_THEOREM_STATIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];STRIP_TAC] THEN
  SUBGOAL_THEN `out=MK_env(CONS(CIThm cv)(env_consts env))(env_tables env)` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECK_THEOREM_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `Env_find env(cv_name cv)=NONE` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_RUN];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`CIThm cv`;
    `source_valueReading S cval env value`;`blocks:source_lfp_datum list`]
    SOURCE_CONTAINER_HISTORY_FRESH_COMPANIONS) THEN
  ASM_REWRITE_TAC[ci_name;toConstantVal;distinctness "constant_info"] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_CONTAINER_HISTORY_INSTALLED_STATE] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_CONTAINER_HISTORY_FROM_STATIC THEN ASM_REWRITE_TAC[]);;
let source_fueled_history_value_installation_theorems=[
 "SOURCE_FUELED_HISTORY_DEFINITION_INSTALLED",SOURCE_FUELED_HISTORY_DEFINITION_INSTALLED;
 "SOURCE_FUELED_HISTORY_OPAQUE_INSTALLED",SOURCE_FUELED_HISTORY_OPAQUE_INSTALLED;
 "SOURCE_FUELED_HISTORY_THEOREM_INSTALLED",SOURCE_FUELED_HISTORY_THEOREM_INSTALLED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FUELED NATIVE HISTORY VALUE INSTALLATION VERIFIED] %s\n%!" name)source_fueled_history_value_installation_theorems;;
