(* Actual successful value declarations preserve the complete static state
   and native-safe recursor history. Source checker soundness is derived
   from the incoming native history, with no external service assumption. *)
open Con_leche;;
open Source_fueled_core;;
open Source_trust_stage;;
open Source_nat_definition_stage;;
open Source_nat_structural;;
open Source_nat_availability;;
open Source_reduce_persistence;;
open Source_value_install;;
open Source_value_scope;;
open Source_nat_wf_certified_install;;
open Source_decl_native;;
open Source_axiom_persistence;;
open Source_structure_declarations;;
open Source_builtin_state_values;;
open Source_container_history_services;;
open Source_container_history_state;;
open Source_history_static_state;;
open Source_container_history_fresh;;
open Source_eta_build_fresh_noneta;;
open Source_declaration_checks;;
let SOURCE_FUELED_HISTORY_DEFINITION_STATIC = prove
 (`!S cval env mode fuel pins cv value hint out. SetTheory S /\ source_containerHistoryState S cval env /\ source_verifiedChecks mode /\
   source_checkDefnNative(source_pureKnot mode fuel)pins env cv value hint=INR out ==>
   source_historyStaticState S(extend_cval(cv_name cv)(source_valueReading S cval env value)cval)out /\
   source_containerRecursorHistoryState S(extend_cval(cv_name cv)(source_valueReading S cval env value)cval)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!phi. source_callsSound S cval env phi(source_pureKnot mode fuel)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FUELED_HISTORY_CALLS];ALL_TAC] THEN
  UNDISCH_TAC `source_containerHistoryState S cval env` THEN REWRITE_TAC[SOURCE_CONTAINER_HISTORY_STATE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_checkConstantVal(source_pureKnot mode fuel)env cv=INR T /\
   source_checkDefnVal(source_pureKnot mode fuel)env cv value hint=INR out` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_DEFN_NATIVE_RUN;SOURCE_DEFN_STRUCTURAL_RUN];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_HISTORY_STATIC_STATE] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_DEFN_NATIVE_MODEL];
    ASM_MESON_TAC[SOURCE_DEFN_NATIVE_MODEL];
    ASM_MESON_TAC[SOURCE_NATIVE_CERTIFIED_DEFINITION];
    ASM_MESON_TAC[SOURCE_NATIVE_CERTIFIED_DEFINITION];
    ASM_MESON_TAC[SOURCE_DEFN_REDUCE_INVARIANT];
    ASM_MESON_TAC[SOURCE_STRUCTURE_DEFN_NATIVE];
    SUBGOAL_THEN `out=MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env)` SUBST1_TAC THENL
     [ASM_MESON_TAC[SOURCE_CHECK_DEFN_RUN];
      MATCH_MP_TAC SOURCE_NAT_GUARDED_CONS THEN MAP_EVERY EXISTS_TAC[`source_pureKnot mode fuel`;`cv:constant_val`] THEN
      ASM_REWRITE_TAC[ci_name;toConstantVal]];
    SUBGOAL_THEN `out=MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env)` SUBST1_TAC THENL
     [ASM_MESON_TAC[SOURCE_CHECK_DEFN_RUN];
      MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIDefn cv value hint`;
       `source_valueReading S cval env value`]SOURCE_ETA_BUILD_VALUES_FRESH_NONETA) THEN
      ASM_REWRITE_TAC[ci_name;toConstantVal;distinctness "constant_info"] THEN
      ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_RUN]];
    SUBGOAL_THEN `out=MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env)` SUBST1_TAC THENL
     [ASM_MESON_TAC[SOURCE_CHECK_DEFN_RUN];
      MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIDefn cv value hint`;
       `source_valueReading S cval env value`]SOURCE_CONTAINER_RECURSOR_HISTORY_FRESH) THEN
      ASM_REWRITE_TAC[ci_name;toConstantVal;distinctness "constant_info"] THEN
      ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_RUN]]]);;

let SOURCE_FUELED_HISTORY_OPAQUE_STATIC = prove
 (`!S cval env mode fuel cv value out. SetTheory S /\ source_containerHistoryState S cval env /\ source_verifiedChecks mode /\
   source_checkOpaqueStage(source_pureKnot mode fuel)env cv value=INR out ==>
   source_historyStaticState S(extend_cval(cv_name cv)(source_valueReading S cval env value)cval)out /\
   source_containerRecursorHistoryState S(extend_cval(cv_name cv)(source_valueReading S cval env value)cval)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!phi. source_callsSound S cval env phi(source_pureKnot mode fuel)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FUELED_HISTORY_CALLS];ALL_TAC] THEN
  UNDISCH_TAC `source_containerHistoryState S cval env` THEN REWRITE_TAC[SOURCE_CONTAINER_HISTORY_STATE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_checkConstantVal(source_pureKnot mode fuel)env cv=INR T /\
   source_checkOpaqueVal(source_pureKnot mode fuel)env cv value=INR out` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECK_OPAQUE_STAGE_RUN];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_HISTORY_STATIC_STATE] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECK_OPAQUE_STAGE_MODEL];
    ASM_MESON_TAC[SOURCE_CHECK_OPAQUE_STAGE_MODEL];
    ASM_MESON_TAC[SOURCE_OPAQUE_STAGE_NATIVE];
    ASM_MESON_TAC[SOURCE_OPAQUE_STAGE_NATIVE];
    ASM_MESON_TAC[SOURCE_REDUCE_INVARIANT_OPAQUE];
    ASM_MESON_TAC[SOURCE_STRUCTURE_OPAQUE];
    SUBGOAL_THEN `out=MK_env(CONS(CIAxiom cv)(env_consts env))(env_tables env)` SUBST1_TAC THENL
     [ASM_MESON_TAC[SOURCE_CHECK_OPAQUE_RUN];
      MATCH_MP_TAC SOURCE_NAT_GUARDED_CONS THEN MAP_EVERY EXISTS_TAC[`source_pureKnot mode fuel`;`cv:constant_val`] THEN
      ASM_REWRITE_TAC[ci_name;toConstantVal]];
    SUBGOAL_THEN `out=MK_env(CONS(CIAxiom cv)(env_consts env))(env_tables env)` SUBST1_TAC THENL
     [ASM_MESON_TAC[SOURCE_CHECK_OPAQUE_RUN];
      MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIAxiom cv`;
       `source_valueReading S cval env value`]SOURCE_ETA_BUILD_VALUES_FRESH_NONETA) THEN
      ASM_REWRITE_TAC[ci_name;toConstantVal;distinctness "constant_info"] THEN
      ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_RUN]];
    SUBGOAL_THEN `out=MK_env(CONS(CIAxiom cv)(env_consts env))(env_tables env)` SUBST1_TAC THENL
     [ASM_MESON_TAC[SOURCE_CHECK_OPAQUE_RUN];
      MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIAxiom cv`;
       `source_valueReading S cval env value`]SOURCE_CONTAINER_RECURSOR_HISTORY_FRESH) THEN
      ASM_REWRITE_TAC[ci_name;toConstantVal;distinctness "constant_info"] THEN
      ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_RUN]]]);;

let SOURCE_FUELED_HISTORY_THEOREM_STATIC = prove
 (`!S cval env mode fuel cv value out. SetTheory S /\ source_containerHistoryState S cval env /\ source_verifiedChecks mode /\
   source_checkConstantVal(source_pureKnot mode fuel)env cv=INR T /\ source_checkThmVal(source_pureKnot mode fuel)env cv value=INR out ==>
   source_historyStaticState S(extend_cval(cv_name cv)(source_valueReading S cval env value)cval)out /\
   source_containerRecursorHistoryState S(extend_cval(cv_name cv)(source_valueReading S cval env value)cval)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!phi. source_callsSound S cval env phi(source_pureKnot mode fuel)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FUELED_HISTORY_CALLS];ALL_TAC] THEN
  UNDISCH_TAC `source_containerHistoryState S cval env` THEN REWRITE_TAC[SOURCE_CONTAINER_HISTORY_STATE] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_HISTORY_STATIC_STATE] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_THEOREM_INSTALL];
    ASM_MESON_TAC[SOURCE_SCOPE_THEOREM];
    ASM_MESON_TAC[SOURCE_THEOREM_STAGE_NATIVE];
    ASM_MESON_TAC[SOURCE_THEOREM_STAGE_NATIVE];
    ASM_MESON_TAC[SOURCE_THEOREM_REDUCE_INVARIANT];
    ASM_MESON_TAC[SOURCE_STRUCTURE_THEOREM];
    SUBGOAL_THEN `out=MK_env(CONS(CIThm cv)(env_consts env))(env_tables env)` SUBST1_TAC THENL
     [ASM_MESON_TAC[SOURCE_CHECK_THEOREM_RUN];
      MATCH_MP_TAC SOURCE_NAT_GUARDED_CONS THEN MAP_EVERY EXISTS_TAC[`source_pureKnot mode fuel`;`cv:constant_val`] THEN
      ASM_REWRITE_TAC[ci_name;toConstantVal]];
    SUBGOAL_THEN `out=MK_env(CONS(CIThm cv)(env_consts env))(env_tables env)` SUBST1_TAC THENL
     [ASM_MESON_TAC[SOURCE_CHECK_THEOREM_RUN];
      MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIThm cv`;
       `source_valueReading S cval env value`]SOURCE_ETA_BUILD_VALUES_FRESH_NONETA) THEN
      ASM_REWRITE_TAC[ci_name;toConstantVal;distinctness "constant_info"] THEN
      ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_RUN]];
    SUBGOAL_THEN `out=MK_env(CONS(CIThm cv)(env_consts env))(env_tables env)` SUBST1_TAC THENL
     [ASM_MESON_TAC[SOURCE_CHECK_THEOREM_RUN];
      MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIThm cv`;
       `source_valueReading S cval env value`]SOURCE_CONTAINER_RECURSOR_HISTORY_FRESH) THEN
      ASM_REWRITE_TAC[ci_name;toConstantVal;distinctness "constant_info"] THEN
      ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_RUN]]]);;

let source_fueled_history_value_static_theorems=[
 "SOURCE_FUELED_HISTORY_DEFINITION_STATIC",SOURCE_FUELED_HISTORY_DEFINITION_STATIC;
 "SOURCE_FUELED_HISTORY_OPAQUE_STATIC",SOURCE_FUELED_HISTORY_OPAQUE_STATIC;
 "SOURCE_FUELED_HISTORY_THEOREM_STATIC",SOURCE_FUELED_HISTORY_THEOREM_STATIC];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FUELED NATIVE HISTORY VALUES VERIFIED] %s\n%!" name)source_fueled_history_value_static_theorems;;
