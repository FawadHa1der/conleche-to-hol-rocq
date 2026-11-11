(* Actual successful value checks construct the next complete primitive
   checker state. Lower-call soundness comes from the incoming state. *)
open Con_leche;;
open Source_value_install;;
open Source_value_scope;;
open Source_nat_wf_certified_install;;
open Source_decl_native;;
open Source_axiom_persistence;;
open Source_structure_declarations;;
open Source_builtin_declarations;;
open Source_builtin_state;;
let SOURCE_CHECKED_CONS_GROWTH = prove
 (`!r env cv ci. source_checkConstantVal r env cv=INR T /\ ci_name ci=cv_name cv ==>
   source_lookupGrowth env(MK_env(CONS ci(env_consts env))(env_tables env))`,
  MESON_TAC[SOURCE_CHECK_CONSTANT_RUN;SOURCE_LOOKUP_GROWTH_FRESH]);;
let SOURCE_BUILTIN_STATE_DEFINITION = prove
 (`!S cval env mode fuel pins cv value hint out. SetTheory S /\ source_builtinState S cval env /\ source_verifiedChecks mode /\
   source_checkDefnNative(source_pureKnot mode fuel)pins env cv value hint=INR out ==>
   source_builtinState S(extend_cval(cv_name cv)(source_valueReading S cval env value)cval)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!phi. source_callsSound S cval env phi(source_pureKnot mode fuel)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BUILTIN_STATE_KNOT];ALL_TAC] THEN
  UNDISCH_TAC `source_builtinState S cval env` THEN REWRITE_TAC[SOURCE_BUILTIN_STATE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_checkConstantVal(source_pureKnot mode fuel)env cv=INR T /\
   source_checkDefnVal(source_pureKnot mode fuel)env cv value hint=INR out` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_DEFN_NATIVE_RUN;SOURCE_DEFN_STRUCTURAL_RUN];ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_DEFN_NATIVE_MODEL];
    ASM_MESON_TAC[SOURCE_DEFN_NATIVE_MODEL];
    ASM_MESON_TAC[SOURCE_NATIVE_CERTIFIED_DEFINITION];
    ASM_MESON_TAC[SOURCE_NATIVE_CERTIFIED_DEFINITION];
    ASM_MESON_TAC[SOURCE_DEFN_REDUCE_INVARIANT];
    ASM_MESON_TAC[SOURCE_STRUCTURE_DEFN_NATIVE];
    ASM_MESON_TAC[SOURCE_BUILTIN_DEFN_NATIVE];
    MATCH_MP_TAC SOURCE_NAT_LITERAL_GROWTH THEN EXISTS_TAC `env:kenv` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `out=MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env)` SUBST1_TAC THENL
     [ASM_MESON_TAC[SOURCE_CHECK_DEFN_RUN];
      MATCH_MP_TAC SOURCE_CHECKED_CONS_GROWTH THEN MAP_EVERY EXISTS_TAC[`source_pureKnot mode fuel`;`cv:constant_val`] THEN
      ASM_REWRITE_TAC[ci_name;toConstantVal]]]);;
let SOURCE_BUILTIN_STATE_OPAQUE = prove
 (`!S cval env mode fuel cv value out. SetTheory S /\ source_builtinState S cval env /\ source_verifiedChecks mode /\
   source_checkOpaqueStage(source_pureKnot mode fuel)env cv value=INR out ==>
   source_builtinState S(extend_cval(cv_name cv)(source_valueReading S cval env value)cval)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!phi. source_callsSound S cval env phi(source_pureKnot mode fuel)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BUILTIN_STATE_KNOT];ALL_TAC] THEN
  UNDISCH_TAC `source_builtinState S cval env` THEN REWRITE_TAC[SOURCE_BUILTIN_STATE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_checkConstantVal(source_pureKnot mode fuel)env cv=INR T /\
   source_checkOpaqueVal(source_pureKnot mode fuel)env cv value=INR out` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECK_OPAQUE_STAGE_RUN];ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECK_OPAQUE_STAGE_MODEL];
    ASM_MESON_TAC[SOURCE_CHECK_OPAQUE_STAGE_MODEL];
    ASM_MESON_TAC[SOURCE_OPAQUE_STAGE_NATIVE];
    ASM_MESON_TAC[SOURCE_OPAQUE_STAGE_NATIVE];
    ASM_MESON_TAC[SOURCE_REDUCE_INVARIANT_OPAQUE];
    ASM_MESON_TAC[SOURCE_STRUCTURE_OPAQUE];
    ASM_MESON_TAC[SOURCE_BUILTIN_OPAQUE];
    MATCH_MP_TAC SOURCE_NAT_LITERAL_GROWTH THEN EXISTS_TAC `env:kenv` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `out=MK_env(CONS(CIAxiom cv)(env_consts env))(env_tables env)` SUBST1_TAC THENL
     [ASM_MESON_TAC[SOURCE_CHECK_OPAQUE_RUN];
      MATCH_MP_TAC SOURCE_CHECKED_CONS_GROWTH THEN MAP_EVERY EXISTS_TAC[`source_pureKnot mode fuel`;`cv:constant_val`] THEN
      ASM_REWRITE_TAC[ci_name;toConstantVal]]]);;
let SOURCE_BUILTIN_STATE_THEOREM = prove
 (`!S cval env mode fuel cv value out. SetTheory S /\ source_builtinState S cval env /\ source_verifiedChecks mode /\
   source_checkConstantVal(source_pureKnot mode fuel)env cv=INR T /\ source_checkThmVal(source_pureKnot mode fuel)env cv value=INR out ==>
   source_builtinState S(extend_cval(cv_name cv)(source_valueReading S cval env value)cval)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!phi. source_callsSound S cval env phi(source_pureKnot mode fuel)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BUILTIN_STATE_KNOT];ALL_TAC] THEN
  UNDISCH_TAC `source_builtinState S cval env` THEN REWRITE_TAC[SOURCE_BUILTIN_STATE] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_THEOREM_INSTALL];
    ASM_MESON_TAC[SOURCE_SCOPE_THEOREM];
    ASM_MESON_TAC[SOURCE_THEOREM_STAGE_NATIVE];
    ASM_MESON_TAC[SOURCE_THEOREM_STAGE_NATIVE];
    ASM_MESON_TAC[SOURCE_THEOREM_REDUCE_INVARIANT];
    ASM_MESON_TAC[SOURCE_STRUCTURE_THEOREM];
    ASM_MESON_TAC[SOURCE_BUILTIN_THEOREM];
    MATCH_MP_TAC SOURCE_NAT_LITERAL_GROWTH THEN EXISTS_TAC `env:kenv` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `out=MK_env(CONS(CIThm cv)(env_consts env))(env_tables env)` SUBST1_TAC THENL
     [ASM_MESON_TAC[SOURCE_CHECK_THEOREM_RUN];
      MATCH_MP_TAC SOURCE_CHECKED_CONS_GROWTH THEN MAP_EVERY EXISTS_TAC[`source_pureKnot mode fuel`;`cv:constant_val`] THEN
      ASM_REWRITE_TAC[ci_name;toConstantVal]]]);;
let source_builtin_state_values_theorems = [
 "SOURCE_CHECKED_CONS_GROWTH",SOURCE_CHECKED_CONS_GROWTH;
 "SOURCE_BUILTIN_STATE_DEFINITION",SOURCE_BUILTIN_STATE_DEFINITION;
 "SOURCE_BUILTIN_STATE_OPAQUE",SOURCE_BUILTIN_STATE_OPAQUE;
 "SOURCE_BUILTIN_STATE_THEOREM",SOURCE_BUILTIN_STATE_THEOREM];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BUILTIN STATE VALUES VERIFIED] %s\n%!" name)source_builtin_state_values_theorems;;
