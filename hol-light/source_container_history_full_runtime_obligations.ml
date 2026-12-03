(* Source-only execution witnesses for the actual full-declaration branches.
   QType establishes the quotient package; other quotient records are no-ops.
   Native WF certificate checks use the incoming environment and its derived
   checker services. No theorem below assumes those services as a callback. *)
open Con_leche;;
open Source_context_exact;;
open Source_full_dispatch;;
open Source_full_models;;
open Source_result_geometry;;
open Source_quotient_stage;;
open Source_basis_stage;;
open Source_basis_recursors;;
open Source_declaration_checks;;
open Source_nat_definition_stage;;
open Source_nat_structural;;
open Source_nat_wf_accepted;;
open Source_nat_wf_certified_install;;
open Source_container_history_installed_state;;
open Source_container_history_state;;
open Source_container_history_services;;

let SOURCE_FULL_QUOTIENT_EXECUTED_RUN = prove
 (`!r pins fe kind cv out.
   source_checkFullDecl r pins fe(DeclQuot kind cv)=INR out ==>
   source_checkQuotient(source_flattenEnv fe)kind cv=INR(source_flattenEnv out)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_FULL_DECL] THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_FULL_LIFT_RAW THEN EXISTS_TAC `fe:source_full_env` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;MESON_TAC[SOURCE_QUOTIENT_RESULT_GEOMETRY]]);;

let SOURCE_FULL_QUOTIENT_EXECUTED_BRANCHES = prove
 (`!r pins fe kind cv out.
   source_checkFullDecl r pins fe(DeclQuot kind cv)=INR out ==>
   source_quotPinHit kind cv /\
   ((kind=QType /\
     Env_find(source_flattenEnv fe)eqName=SOME eqCI /\
     source_checkBasis(source_flattenEnv fe)BasisQuot=INR(source_flattenEnv out)) \/
    (~(kind=QType) /\ source_flattenEnv out=source_flattenEnv fe))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL SOURCE_FULL_QUOTIENT_EXECUTED_RUN) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CHECK_QUOTIENT_RUN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC) THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISJ1_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CHECK_BASIS_RUN;SOURCE_BASIS_PREREQUISITE];
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

let SOURCE_FULL_QUOTIENT_TYPE_INTERPRETATION = prove
 (`!S cval r pins fe kind cv out.
   source_checkFullDecl r pins fe(DeclQuot kind cv)=INR out /\ kind=QType ==>
   QuotInterpretation S(source_flattenEnv out)(source_quotientReading kind S cval) /\
   Env_find(source_flattenEnv fe)eqName=SOME eqCI /\
   Env_find(source_flattenEnv out)eqName=SOME eqCI`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`pins:nat_pin_set list`;`fe:source_full_env`;
    `kind:quot_kind`;`cv:constant_val`;`out:source_full_env`]SOURCE_FULL_QUOTIENT_EXECUTED_BRANCHES) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`source_flattenEnv fe`;`cval:kname->(kname->num)->V`;
    `source_flattenEnv out`]SOURCE_BASIS_OWN_QUOT) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_QUOTIENT_READING]);;

let SOURCE_FULL_NATIVE_DEFINITION_EXECUTED_RUN = prove
 (`!r pins fe cv value hint out.
   source_checkFullDecl r pins fe(DeclDefn cv value hint)=INR out ==>
   source_checkDefnNative r pins(source_flattenEnv fe)cv value hint=INR(source_flattenEnv out) /\
   source_checkConstantVal r(source_flattenEnv fe)cv=INR T /\
   source_checkDefnVal r(source_flattenEnv fe)cv value hint=INR(source_flattenEnv out) /\
   source_checkStructural r(source_flattenEnv fe)(source_flattenEnv out)(cv_name cv)=INR T /\
   source_flattenEnv out=MK_env(CONS(CIDefn cv value hint)(env_consts(source_flattenEnv fe)))
     (env_tables(source_flattenEnv fe)) /\
   Env_find(source_flattenEnv fe)(cv_name cv)=NONE /\
   (MEM(cv_name cv)source_natWfNames ==>
     source_checkDivModPin r pins(source_flattenEnv fe)(source_flattenEnv out)(cv_name cv)=INR T)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_FULL_DECL] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_checkDefnNative r pins(source_flattenEnv fe)cv value hint=INR(source_flattenEnv out)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FULL_LIFT_RAW THEN EXISTS_TAC `fe:source_full_env` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;MESON_TAC[SOURCE_DEFN_RESULT_GEOMETRY]];ALL_TAC] THEN
  SUBGOAL_THEN `source_checkConstantVal r(source_flattenEnv fe)cv=INR T /\
    source_checkDefnVal r(source_flattenEnv fe)cv value hint=INR(source_flattenEnv out) /\
    source_checkStructural r(source_flattenEnv fe)(source_flattenEnv out)(cv_name cv)=INR T /\
    (MEM(cv_name cv)source_natWfNames ==>
     source_checkDivModPin r pins(source_flattenEnv fe)(source_flattenEnv out)(cv_name cv)=INR T)`
    STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_DEFN_NATIVE_RUN;SOURCE_DEFN_STRUCTURAL_RUN];ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  ASM_MESON_TAC[SOURCE_CHECK_DEFN_RUN;SOURCE_CHECK_CONSTANT_RUN]);;

let SOURCE_HISTORY_FULL_NATIVE_DEFINITION_CERTIFICATES = prove
 (`!S cval fe out mode pins cv value hint blocks.
   SetTheory S /\ source_containerHistoryInstalledState S(source_flattenEnv fe)cval blocks /\
   source_verifiedChecks mode /\
   source_checkFullDecl(source_core mode)pins fe(DeclDefn cv value hint)=INR out ==>
   (!phi. source_callsSound S cval(source_flattenEnv fe)phi(source_core mode)) /\
   source_natCertified S
     (extend_cval(cv_name cv)(source_valueReading S cval(source_flattenEnv fe)value)cval)(source_flattenEnv out) /\
   source_wfCertified S
     (extend_cval(cv_name cv)(source_valueReading S cval(source_flattenEnv fe)value)cval)(source_flattenEnv out) /\
   (MEM(cv_name cv)source_natWfNames ==>
    (?ps. MEM ps pins /\ source_divModPinGuard ps(source_flattenEnv fe)(cv_name cv) /\
     source_divModCertsGuard ps(source_flattenEnv fe)(cv_name cv)value /\
     source_checkTypePins(source_core mode)(source_flattenEnv fe)(source_divModTypePins ps(cv_name cv))=INR T /\
     source_call_defeq(source_core mode)(source_flattenEnv fe)0 value(source_divModDeclPin ps(cv_name cv))=INR T /\
     source_wfCertAccepted(source_core mode)(source_flattenEnv fe)(cv_name cv)value
       (source_divModCertStmts(cv_name cv))(source_divModCertProofs ps(cv_name cv))) /\
    (!phi. ALL(source_wfHolds S
      (extend_cval(cv_name cv)(source_valueReading S cval(source_flattenEnv fe)value)cval)
      (source_flattenEnv out)phi)(source_divModCertStmts(cv_name cv))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (source_context_tactic(fun local -> STRIP_ASSUME_TAC(REWRITE_RULE[SOURCE_CONTAINER_HISTORY_INSTALLED_STATE]
    (local `source_containerHistoryInstalledState S(source_flattenEnv fe)cval blocks`)))) THEN
  SUBGOAL_THEN `!phi. source_callsSound S cval(source_flattenEnv fe)phi(source_core mode)`
    ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SOURCE_CONTAINER_HISTORY_STATE_CORE THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  (source_context_tactic(fun local -> STRIP_ASSUME_TAC(REWRITE_RULE[SOURCE_CONTAINER_HISTORY_STATE]
    (local `source_containerHistoryState S cval(source_flattenEnv fe)`)))) THEN
  MP_TAC(SPECL[`source_core mode`;`pins:nat_pin_set list`;`fe:source_full_env`;`cv:constant_val`;
    `value:kexpr`;`hint:reducibility_hint`;`out:source_full_env`]SOURCE_FULL_NATIVE_DEFINITION_EXECUTED_RUN) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  SUBGOAL_THEN `source_natCertified S
     (extend_cval(cv_name cv)(source_valueReading S cval(source_flattenEnv fe)value)cval)(source_flattenEnv out) /\
   source_wfCertified S
     (extend_cval(cv_name cv)(source_valueReading S cval(source_flattenEnv fe)value)cval)(source_flattenEnv out)`
   STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`source_flattenEnv fe`;`source_core mode`;
      `pins:nat_pin_set list`;`cv:constant_val`;`value:kexpr`;`hint:reducibility_hint`;
      `source_flattenEnv out`]SOURCE_NATIVE_CERTIFIED_DEFINITION) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]];ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN DISCH_TAC THEN CONJ_TAC THENL
   [MP_TAC(SPECL[`source_core mode`;`pins:nat_pin_set list`;`source_flattenEnv fe`;`cv:constant_val`;
      `value:kexpr`;`hint:reducibility_hint`;`source_flattenEnv out`]SOURCE_DEFN_NATIVE_WF_CERTIFICATES) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]];
    X_GEN_TAC `phi:kname->num` THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`source_flattenEnv fe`;`source_core mode`;
      `pins:nat_pin_set list`;`cv:constant_val`;`value:kexpr`;`hint:reducibility_hint`;
      `source_flattenEnv out`;`phi:kname->num`]SOURCE_WF_ACCEPTED_CLAUSES) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]]]);;

let source_container_history_full_runtime_obligations_theorems=[
 "SOURCE_FULL_QUOTIENT_EXECUTED_RUN",SOURCE_FULL_QUOTIENT_EXECUTED_RUN;
 "SOURCE_FULL_QUOTIENT_EXECUTED_BRANCHES",SOURCE_FULL_QUOTIENT_EXECUTED_BRANCHES;
 "SOURCE_FULL_QUOTIENT_TYPE_INTERPRETATION",SOURCE_FULL_QUOTIENT_TYPE_INTERPRETATION;
 "SOURCE_FULL_NATIVE_DEFINITION_EXECUTED_RUN",SOURCE_FULL_NATIVE_DEFINITION_EXECUTED_RUN;
 "SOURCE_HISTORY_FULL_NATIVE_DEFINITION_CERTIFICATES",SOURCE_HISTORY_FULL_NATIVE_DEFINITION_CERTIFICATES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FULL RUNTIME OBLIGATIONS VERIFIED] %s\n%!" name)
 source_container_history_full_runtime_obligations_theorems;;
