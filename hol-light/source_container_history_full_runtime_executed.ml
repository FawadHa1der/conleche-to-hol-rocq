(* Source-only same-statement consumers of concrete declaration executions.
   Original contracts and previous drafts are preserved byte-for-byte. *)
open Con_leche;;
open Source_context_exact;;
open Source_container_history_full_runtime_obligations;;
open Source_container_history_installed_state;;
open Source_container_history_state;;
open Source_container_recursor_history;;
open Source_container_history_full_values;;
open Source_container_history_value_installation;;
open Source_basis_container_state;;
open Source_quotient_stage;;
let SOURCE_CONTAINER_HISTORY_FULL_QUOTIENT_EXECUTED = prove
 (`!kind cv S cval fe out r pins blocks.
   SetTheory S /\ source_containerHistoryInstalledState S(source_flattenEnv fe)cval blocks /\
   source_checkFullDecl r pins fe(DeclQuot kind cv)=INR out ==>
   source_containerHistoryInstalledState S(source_flattenEnv out)(source_quotientReading kind S cval)blocks`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`pins:nat_pin_set list`;`fe:source_full_env`;
    `kind:quot_kind`;`cv:constant_val`;`out:source_full_env`]SOURCE_FULL_QUOTIENT_EXECUTED_BRANCHES) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(DISJ_CASES_THEN STRIP_ASSUME_TAC)) THENL
   [ASM_REWRITE_TAC[SOURCE_QUOTIENT_READING] THEN
    MP_TAC(SPECL[`BasisQuot`;`S:st_ops`;`cval:kname->(kname->num)->V`;
      `source_flattenEnv fe`;`source_flattenEnv out`;`blocks:source_lfp_datum list`]
      SOURCE_CONTAINER_HISTORY_INSTALLED_BASIS) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
    REWRITE_TAC[SOURCE_BASIS_CONTAINER_DATA;distinctness "basis_kind"];
    ASM_REWRITE_TAC[SOURCE_QUOTIENT_READING]]);;
let SOURCE_CONTAINER_HISTORY_FULL_DEFINITION_EXECUTED = prove
 (`!S cval fe out mode pins cv value hint ds blocks.
   SetTheory S /\ source_containerHistoryInstalledState S(source_flattenEnv fe)cval blocks /\
   source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR fe /\
   source_checkFullDecl(source_core mode)pins fe(DeclDefn cv value hint)=INR out ==>
   source_containerHistoryInstalledState S(source_flattenEnv out)
    (extend_cval(cv_name cv)(source_valueReading S cval(source_flattenEnv fe)value)cval)blocks`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_runtimeIotaShape(source_flattenEnv out)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`ds:kdeclaration list`;`pins:nat_pin_set list`;`fe:source_full_env`;
      `mode:source_mode`;`DeclDefn cv value hint`;`out:source_full_env`]
      SOURCE_CONTAINER_HISTORY_FULL_DECL_RUNTIME) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]];ALL_TAC] THEN
  MP_TAC(SPECL[`source_core mode`;`pins:nat_pin_set list`;`fe:source_full_env`;`cv:constant_val`;
    `value:kexpr`;`hint:reducibility_hint`;`out:source_full_env`]SOURCE_FULL_NATIVE_DEFINITION_EXECUTED_RUN) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`source_flattenEnv fe`;`mode:source_mode`;
    `pins:nat_pin_set list`;`cv:constant_val`;`value:kexpr`;`hint:reducibility_hint`;
    `source_flattenEnv out`;`blocks:source_lfp_datum list`]SOURCE_CONTAINER_HISTORY_DEFINITION_INSTALLED) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]]);;
let SOURCE_FULL_QUOTIENT_RECURSOR_ALTERNATIVES = prove
 (`!kind cv S cval fe out r pins blocks.
   SetTheory S /\ source_containerHistoryInstalledState S(source_flattenEnv fe)cval blocks /\
   source_checkFullDecl r pins fe(DeclQuot kind cv)=INR out ==>
   !c rv mi rp rules. Env_find(source_flattenEnv out)c=SOME(CIRec rv mi rp rules) ==>
   rules=[] \/
   (c=natRecName /\ NatInterpretation S(source_flattenEnv out)(source_quotientReading kind S cval)) \/
   (c=eqRecName /\ EqInterpretation S(source_flattenEnv out)(source_quotientReading kind S cval)) \/
   (c=quotLiftName /\ QuotInterpretation S(source_flattenEnv out)(source_quotientReading kind S cval) /\
     Env_find(source_flattenEnv out)eqName=SOME eqCI) \/
   (c=quotIndName /\ QuotInterpretation S(source_flattenEnv out)(source_quotientReading kind S cval)) \/
   source_containerGeneratedHistory S(source_quotientReading kind S cval)(source_flattenEnv out)c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL SOURCE_CONTAINER_HISTORY_FULL_QUOTIENT_EXECUTED) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CONTAINER_HISTORY_INSTALLED_STATE;SOURCE_CONTAINER_HISTORY_STATE;
    SOURCE_CONTAINER_RECURSOR_HISTORY_STATE] THEN MESON_TAC[]);;
let source_container_history_full_runtime_executed_theorems=[
 "SOURCE_CONTAINER_HISTORY_FULL_QUOTIENT_EXECUTED",SOURCE_CONTAINER_HISTORY_FULL_QUOTIENT_EXECUTED;
 "SOURCE_CONTAINER_HISTORY_FULL_DEFINITION_EXECUTED",SOURCE_CONTAINER_HISTORY_FULL_DEFINITION_EXECUTED;
 "SOURCE_FULL_QUOTIENT_RECURSOR_ALTERNATIVES",SOURCE_FULL_QUOTIENT_RECURSOR_ALTERNATIVES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FULL RUNTIME EXECUTED VERIFIED] %s\n%!" name)
 source_container_history_full_runtime_executed_theorems;;
