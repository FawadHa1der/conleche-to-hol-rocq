(* Primitive basis rules and ordinary declarations preserve the stored eta
   evidence; standard/trust axioms follow the same common source guards. *)
open Con_leche;;
open Source_resolution_eta_block;;
let SOURCE_BASIS_INFOS_ETA = prove
 (`!kind support. ALL(source_infoEtaGuard support)(source_basisDeclarations kind)`,
  MATCH_MP_TAC basis_kind_INDUCT THEN REPEAT CONJ_TAC THEN GEN_TAC THEN
  REWRITE_TAC[SOURCE_BASIS_DECLARATIONS;ALL;SOURCE_INFO_NONREC_ETA;SOURCE_INFO_REC_ETA;
    eqCI;e_reflRaw;e_recRaw;n_natRaw;n_zeroRaw;n_succRaw;n_recRaw;emptyCI;falseCI;
    z_emptyRec;z_falseRec;z_recRaw;q_raw;q_mkRaw;q_liftRaw;q_indRaw;q_soundRaw;
    SOURCE_RULE_ETA_GUARD;rr_eta;MK_rec_rule]);;
let SOURCE_BASIS_INSTALLED_ETA = prove
 (`!ds support env. source_storedEtaGuards support env /\ ALL(source_infoEtaGuard support)ds ==>
   source_storedEtaGuards support(source_basisInstalled ds env)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_BASIS_INSTALLED;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[n_add] THEN MATCH_MP_TAC SOURCE_STORED_ETA_CONS THEN ASM_REWRITE_TAC[]);;
let SOURCE_BASIS_STORED_ETA = prove
 (`!env kind out. source_storedEtaGuards env env /\ source_checkBasis env kind=INR out ==> source_storedEtaGuards out out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_STORED_ETA_GROW THEN EXISTS_TAC `env:kenv` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_BASIS_STAGE_LOOKUP_GROWTH];
    UNDISCH_TAC `source_checkBasis env kind=INR out` THEN REWRITE_TAC[SOURCE_CHECK_BASIS_RUN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_BASIS_INSTALLED_ETA THEN ASM_REWRITE_TAC[SOURCE_BASIS_INFOS_ETA]]);;
let SOURCE_CHECKED_NONREC_STORED_ETA = prove
 (`!r env cv ci. source_storedEtaGuards env env /\ source_checkConstantVal r env cv=INR T /\
   ci_name ci=cv_name cv /\ source_infoEtaGuard env ci ==>
   source_storedEtaGuards(MK_env(CONS ci(env_consts env))(env_tables env))(MK_env(CONS ci(env_consts env))(env_tables env))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_STORED_ETA_GROW THEN EXISTS_TAC `env:kenv` THEN
  ASM_MESON_TAC[SOURCE_CHECKED_CONS_GROWTH;SOURCE_STORED_ETA_CONS]);;
let SOURCE_AXIOM_AFTER_STORED_ETA = prove
 (`!r env cv out. source_storedEtaGuards env env /\ source_checkConstantVal r env cv=INR T /\
   source_checkAxiomAfter env cv=INR out ==> source_storedEtaGuards out out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_AXIOM_AFTER_RUN] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_CHECKED_NONREC_STORED_ETA THEN MAP_EVERY EXISTS_TAC[`r:source_calls`;`cv:constant_val`] THEN
  ASM_REWRITE_TAC[ci_name;toConstantVal;SOURCE_INFO_NONREC_ETA]);;
let SOURCE_DEFINITION_STORED_ETA = prove
 (`!r env cv value hint out. source_storedEtaGuards env env /\ source_checkConstantVal r env cv=INR T /\
   source_checkDefnVal r env cv value hint=INR out ==> source_storedEtaGuards out out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_DEFN_RUN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_CHECKED_NONREC_STORED_ETA THEN MAP_EVERY EXISTS_TAC[`r:source_calls`;`cv:constant_val`] THEN
  ASM_REWRITE_TAC[ci_name;toConstantVal;SOURCE_INFO_NONREC_ETA]);;
let SOURCE_OPAQUE_STORED_ETA = prove
 (`!r env cv value out. source_storedEtaGuards env env /\ source_checkConstantVal r env cv=INR T /\
   source_checkOpaqueVal r env cv value=INR out ==> source_storedEtaGuards out out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_OPAQUE_RUN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_CHECKED_NONREC_STORED_ETA THEN MAP_EVERY EXISTS_TAC[`r:source_calls`;`cv:constant_val`] THEN
  ASM_REWRITE_TAC[ci_name;toConstantVal;SOURCE_INFO_NONREC_ETA]);;
let SOURCE_THEOREM_STORED_ETA = prove
 (`!r env cv value out. source_storedEtaGuards env env /\ source_checkConstantVal r env cv=INR T /\
   source_checkThmVal r env cv value=INR out ==> source_storedEtaGuards out out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_THEOREM_RUN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_CHECKED_NONREC_STORED_ETA THEN MAP_EVERY EXISTS_TAC[`r:source_calls`;`cv:constant_val`] THEN
  ASM_REWRITE_TAC[ci_name;toConstantVal;SOURCE_INFO_NONREC_ETA]);;
let source_resolution_eta_values_theorems=[
 "SOURCE_BASIS_INFOS_ETA",SOURCE_BASIS_INFOS_ETA;
 "SOURCE_BASIS_INSTALLED_ETA",SOURCE_BASIS_INSTALLED_ETA;
 "SOURCE_BASIS_STORED_ETA",SOURCE_BASIS_STORED_ETA;
 "SOURCE_CHECKED_NONREC_STORED_ETA",SOURCE_CHECKED_NONREC_STORED_ETA;
 "SOURCE_AXIOM_AFTER_STORED_ETA",SOURCE_AXIOM_AFTER_STORED_ETA;
 "SOURCE_DEFINITION_STORED_ETA",SOURCE_DEFINITION_STORED_ETA;
 "SOURCE_OPAQUE_STORED_ETA",SOURCE_OPAQUE_STORED_ETA;
 "SOURCE_THEOREM_STORED_ETA",SOURCE_THEOREM_STORED_ETA];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESOLUTION ETA VALUES VERIFIED] %s\n%!" name)source_resolution_eta_values_theorems;;
