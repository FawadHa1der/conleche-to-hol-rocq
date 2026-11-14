(* Common source declaration checks preserve installed eta constructor names. *)
open Con_leche;;
open Source_eta_names_basis;;
let SOURCE_CHECKED_NONREC_ETA_NAMES = prove
 (`!r env cv ci. source_etaNames env env /\ source_checkConstantVal r env cv=INR T /\
   ci_name ci=cv_name cv /\ (!cv caps. ~(ci=CIIndAll cv caps)) ==>
   source_etaNames(MK_env(CONS ci(env_consts env))(env_tables env))(MK_env(CONS ci(env_consts env))(env_tables env))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_ETA_NAMES_NONIND THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_ETA_NAMES_GROW THEN EXISTS_TAC `env:kenv` THEN
  ASM_MESON_TAC[SOURCE_CHECKED_CONS_GROWTH]);;
let SOURCE_AXIOM_AFTER_ETA_NAMES = prove
 (`!r env cv out. source_etaNames env env /\ source_checkConstantVal r env cv=INR T /\
   source_checkAxiomAfter env cv=INR out ==> source_etaNames out out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_AXIOM_AFTER_RUN] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_CHECKED_NONREC_ETA_NAMES THEN MAP_EVERY EXISTS_TAC[`r:source_calls`;`cv:constant_val`] THEN
  ASM_REWRITE_TAC[ci_name;toConstantVal;distinctness "constant_info"]);;
let SOURCE_DEFINITION_ETA_NAMES = prove
 (`!r env cv value hint out. source_etaNames env env /\ source_checkConstantVal r env cv=INR T /\
   source_checkDefnVal r env cv value hint=INR out ==> source_etaNames out out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_DEFN_RUN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_CHECKED_NONREC_ETA_NAMES THEN MAP_EVERY EXISTS_TAC[`r:source_calls`;`cv:constant_val`] THEN
  ASM_REWRITE_TAC[ci_name;toConstantVal;distinctness "constant_info"]);;
let SOURCE_OPAQUE_ETA_NAMES = prove
 (`!r env cv value out. source_etaNames env env /\ source_checkConstantVal r env cv=INR T /\
   source_checkOpaqueVal r env cv value=INR out ==> source_etaNames out out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_OPAQUE_RUN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_CHECKED_NONREC_ETA_NAMES THEN MAP_EVERY EXISTS_TAC[`r:source_calls`;`cv:constant_val`] THEN
  ASM_REWRITE_TAC[ci_name;toConstantVal;distinctness "constant_info"]);;
let SOURCE_THEOREM_ETA_NAMES = prove
 (`!r env cv value out. source_etaNames env env /\ source_checkConstantVal r env cv=INR T /\
   source_checkThmVal r env cv value=INR out ==> source_etaNames out out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_THEOREM_RUN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_CHECKED_NONREC_ETA_NAMES THEN MAP_EVERY EXISTS_TAC[`r:source_calls`;`cv:constant_val`] THEN
  ASM_REWRITE_TAC[ci_name;toConstantVal;distinctness "constant_info"]);;
let source_eta_names_values_theorems=[
 "SOURCE_CHECKED_NONREC_ETA_NAMES",SOURCE_CHECKED_NONREC_ETA_NAMES;
 "SOURCE_AXIOM_AFTER_ETA_NAMES",SOURCE_AXIOM_AFTER_ETA_NAMES;
 "SOURCE_DEFINITION_ETA_NAMES",SOURCE_DEFINITION_ETA_NAMES;
 "SOURCE_OPAQUE_ETA_NAMES",SOURCE_OPAQUE_ETA_NAMES;
 "SOURCE_THEOREM_ETA_NAMES",SOURCE_THEOREM_ETA_NAMES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE ETA NAMES VALUES VERIFIED] %s\n%!" name)source_eta_names_values_theorems;;
