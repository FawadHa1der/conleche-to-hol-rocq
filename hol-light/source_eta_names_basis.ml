(* Exact primitive basis declarations have no structure-eta flag; their
   source freshness checks preserve every previously installed reference. *)
open Con_leche;;
open Source_eta_names;;
let SOURCE_BASIS_NO_ETA = prove
 (`!kind. ALL(\ci. !cv caps. ci=CIIndAll cv caps ==> ~caps_eta caps)(source_basisDeclarations kind)`,
  MATCH_MP_TAC basis_kind_INDUCT THEN
  REWRITE_TAC[SOURCE_BASIS_DECLARATIONS;ALL;eqCI;e_reflRaw;e_recRaw;n_natRaw;n_zeroRaw;n_succRaw;n_recRaw;
    emptyCI;falseCI;z_emptyRec;z_falseRec;z_recRaw;q_raw;q_mkRaw;q_liftRaw;q_indRaw;q_soundRaw;
    injectivity "constant_info";distinctness "constant_info"] THEN MESON_TAC[caps_eta]);;
let SOURCE_BASIS_FOLD_ETA_NAMES = prove
 (`!ds support env. source_etaNames support env /\
   ALL(\ci. !cv caps. ci=CIIndAll cv caps ==> ~caps_eta caps)ds ==>
   source_etaNames support(source_basisInstalled ds env)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_BASIS_INSTALLED;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[n_add] THEN
  MATCH_MP_TAC SOURCE_ETA_NAMES_CONS THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let SOURCE_BASIS_ETA_NAMES = prove
 (`!env kind out. source_etaNames env env /\ source_checkBasis env kind=INR out ==> source_etaNames out out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_BASIS_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_etaNames out env` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ETA_NAMES_GROW THEN EXISTS_TAC `env:kenv` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_BASIS_LOOKUP_GROWTH];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_BASIS_FOLD_ETA_NAMES THEN
  ASM_REWRITE_TAC[SOURCE_BASIS_NO_ETA] THEN ASM_MESON_TAC[]);;
let SOURCE_FRESH_NONIND_ETA_NAMES = prove
 (`!env ci. source_etaNames env env /\ Env_find env(ci_name ci)=NONE /\ (!cv caps. ~(ci=CIIndAll cv caps)) ==>
   source_etaNames(MK_env(CONS ci(env_consts env))(env_tables env))(MK_env(CONS ci(env_consts env))(env_tables env))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_ETA_NAMES_NONIND THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_ETA_NAMES_GROW THEN EXISTS_TAC `env:kenv` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_LOOKUP_GROWTH_FRESH THEN ASM_REWRITE_TAC[]);;
let source_eta_names_basis_theorems=[
 "SOURCE_BASIS_NO_ETA",SOURCE_BASIS_NO_ETA;
 "SOURCE_BASIS_FOLD_ETA_NAMES",SOURCE_BASIS_FOLD_ETA_NAMES;
 "SOURCE_BASIS_ETA_NAMES",SOURCE_BASIS_ETA_NAMES;
 "SOURCE_FRESH_NONIND_ETA_NAMES",SOURCE_FRESH_NONIND_ETA_NAMES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE ETA NAMES BASIS VERIFIED] %s\n%!" name)source_eta_names_basis_theorems;;
