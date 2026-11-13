(* The pinned basis has no unchecked external dependency: Quot uses the
   source Eq prerequisite, and every other reference is in its own package. *)
open Con_leche;;
open Source_resolution_block_store;;
let SOURCE_BASIS_INSTALLED_RESOLVED = prove
 (`!ds env n. source_resolved(source_basisInstalled ds env)n <=> MEM n(MAP ci_name ds) \/ source_resolved env n`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_BASIS_INSTALLED;MAP;MEM;n_add;SOURCE_RESOLVED_CONS] THEN MESON_TAC[]);;
let SOURCE_BASIS_NAMES_GROW = prove
 (`!ds env. source_namesGrow env(source_basisInstalled ds env)`,
  REWRITE_TAC[SOURCE_NAMES_GROW;SOURCE_BASIS_INSTALLED_RESOLVED] THEN MESON_TAC[]);;
let SOURCE_BASIS_INSTALLED_STORED = prove
 (`!ds support env. source_storedResolved support env /\ ALL(source_infoResolved support)ds ==>
   source_storedResolved support(source_basisInstalled ds env)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_BASIS_INSTALLED;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[n_add] THEN MATCH_MP_TAC SOURCE_STORED_RESOLVED_CONS THEN ASM_REWRITE_TAC[]);;
let SOURCE_INFO_AXIOM_RESOLVED = prove
 (`!support cv. source_infoResolved support(CIAxiom cv) <=> source_constsResolve support(cv_type cv)`,
  REWRITE_TAC[SOURCE_INFO_RESOLVED;toConstantVal;const_value;distinctness "option";distinctness "constant_info"]);;
let SOURCE_BASIS_INFOS_RESOLVED = prove
 (`!kind env. source_basisPrerequisite env kind ==>
   ALL(source_infoResolved(source_basisInstalled(source_basisDeclarations kind)env))(source_basisDeclarations kind)`,
  MATCH_MP_TAC basis_kind_INDUCT THEN REPEAT CONJ_TAC THEN GEN_TAC THEN
  REWRITE_TAC[SOURCE_BASIS_PREREQUISITE] THEN TRY DISCH_TAC THEN
  REWRITE_TAC[SOURCE_BASIS_DECLARATIONS;ALL;SOURCE_INFO_FORMER_RESOLVED;SOURCE_INFO_CTOR_RESOLVED;SOURCE_INFO_REC_RESOLVED;SOURCE_INFO_AXIOM_RESOLVED;
    eqCI; eqType; e_reflType; e_recType; e_reflRaw; e_recRaw; e_recMotive; e_recMinor; e_ap2; e_ap3; e_eqConst; e_reflConst;
    n_recType; n_natRaw; n_zeroRaw; n_succRaw; n_recRaw; n_natT; n_recMotive; n_recSucc;
    z_recType; emptyCI; falseCI; z_emptyRec; z_falseRec; z_recRaw;
    q_type; q_mkType; q_liftType; q_indType; q_soundType; q_raw; q_mkRaw; q_liftRaw; q_indRaw; q_soundRaw; q_rel; q_liftF; q_liftH; q_indMotive; q_indMinor;
    q_ap2; q_ap3; q_quotConst; q_mkConst; q_eqConst; MK_rec_rule;rr_rhs;
    toConstantVal;const_value;cv_type;distinctness "option";distinctness "constant_info";injectivity "constant_info";
    SOURCE_CONSTS_RESOLVE;SOURCE_BASIS_INSTALLED_RESOLVED;MAP;MEM;ci_name;cv_name;ALL] THEN
  ASM_REWRITE_TAC[SOURCE_RESOLVED;distinctness "option"]);;
let SOURCE_BASIS_STORED_RESOLVED = prove
 (`!env kind out. source_storedResolved env env /\ source_checkBasis env kind=INR out ==> source_storedResolved out out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_BASIS_RUN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_BASIS_INSTALLED_STORED THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_STORED_RESOLVED_GROW THEN EXISTS_TAC `env:kenv` THEN ASM_REWRITE_TAC[SOURCE_BASIS_NAMES_GROW];
    ASM_MESON_TAC[SOURCE_BASIS_INFOS_RESOLVED]]);;
let source_resolution_basis_store_theorems=[
 "SOURCE_BASIS_INSTALLED_RESOLVED",SOURCE_BASIS_INSTALLED_RESOLVED;
 "SOURCE_BASIS_NAMES_GROW",SOURCE_BASIS_NAMES_GROW;
 "SOURCE_BASIS_INSTALLED_STORED",SOURCE_BASIS_INSTALLED_STORED;
 "SOURCE_INFO_AXIOM_RESOLVED",SOURCE_INFO_AXIOM_RESOLVED;
 "SOURCE_BASIS_INFOS_RESOLVED",SOURCE_BASIS_INFOS_RESOLVED;
 "SOURCE_BASIS_STORED_RESOLVED",SOURCE_BASIS_STORED_RESOLVED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESOLUTION BASIS STORE VERIFIED] %s\n%!" name)source_resolution_basis_store_theorems;;
