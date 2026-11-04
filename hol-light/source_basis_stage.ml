(* Exact source basis stage: prerequisite first, dependency-ordered installs.
   The final theorem here preserves the constructed ordinary environment model;
   the stronger grading invariant is established separately. *)
open Con_leche;;
open Source_inference;;
open Source_lambda;;
open Source_declaration_checks;;
let SOURCE_BASIS_DECLARATIONS = new_recursive_definition basis_kind_RECURSION
 `(source_basisDeclarations BasisEq=[eqCI;e_reflRaw;e_recRaw]) /\
  (source_basisDeclarations BasisNat=[n_natRaw;n_zeroRaw;n_succRaw;n_recRaw]) /\
  (source_basisDeclarations BasisEmpty=[emptyCI;z_emptyRec]) /\
  (source_basisDeclarations BasisFalse=[falseCI;z_falseRec]) /\
  (source_basisDeclarations BasisQuot=[q_raw;q_mkRaw;q_liftRaw;q_indRaw;q_soundRaw])`;;
let SOURCE_INSTALL_BASIS_ONE = new_definition
 `source_installBasisOne env ci = source_bind (source_guard (Env_find env (ci_name ci)=NONE) SourceInvalid SourceDuplicateName)
    (\unused. INR (n_add ci env))`;;
let SOURCE_INSTALL_BASIS_MANY = new_recursive_definition list_RECURSION
 `(!env. source_installBasisMany [] env=INR env) /\
  (!ci ds env. source_installBasisMany (CONS ci ds) env = source_bind (source_installBasisOne env ci) (\next. source_installBasisMany ds next))`;;
let SOURCE_BASIS_PREREQUISITE = new_recursive_definition basis_kind_RECURSION
 `(!env. source_basisPrerequisite env BasisEq <=> T) /\
  (!env. source_basisPrerequisite env BasisNat <=> T) /\
  (!env. source_basisPrerequisite env BasisEmpty <=> T) /\
  (!env. source_basisPrerequisite env BasisFalse <=> T) /\
  (!env. source_basisPrerequisite env BasisQuot <=> Env_find env eqName=SOME eqCI)`;;
let SOURCE_CHECK_BASIS = new_definition
 `source_checkBasis env kind = source_bind (source_guard (source_basisPrerequisite env kind) SourceUnsupported SourceMissingContainer)
    (\unused. source_installBasisMany (source_basisDeclarations kind) env)`;;
let SOURCE_BASIS_FRESH = new_recursive_definition list_RECURSION
 `(!env. source_basisFresh [] env <=> T) /\
  (!ci ds env. source_basisFresh (CONS ci ds) env <=> Env_find env (ci_name ci)=NONE /\ source_basisFresh ds (n_add ci env))`;;
let SOURCE_BASIS_INSTALLED = new_recursive_definition list_RECURSION
 `(!env. source_basisInstalled [] env=env) /\
  (!ci ds env. source_basisInstalled (CONS ci ds) env=source_basisInstalled ds (n_add ci env))`;;
let SOURCE_INSTALL_BASIS_ONE_RUN = prove
 (`!env ci out. source_installBasisOne env ci=INR out <=> Env_find env (ci_name ci)=NONE /\ out=n_add ci env`,
  REWRITE_TAC[SOURCE_INSTALL_BASIS_ONE; SOURCE_BIND_SUCCESS; SOURCE_GUARD_RUN; injectivity "sum"] THEN MESON_TAC[]);;
let SOURCE_INSTALL_BASIS_MANY_RUN = prove
 (`!ds env out. source_installBasisMany ds env=INR out <=> source_basisFresh ds env /\ out=source_basisInstalled ds env`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_INSTALL_BASIS_MANY; SOURCE_BASIS_FRESH; SOURCE_BASIS_INSTALLED;
    SOURCE_BIND_SUCCESS; SOURCE_INSTALL_BASIS_ONE_RUN; injectivity "sum"] THEN MESON_TAC[]);;
let SOURCE_CHECK_BASIS_RUN = prove
 (`!env kind out. source_checkBasis env kind=INR out <=> source_basisPrerequisite env kind /\
    source_basisFresh (source_basisDeclarations kind) env /\ out=source_basisInstalled (source_basisDeclarations kind) env`,
  REWRITE_TAC[SOURCE_CHECK_BASIS; SOURCE_BIND_SUCCESS; SOURCE_GUARD_RUN; SOURCE_INSTALL_BASIS_MANY_RUN] THEN MESON_TAC[]);;
let SOURCE_BASIS_NAMES = prove
 (`ci_name eqCI=eqName /\ ci_name e_reflRaw=eqReflName /\ ci_name e_recRaw=eqRecName /\
   ci_name n_natRaw=natName /\ ci_name n_zeroRaw=natZeroName /\ ci_name n_succRaw=natSuccName /\ ci_name n_recRaw=natRecName /\
   ci_name emptyCI=emptyName /\ ci_name z_emptyRec=emptyRecName /\ ci_name falseCI=falseName /\ ci_name z_falseRec=falseRecName /\
   ci_name q_raw=quotName /\ ci_name q_mkRaw=quotMkName /\ ci_name q_liftRaw=quotLiftName /\ ci_name q_indRaw=quotIndName /\ ci_name q_soundRaw=quotSoundName`,
  REWRITE_TAC[ci_name; eqCI; e_reflRaw; e_recRaw; n_natRaw; n_zeroRaw; n_succRaw; n_recRaw; emptyCI; z_emptyRec; falseCI; z_falseRec;
    z_recRaw; q_raw; q_mkRaw; q_liftRaw; q_indRaw; q_soundRaw; toConstantVal; cv_name]);;
let SOURCE_BASIS_INSTALLED_EXACT = prove
 (`(!env. source_basisInstalled (source_basisDeclarations BasisEq) env=e_installedEnv env) /\
  (!env. source_basisInstalled (source_basisDeclarations BasisNat) env=n_installedEnv env) /\
  (!env. source_basisInstalled (source_basisDeclarations BasisEmpty) env=z_emptyInstalled env) /\
  (!env. source_basisInstalled (source_basisDeclarations BasisFalse) env=z_falseInstalled env) /\
  (!env. source_basisInstalled (source_basisDeclarations BasisQuot) env=q_installedEnv env)`,
  REWRITE_TAC[SOURCE_BASIS_INSTALLED; SOURCE_BASIS_DECLARATIONS; e_installedEnv; e_reflEnv; e_eqEnv; n_installedEnv; n_succEnv; n_zeroEnv; n_natEnv;
    z_emptyInstalled; z_emptyEnv; z_falseInstalled; z_falseEnv; q_installedEnv; q_indEnv; q_liftEnv; q_mkEnv; q_formerEnv]);;
let SOURCE_BASIS_MODEL = prove
 (`!kind S env out. SetTheory S /\ EnvModel S env /\ source_checkBasis env kind=INR out ==> EnvModel S out`,
  MATCH_MP_TAC basis_kind_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CHECK_BASIS_RUN; SOURCE_BASIS_INSTALLED_EXACT; SOURCE_BASIS_PREREQUISITE; SOURCE_BASIS_DECLARATIONS;
    SOURCE_BASIS_FRESH; SOURCE_BASIS_NAMES] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC E_INSTALL_MODEL THEN ASM_REWRITE_TAC[e_eqEnv; e_reflEnv];
    MATCH_MP_TAC N_INSTALL_MODEL THEN ASM_REWRITE_TAC[n_natEnv; n_zeroEnv; n_succEnv];
    MATCH_MP_TAC Z_EMPTY_INSTALL THEN ASM_REWRITE_TAC[z_emptyEnv];
    MATCH_MP_TAC Z_FALSE_INSTALL THEN ASM_REWRITE_TAC[z_falseEnv];
    MATCH_MP_TAC Q_INSTALL_MODEL THEN ASM_REWRITE_TAC[q_formerEnv; q_mkEnv; q_liftEnv; q_indEnv]]);;
let SOURCE_BASIS_QUOT_PREREQUISITE_FIRST = prove
 (`!env. ~(Env_find env eqName=SOME eqCI) ==> source_checkBasis env BasisQuot=source_fail SourceUnsupported SourceMissingContainer`,
  SIMP_TAC[SOURCE_CHECK_BASIS; SOURCE_BASIS_PREREQUISITE; SOURCE_GUARD; SOURCE_FAIL; SOURCE_BIND_INL]);;
let SOURCE_BASIS_DUPLICATE = prove
 (`!env ci ds. ~(Env_find env (ci_name ci)=NONE) ==>
    source_installBasisMany (CONS ci ds) env=source_fail SourceInvalid SourceDuplicateName`,
  SIMP_TAC[SOURCE_INSTALL_BASIS_MANY; SOURCE_INSTALL_BASIS_ONE; SOURCE_GUARD; SOURCE_FAIL; SOURCE_BIND_INL]);;
let source_basis_stage_theorems = [
 "SOURCE_INSTALL_BASIS_ONE_RUN",SOURCE_INSTALL_BASIS_ONE_RUN;
 "SOURCE_INSTALL_BASIS_MANY_RUN",SOURCE_INSTALL_BASIS_MANY_RUN;
 "SOURCE_CHECK_BASIS_RUN",SOURCE_CHECK_BASIS_RUN;
 "SOURCE_BASIS_NAMES",SOURCE_BASIS_NAMES;
 "SOURCE_BASIS_INSTALLED_EXACT",SOURCE_BASIS_INSTALLED_EXACT;
 "SOURCE_BASIS_MODEL",SOURCE_BASIS_MODEL;
 "SOURCE_BASIS_QUOT_PREREQUISITE_FIRST",SOURCE_BASIS_QUOT_PREREQUISITE_FIRST;
 "SOURCE_BASIS_DUPLICATE",SOURCE_BASIS_DUPLICATE];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE BASIS STAGE VERIFIED] %s\n%!" name) source_basis_stage_theorems;;
