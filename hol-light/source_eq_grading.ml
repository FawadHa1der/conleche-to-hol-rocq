(* The exact Eq basis stage installs a graded model for all three constants. *)
open Con_leche;;
open Set_model_eq;;
open Spine_model;;
open Graded_kernel;;
open Recursor_transfer;;
open Source_basis_stage;;
open Source_basis_grading;;
open Source_eq_signatures;;
open Source_eq_recursor;;
let SOURCE_EQ_INSTALLED_LOOKUPS = prove
 (`!env. Env_find (e_installedEnv env) eqName=SOME eqCI /\
    Env_find (e_installedEnv env) eqReflName=SOME e_reflRaw /\ Env_find (e_installedEnv env) eqRecName=SOME e_recRaw`,
  GEN_TAC THEN REWRITE_TAC[e_installedEnv; n_add; ENV_FIND; env_consts; find_const; e_recRaw; ci_name; toConstantVal; cv_name] THEN
  REWRITE_TAC[E_NAMES; EQ_SYM_EQ; GSYM ENV_FIND; E_LOOKUPS]);;
let SOURCE_EQ_INSTALLED_VALUES = prove
 (`!S cval psi. SetTheory S ==> e_recVal S cval eqName psi=c_eqV (st_core S) (psi uParamName) /\
    e_recVal S cval eqReflName psi=st_pt S /\
    e_recVal S cval eqRecName psi=c_eqRecV (st_core S) (psi uParamName) (psi u1ParamName)`,
  SIMP_TAC[e_recVal; extend_cval; E_NAMES; EQ_SYM_EQ; E_VALUES]);;
let SOURCE_EQ_TYPES_GRADED = prove
 (`!S env cval ci phi rho. SetTheory S /\ EnvModel_pred S (e_installedEnv env) (e_recVal S cval) /\
    MEM ci (source_basisDeclarations BasisEq) ==>
    GradedDenoted S (e_recVal S cval) (e_installedEnv env) (cv_type(toConstantVal ci)) phi rho /\ const_value ci=NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BASIS_DECLARATIONS; MEM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[eqCI; e_reflRaw; e_recRaw; toConstantVal; cv_type; const_value] THEN
  ASM_SIMP_TAC[SOURCE_EQ_TYPE_GRADED; SOURCE_EQ_REFL_GRADED; SOURCE_EQ_REC_GRADED; SOURCE_EQ_INSTALLED_LOOKUPS; SOURCE_EQ_INSTALLED_VALUES]);;
let SOURCE_EQ_TRANSFER = prove
 (`!S env cval. Env_find env eqName=NONE /\ Env_find (e_eqEnv env) eqReflName=NONE /\
    Env_find (e_reflEnv env) eqRecName=NONE ==> GradedTransfer S cval env (e_recVal S cval) (e_installedEnv env)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `GradedTransfer S cval env (e_eqVal S cval) (e_eqEnv env)` ASSUME_TAC THENL
   [REWRITE_TAC[e_eqVal; e_eqEnv; n_add] THEN
    MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`eqCI`;`eqVal S`] GRADED_TRANSFER_FRESH) THEN
    ASM_REWRITE_TAC[ci_name; eqCI; toConstantVal; cv_name]; ALL_TAC] THEN
  SUBGOAL_THEN `GradedTransfer S (e_eqVal S cval) (e_eqEnv env) (e_reflVal S cval) (e_reflEnv env)` ASSUME_TAC THENL
   [REWRITE_TAC[e_reflVal; e_reflEnv; n_add] THEN
    MP_TAC(ISPECL [`S:st_ops`;`e_eqVal S cval`;`e_eqEnv env`;`e_reflRaw`;`\psi:kname->num. st_pt S`] GRADED_TRANSFER_FRESH) THEN
    ASM_REWRITE_TAC[ci_name; e_reflRaw; toConstantVal; cv_name]; ALL_TAC] THEN
  SUBGOAL_THEN `GradedTransfer S (e_reflVal S cval) (e_reflEnv env) (e_recVal S cval) (e_installedEnv env)` ASSUME_TAC THENL
   [REWRITE_TAC[e_recVal; e_installedEnv; n_add] THEN
    MP_TAC(ISPECL [`S:st_ops`;`e_reflVal S cval`;`e_reflEnv env`;`e_recRaw`;
      `\psi:kname->num. c_eqRecV (st_core S) (psi uParamName) (psi u1ParamName)`] GRADED_TRANSFER_FRESH) THEN
    ASM_REWRITE_TAC[ci_name; e_recRaw; toConstantVal; cv_name];
    ASM_MESON_TAC[SOURCE_GRADED_TRANSFER_TRANS]]);;
let SOURCE_EQ_INSTALL_GRADED = prove
 (`!S env cval. SetTheory S /\ GradedEnvModel S env cval /\ Env_find env eqName=NONE /\
    Env_find (e_eqEnv env) eqReflName=NONE /\ Env_find (e_reflEnv env) eqRecName=NONE ==>
    GradedEnvModel S (e_installedEnv env) (e_recVal S cval)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `EnvModel_pred S (e_installedEnv env) (e_recVal S cval)` ASSUME_TAC THENL
   [MATCH_MP_TAC E_INSTALL_PRED THEN ASM_MESON_TAC[GEM_LEGACY]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`e_recVal S cval`;`source_basisDeclarations BasisEq`] SOURCE_BASIS_GRADE_FOLD) THEN
  REWRITE_TAC[SOURCE_BASIS_INSTALLED_EXACT] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [MATCH_MP_TAC SOURCE_EQ_TRANSFER THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`ci:constant_info`] SOURCE_EQ_TYPES_GRADED) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[distinctness "option"]);;
let SOURCE_EQ_BASIS_GRADED = prove
 (`!S env cval out. SetTheory S /\ GradedEnvModel S env cval /\ source_checkBasis env BasisEq=INR out ==>
    GradedEnvModel S out (e_recVal S cval)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_BASIS_RUN; SOURCE_BASIS_PREREQUISITE; SOURCE_BASIS_INSTALLED_EXACT;
    SOURCE_BASIS_DECLARATIONS; SOURCE_BASIS_FRESH; SOURCE_BASIS_NAMES] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_EQ_INSTALL_GRADED THEN ASM_REWRITE_TAC[e_eqEnv; e_reflEnv]);;
let source_eq_grading_theorems = [
 "SOURCE_EQ_INSTALLED_LOOKUPS",SOURCE_EQ_INSTALLED_LOOKUPS;
 "SOURCE_EQ_INSTALLED_VALUES",SOURCE_EQ_INSTALLED_VALUES;
 "SOURCE_EQ_TYPES_GRADED",SOURCE_EQ_TYPES_GRADED;
 "SOURCE_EQ_TRANSFER",SOURCE_EQ_TRANSFER;
 "SOURCE_EQ_INSTALL_GRADED",SOURCE_EQ_INSTALL_GRADED;
 "SOURCE_EQ_BASIS_GRADED",SOURCE_EQ_BASIS_GRADED];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE EQ GRADING VERIFIED] %s\n%!" name) source_eq_grading_theorems;;
