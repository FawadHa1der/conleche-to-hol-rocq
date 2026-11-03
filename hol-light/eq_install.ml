(* Equality installation from its full constructed tower and exact signatures. *)
open Checker_foundation;;
open Set_model_eq;;
open Set_model_quot;;
module Make (Checker : sig val facts : (string * thm) list end) = struct
let fact s = List.assoc s Checker.facts;;
let falseName = fact "falseName";;
let emptyName = fact "emptyName";;
let eqName = fact "eqName";;
let eqReflName = fact "eqReflName";;
let eqRecName = fact "eqRecName";;
let uParamName = fact "uParamName";;
let u1ParamName = fact "u1ParamName";;
let eqCI = fact "eqCI";;
let eqType = fact "eqType";;
let eqVal = fact "eqVal";;
let EQCI_MODEL_PROPS = fact "EQCI_MODEL_PROPS";;
let EQVAL_BETA = fact "EQVAL_BETA";;
let cv_name = fact "cv_name";;
let cv_type = fact "cv_type";;
let cv_lparams = fact "cv_lparams";;
let ci_name = fact "ci_name";;
let toConstantVal = fact "toConstantVal";;
let const_value = fact "const_value";;
let env_consts = fact "env_consts";;
let env_tables = fact "env_tables";;
let ENV_FIND = fact "ENV_FIND";;
let find_const = fact "find_const";;
let interp = fact "interp";;
let WellDenoted = fact "WellDenoted";;
let vpush = fact "vpush";;
let LEVEL_EVAL = fact "LEVEL_EVAL";;
let LEVEL_SUBSTFN_UPARAM_SINGLE = fact "LEVEL_SUBSTFN_UPARAM_SINGLE";;
let INTERP_ECONST_SOME = fact "INTERP_ECONST_SOME";;
let extend_cval = fact "extend_cval";;
let ENVMODEL_DEF = fact "ENVMODEL_DEF";;
let EXTEND_ENVMODEL_PRED = fact "EXTEND_ENVMODEL_PRED";;
let FALSE_EMPTY_EQ_DISTINCT = fact "FALSE_EMPTY_EQ_DISTINCT";;
let n_add = fact "n_add";;
let ST_PIV_CONGR = fact "ST_PIV_CONGR";;
let e_u = new_definition `e_u = LParam uParamName`;;
let e_u1 = new_definition `e_u1 = LParam u1ParamName`;;
let e_ap2 = new_definition `e_ap2 f a b = EApp (EApp f a) b`;;
let e_ap3 = new_definition `e_ap3 f a b c = EApp (e_ap2 f a b) c`;;
let e_eqConst = new_definition `e_eqConst u = EConst eqName [u]`;;
let e_reflConst = new_definition `e_reflConst u = EConst eqReflName [u]`;;
let e_reflType = new_definition
 `e_reflType = EForall (ESort e_u) (EForall (EBVar 0)
    (e_ap3 (e_eqConst e_u) (EBVar 1) (EBVar 0) (EBVar 0)))`;;
let e_reflRaw = new_definition
 `e_reflRaw = CICtor (MK_constant_val eqReflName [uParamName] e_reflType) 2 0`;;
let e_recMotive = new_definition
 `e_recMotive = EForall (EBVar 1)
    (EForall (e_ap3 (e_eqConst e_u) (EBVar 2) (EBVar 1) (EBVar 0)) (ESort e_u1))`;;
let e_recMinor = new_definition
 `e_recMinor = e_ap2 (EBVar 0) (EBVar 1) (e_ap2 (e_reflConst e_u) (EBVar 2) (EBVar 1))`;;
let e_recType = new_definition
 `e_recType = EForall (ESort e_u) (EForall (EBVar 0) (EForall e_recMotive (EForall e_recMinor
   (EForall (EBVar 3) (EForall (e_ap3 (e_eqConst e_u) (EBVar 4) (EBVar 3) (EBVar 0))
     (e_ap2 (EBVar 3) (EBVar 1) (EBVar 0)))))))`;;
let e_recRaw = new_definition
 `e_recRaw = CIRec (MK_constant_val eqRecName [u1ParamName;uParamName] e_recType) 5 4
    [MK_rec_ruleAll eqReflName 0 2 FirePlain
      (ELam (ESort e_u) (ELam (EBVar 0) (ELam e_recMotive (ELam e_recMinor (EBVar 0))))) T F]`;;
let e_eqEnv = new_definition `e_eqEnv env = n_add eqCI env`;;
let e_reflEnv = new_definition `e_reflEnv env = n_add e_reflRaw (e_eqEnv env)`;;
let e_installedEnv = new_definition `e_installedEnv env = n_add e_recRaw (e_reflEnv env)`;;
let e_eqVal = new_definition `e_eqVal S cval = extend_cval eqName (eqVal S) cval`;;
let e_reflVal = new_definition `e_reflVal S cval = extend_cval eqReflName (\psi. st_pt S) (e_eqVal S cval)`;;
let e_recVal = new_definition `e_recVal S cval = extend_cval eqRecName
  (\psi. c_eqRecV (st_core S) (psi uParamName) (psi u1ParamName)) (e_reflVal S cval)`;;
let E_NAMES = prove
 (`~(eqName = eqReflName) /\ ~(eqName = eqRecName) /\ ~(eqReflName = eqRecName) /\
   ~(eqReflName = falseName) /\ ~(eqReflName = emptyName) /\
   ~(eqRecName = falseName) /\ ~(eqRecName = emptyName)`,
  REWRITE_TAC[eqName; eqReflName; eqRecName; falseName; emptyName;
    injectivity "kname"; distinctness "kname"; injectivity "list"; distinctness "list"; ARITH_EQ]);;
let E_LOOKUPS = prove
 (`!env. Env_find (e_eqEnv env) eqName = SOME eqCI /\
    Env_find (e_reflEnv env) eqName = SOME eqCI /\ Env_find (e_reflEnv env) eqReflName = SOME e_reflRaw`,
  GEN_TAC THEN REWRITE_TAC[e_eqEnv; e_reflEnv; n_add; ENV_FIND; env_consts; find_const;
    eqCI; e_reflRaw; ci_name; toConstantVal; cv_name] THEN REWRITE_TAC[E_NAMES; EQ_SYM_EQ]);;
let E_EQVAL_CORE = prove
 (`!S psi. SetTheory S ==> eqVal S psi = c_eqV (st_core S) (psi uParamName)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[eqVal; c_eqV; ST_LAMV_CORE; st_typeU; st_univ;
    st_eqv; ST_TRUTHVAL_CORE; c_eqv]);;
let E_VALUES = prove
 (`!S cval psi. SetTheory S ==>
    e_eqVal S cval eqName psi = c_eqV (st_core S) (psi uParamName) /\
    e_reflVal S cval eqName psi = c_eqV (st_core S) (psi uParamName) /\
    e_reflVal S cval eqReflName psi = st_pt S`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[e_eqVal; e_reflVal; extend_cval; E_NAMES; EQ_SYM_EQ; E_EQVAL_CORE]);;
let E_EQCONST_INTERP = prove
 (`!S env cval phi rho u. Env_find env eqName = SOME eqCI /\
    (!psi. cval eqName psi = c_eqV (st_core S) (psi uParamName))
    ==> interp S cval env (e_eqConst u) phi rho = c_eqV (st_core S) (Level_eval phi u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[e_eqConst] THEN
  MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`;
    `rho:num->V`; `eqName`; `[u:klevel]`; `eqCI`] INTERP_ECONST_SOME) THEN
  ASM_REWRITE_TAC[eqCI; toConstantVal; cv_lparams; LEVEL_SUBSTFN_UPARAM_SINGLE]);;
let E_REFLCONST_INTERP = prove
 (`!S env cval phi rho u. Env_find env eqReflName = SOME e_reflRaw /\
    (!psi. cval eqReflName psi = st_pt S)
    ==> interp S cval env (e_reflConst u) phi rho = st_pt S`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[e_reflConst] THEN
  MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`;
    `rho:num->V`; `eqReflName`; `[u:klevel]`; `e_reflRaw`] INTERP_ECONST_SOME) THEN ASM_REWRITE_TAC[]);;
let E_EQ_APP = prove
 (`!S u a x y. SetTheory S /\ st_mem S a (st_typeU S u) /\ st_mem S x a /\ st_mem S y a
    ==> st_app S (st_app S (st_app S (c_eqV (st_core S) u) a) x) y = c_eqv (st_core S) x y`,
  REWRITE_TAC[SET_THEORY; st_mem; st_typeU; st_univ; st_app] THEN SIMP_TAC[C_EQV_APP]);;
let () = Printf.printf "[EQ INSTALL] E_REFL_INTERP\n%!";;
let E_REFL_INTERP = prove
 (`!S env cval phi rho. SetTheory S /\ Env_find env eqName = SOME eqCI /\
    (!psi. cval eqName psi = c_eqV (st_core S) (psi uParamName))
    ==> interp S cval env e_reflType phi rho =
      st_piV S (st_typeU S (phi uParamName)) (\a. st_piV S a (\x. c_eqv (st_core S) x x))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[e_reflType; e_ap3; e_ap2; interp; E_EQCONST_INTERP;
    e_u; LEVEL_EVAL; ONE; vpush] THEN
  MATCH_MP_TAC ST_PIV_CONGR THEN X_GEN_TAC `a:V` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC ST_PIV_CONGR THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC E_EQ_APP THEN ASM_REWRITE_TAC[]);;
let () = Printf.printf "[EQ INSTALL] E_REC_INTERP\n%!";;
let E_REC_INTERP = prove
 (`!S env cval phi rho. SetTheory S /\ Env_find env eqName = SOME eqCI /\
    Env_find env eqReflName = SOME e_reflRaw /\
    (!psi. cval eqName psi = c_eqV (st_core S) (psi uParamName)) /\
    (!psi. cval eqReflName psi = st_pt S)
    ==> interp S cval env e_recType phi rho = c_eqRecType (st_core S) (phi uParamName) (phi u1ParamName)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[e_recType; e_recMotive; e_recMinor; e_ap3; e_ap2;
    interp; E_EQCONST_INTERP; E_REFLCONST_INTERP; e_u; e_u1; LEVEL_EVAL;
    num_CONV `4`; num_CONV `3`; num_CONV `2`; ONE; vpush; ST_APP_PT] THEN
  REWRITE_TAC[c_eqRecType; c_eqMotiveSpace] THEN
  ASM_SIMP_TAC[GSYM ST_PIV_CORE; GSYM st_app; GSYM st_pt; GSYM st_univ; GSYM st_typeU] THEN
  MATCH_MP_TAC ST_PIV_CONGR THEN X_GEN_TAC `a:V` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC ST_PIV_CONGR THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN
   `st_piV S a (\y. st_piV S (st_app S (st_app S (st_app S (c_eqV (st_core S) (phi uParamName)) a) x) y)
       (\h. st_typeU S (phi u1ParamName))) =
    st_piV S a (\y. st_piV S (c_eqv (st_core S) x y) (\h. st_typeU S (phi u1ParamName)))`
   SUBST1_TAC THENL
   [MATCH_MP_TAC ST_PIV_CONGR THEN X_GEN_TAC `y:V` THEN DISCH_TAC THEN BETA_TAC THEN
    ASM_SIMP_TAC[E_EQ_APP]; ALL_TAC] THEN
  MATCH_MP_TAC ST_PIV_CONGR THEN X_GEN_TAC `motive:V` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC ST_PIV_CONGR THEN X_GEN_TAC `r:V` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC ST_PIV_CONGR THEN X_GEN_TAC `y:V` THEN DISCH_TAC THEN BETA_TAC THEN ASM_SIMP_TAC[E_EQ_APP]);;
let E_REFL_WD = prove
 (`!S env cval phi rho. Env_find env eqName = SOME eqCI ==> WellDenoted S cval env e_reflType phi rho`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[e_reflType; e_ap3; e_ap2; e_eqConst; WellDenoted;
    injectivity "option"; UNWIND_THM1; eqCI; toConstantVal; cv_lparams; LENGTH]);;
let E_REC_WD = prove
 (`!S env cval phi rho. Env_find env eqName = SOME eqCI /\ Env_find env eqReflName = SOME e_reflRaw
    ==> WellDenoted S cval env e_recType phi rho`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[e_recType; e_recMotive; e_recMinor; e_ap3; e_ap2;
    e_eqConst; e_reflConst; WellDenoted; injectivity "option"; UNWIND_THM1;
    eqCI; e_reflRaw; toConstantVal; cv_lparams; LENGTH]);;
let () = Printf.printf "[EQ INSTALL] E_FORMER_MODEL\n%!";;
let E_FORMER_MODEL = prove
 (`!S env cval. SetTheory S /\ EnvModel_pred S env cval /\ Env_find env eqName = NONE
    ==> EnvModel_pred S (e_eqEnv env) (e_eqVal S cval)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `env:kenv`; `eqCI`;
    `\(cv:kname->(kname->num)->V). eqVal S`;
    `cval:kname->(kname->num)->V`] EXTEND_ENVMODEL_PRED) THEN
  ASM_REWRITE_TAC[e_eqEnv; n_add; e_eqVal; eqCI; ci_name; toConstantVal; cv_name;
    cv_type; cv_lparams; const_value; distinctness "option"; FALSE_EMPTY_EQ_DISTINCT] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_MP_TAC EQCI_MODEL_PROPS THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC EQVAL_BETA THEN ASM_REWRITE_TAC[]];
    SIMP_TAC[]]);;
let () = Printf.printf "[EQ INSTALL] E_REFL_MODEL\n%!";;
let E_REFL_MODEL = prove
 (`!S env cval. SetTheory S /\ EnvModel_pred S (e_eqEnv env) (e_eqVal S cval) /\
    Env_find (e_eqEnv env) eqReflName = NONE
    ==> EnvModel_pred S (e_reflEnv env) (e_reflVal S cval)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `e_eqEnv env`; `e_reflRaw`;
    `\(cv:kname->(kname->num)->V) (psi:kname->num). st_pt S`;
    `e_eqVal S cval`] EXTEND_ENVMODEL_PRED) THEN
  ASM_REWRITE_TAC[e_reflEnv; n_add; e_reflVal; e_reflRaw; ci_name; toConstantVal; cv_name;
    cv_type; const_value; distinctness "option"; E_NAMES; EQ_SYM_EQ] THEN
  ANTS_TAC THENL
   [REPEAT GEN_TAC THEN ASM_SIMP_TAC[E_REFL_WD; E_REFL_INTERP; E_LOOKUPS; E_VALUES; ST_ISTY_PIV] THEN
    ASM_SIMP_TAC[st_mem; st_pt; ST_PIV_CORE; st_typeU; st_univ] THEN
    MATCH_MP_TAC (REWRITE_RULE[c_eqReflV] C_EQREFLV_MEM) THEN ASM_REWRITE_TAC[GSYM SET_THEORY];
    SIMP_TAC[]]);;
let () = Printf.printf "[EQ INSTALL] E_REC_MODEL\n%!";;
let E_REC_MODEL = prove
 (`!S env cval. SetTheory S /\ EnvModel_pred S (e_reflEnv env) (e_reflVal S cval) /\
    Env_find (e_reflEnv env) eqRecName = NONE
    ==> EnvModel_pred S (e_installedEnv env) (e_recVal S cval)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `e_reflEnv env`; `e_recRaw`;
    `\(cv:kname->(kname->num)->V) (psi:kname->num). c_eqRecV (st_core S) (psi uParamName) (psi u1ParamName)`;
    `e_reflVal S cval`] EXTEND_ENVMODEL_PRED) THEN
  ASM_REWRITE_TAC[e_installedEnv; n_add; e_recVal; e_recRaw; ci_name; toConstantVal; cv_name;
    cv_type; const_value; distinctness "option"; E_NAMES; EQ_SYM_EQ] THEN
  ANTS_TAC THENL
   [REPEAT GEN_TAC THEN ASM_SIMP_TAC[E_REC_WD; E_REC_INTERP; E_LOOKUPS; E_VALUES; ST_ISTY_CORE; st_mem] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[c_eqRecType] THEN MATCH_MP_TAC C_IS_TY_PIV THEN ASM_REWRITE_TAC[GSYM SET_THEORY];
      MATCH_MP_TAC C_EQRECV_MEM THEN ASM_REWRITE_TAC[GSYM SET_THEORY]];
    SIMP_TAC[]]);;
let E_INSTALL_PRED = prove
 (`!S env cval. SetTheory S /\ EnvModel_pred S env cval /\ Env_find env eqName = NONE /\
    Env_find (e_eqEnv env) eqReflName = NONE /\ Env_find (e_reflEnv env) eqRecName = NONE
    ==> EnvModel_pred S (e_installedEnv env) (e_recVal S cval)`,
  MESON_TAC[E_FORMER_MODEL; E_REFL_MODEL; E_REC_MODEL]);;
let E_INSTALL_MODEL = prove
 (`!S env. SetTheory S /\ EnvModel S env /\ Env_find env eqName = NONE /\
    Env_find (e_eqEnv env) eqReflName = NONE /\ Env_find (e_reflEnv env) eqRecName = NONE
    ==> EnvModel S (e_installedEnv env)`,
  REWRITE_TAC[ENVMODEL_DEF] THEN REPEAT STRIP_TAC THEN EXISTS_TAC `e_recVal S cval` THEN
  MATCH_MP_TAC E_INSTALL_PRED THEN ASM_REWRITE_TAC[]);;
let () = List.iter (fun (name,th) -> assert(hyp th = []); Printf.printf "[EQ INSTALL VERIFIED] %s\n%!" name)
 ["E_REFL_INTERP",E_REFL_INTERP; "E_REC_INTERP",E_REC_INTERP;
  "E_INSTALL_PRED",E_INSTALL_PRED; "E_INSTALL_MODEL",E_INSTALL_MODEL];;
end;;
