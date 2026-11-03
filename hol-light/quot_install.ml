(* Complete pinned quotient block, interpreted by the constructed quotient
   values.  The Eq prerequisite is checked against the exact pinned record. *)
open Checker_foundation;;
open Set_model_quot;;
module Make (Checker : sig val facts : (string * thm) list end) = struct
let fact s = List.assoc s Checker.facts;;
let falseName = fact "falseName";;
let emptyName = fact "emptyName";;
let eqName = fact "eqName";;
let quotName = fact "quotName";;
let quotMkName = fact "quotMkName";;
let quotLiftName = fact "quotLiftName";;
let quotIndName = fact "quotIndName";;
let quotSoundName = fact "quotSoundName";;
let uParamName = fact "uParamName";;
let vParamName = fact "vParamName";;
let eqCI = fact "eqCI";;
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
let n_add = fact "n_add";;
let ST_PIV_CONGR = fact "ST_PIV_CONGR";;
let EM_EQ_LAW = fact "EM_EQ_LAW";;
let q_u = new_definition `q_u = LParam uParamName`;;
let q_v = new_definition `q_v = LParam vParamName`;;
let q_ap2 = new_definition `q_ap2 f a b = EApp (EApp f a) b`;;
let q_ap3 = new_definition `q_ap3 f a b c = EApp (q_ap2 f a b) c`;;
let q_quotConst = new_definition `q_quotConst u = EConst quotName [u]`;;
let q_mkConst = new_definition `q_mkConst u = EConst quotMkName [u]`;;
let q_eqConst = new_definition `q_eqConst u = EConst eqName [u]`;;
let q_rel = new_definition `q_rel = EForall (EBVar 0) (EForall (EBVar 1) (ESort LZero))`;;
let q_type = new_definition `q_type = EForall (ESort q_u) (EForall q_rel (ESort q_u))`;;
let q_raw = new_definition
 `q_raw = CIIndAll (MK_constant_val quotName [uParamName] q_type)
   (MK_ind_caps F NAnon 0 0 F 0 F (SOME [uParamName]) [] 0 [])`;;
let q_mkType = new_definition
 `q_mkType = EForall (ESort q_u) (EForall q_rel
    (EForall (EBVar 1) (q_ap2 (q_quotConst q_u) (EBVar 2) (EBVar 1))))`;;
let q_mkRaw = new_definition `q_mkRaw = CICtor (MK_constant_val quotMkName [uParamName] q_mkType) 2 1`;;
let q_liftF = new_definition `q_liftF = EForall (EBVar 2) (EBVar 1)`;;
let q_liftH = new_definition
 `q_liftH = EForall (EBVar 3) (EForall (EBVar 4)
    (EForall (q_ap2 (EBVar 4) (EBVar 1) (EBVar 0))
      (q_ap3 (q_eqConst q_v) (EBVar 4) (EApp (EBVar 3) (EBVar 2)) (EApp (EBVar 3) (EBVar 1)))))`;;
let q_liftType = new_definition
 `q_liftType = EForall (ESort q_u) (EForall q_rel (EForall (ESort q_v)
    (EForall q_liftF (EForall q_liftH
      (EForall (q_ap2 (q_quotConst q_u) (EBVar 4) (EBVar 3)) (EBVar 3))))))`;;
let q_liftRaw = new_definition
 `q_liftRaw = CIRec (MK_constant_val quotLiftName [uParamName;vParamName] q_liftType) 5 5
    [MK_rec_ruleAll quotMkName 1 2 FirePlain
      (ELam (ESort q_u) (ELam q_rel (ELam (ESort q_v) (ELam q_liftF (ELam q_liftH
        (ELam (EBVar 4) (EApp (EBVar 2) (EBVar 0)))))))) F F]`;;
let q_indMotive = new_definition
 `q_indMotive = EForall (q_ap2 (q_quotConst q_u) (EBVar 1) (EBVar 0)) (ESort LZero)`;;
let q_indMinor = new_definition
 `q_indMinor = EForall (EBVar 2) (EApp (EBVar 1) (q_ap3 (q_mkConst q_u) (EBVar 3) (EBVar 2) (EBVar 0)))`;;
let q_indType = new_definition
 `q_indType = EForall (ESort q_u) (EForall q_rel (EForall q_indMotive (EForall q_indMinor
    (EForall (q_ap2 (q_quotConst q_u) (EBVar 3) (EBVar 2)) (EApp (EBVar 2) (EBVar 0))))))`;;
let q_indRaw = new_definition
 `q_indRaw = CIRec (MK_constant_val quotIndName [uParamName] q_indType) 4 4
    [MK_rec_ruleAll quotMkName 1 2 FirePlain
      (ELam (ESort q_u) (ELam q_rel (ELam q_indMotive
        (ELam q_indMinor (ELam (EBVar 3) (EApp (EBVar 1) (EBVar 0))))))) F F]`;;
let q_soundType = new_definition
 `q_soundType = EForall (ESort q_u) (EForall q_rel (EForall (EBVar 1) (EForall (EBVar 2)
    (EForall (q_ap2 (EBVar 2) (EBVar 1) (EBVar 0))
      (q_ap3 (q_eqConst q_u) (q_ap2 (q_quotConst q_u) (EBVar 4) (EBVar 3))
        (q_ap3 (q_mkConst q_u) (EBVar 4) (EBVar 3) (EBVar 2))
        (q_ap3 (q_mkConst q_u) (EBVar 4) (EBVar 3) (EBVar 1)))))))`;;
let q_soundRaw = new_definition `q_soundRaw = CIAxiom (MK_constant_val quotSoundName [uParamName] q_soundType)`;;
let q_formerEnv = new_definition `q_formerEnv env = n_add q_raw env`;;
let q_mkEnv = new_definition `q_mkEnv env = n_add q_mkRaw (q_formerEnv env)`;;
let q_liftEnv = new_definition `q_liftEnv env = n_add q_liftRaw (q_mkEnv env)`;;
let q_indEnv = new_definition `q_indEnv env = n_add q_indRaw (q_liftEnv env)`;;
let q_installedEnv = new_definition `q_installedEnv env = n_add q_soundRaw (q_indEnv env)`;;
let q_formerVal = new_definition `q_formerVal S cval = extend_cval quotName
   (\psi. c_quotV (st_core S) (psi uParamName)) cval`;;
let q_mkVal = new_definition `q_mkVal S cval = extend_cval quotMkName
   (\psi. c_quotMkV (st_core S) (psi uParamName)) (q_formerVal S cval)`;;
let q_liftVal = new_definition `q_liftVal S cval = extend_cval quotLiftName
   (\psi. c_quotLiftV (st_core S) (psi uParamName) (psi vParamName)) (q_mkVal S cval)`;;
let q_indVal = new_definition `q_indVal S cval = extend_cval quotIndName
   (\psi. c_quotIndV (st_core S)) (q_liftVal S cval)`;;
let q_soundVal = new_definition `q_soundVal S cval = extend_cval quotSoundName
   (\psi. c_quotSoundV (st_core S)) (q_indVal S cval)`;;
let Q_NAMES = prove
 (`~(quotName = quotMkName) /\
   ~(quotName = quotLiftName) /\
   ~(quotName = quotIndName) /\
   ~(quotName = quotSoundName) /\
   ~(quotMkName = quotLiftName) /\
   ~(quotMkName = quotIndName) /\
   ~(quotMkName = quotSoundName) /\
   ~(quotLiftName = quotIndName) /\
   ~(quotLiftName = quotSoundName) /\
   ~(quotIndName = quotSoundName) /\
   ~(quotName = falseName) /\
   ~(quotName = emptyName) /\
   ~(quotName = eqName) /\
   ~(quotMkName = falseName) /\
   ~(quotMkName = emptyName) /\
   ~(quotMkName = eqName) /\
   ~(quotLiftName = falseName) /\
   ~(quotLiftName = emptyName) /\
   ~(quotLiftName = eqName) /\
   ~(quotIndName = falseName) /\
   ~(quotIndName = emptyName) /\
   ~(quotIndName = eqName) /\
   ~(quotSoundName = falseName) /\
   ~(quotSoundName = emptyName) /\
   ~(quotSoundName = eqName)`,
  REWRITE_TAC[quotName; quotMkName; quotLiftName; quotIndName; quotSoundName; falseName; emptyName; eqName;
    injectivity "kname"; distinctness "kname"; injectivity "list"; distinctness "list"; ARITH_EQ]);;
let Q_LOOKUPS = prove
 (`!env. Env_find (q_formerEnv env) quotName = SOME q_raw /\
    Env_find (q_mkEnv env) quotName = SOME q_raw /\ Env_find (q_mkEnv env) quotMkName = SOME q_mkRaw /\
    Env_find (q_liftEnv env) quotName = SOME q_raw /\ Env_find (q_liftEnv env) quotMkName = SOME q_mkRaw /\
    Env_find (q_indEnv env) quotName = SOME q_raw /\ Env_find (q_indEnv env) quotMkName = SOME q_mkRaw /\
    Env_find (q_formerEnv env) eqName = Env_find env eqName /\
    Env_find (q_mkEnv env) eqName = Env_find env eqName /\
    Env_find (q_liftEnv env) eqName = Env_find env eqName /\
    Env_find (q_indEnv env) eqName = Env_find env eqName`,
  GEN_TAC THEN REWRITE_TAC[q_formerEnv; q_mkEnv; q_liftEnv; q_indEnv; n_add; ENV_FIND; env_consts;
    find_const; q_raw; q_mkRaw; q_liftRaw; q_indRaw; ci_name; toConstantVal; cv_name] THEN
  REWRITE_TAC[Q_NAMES; EQ_SYM_EQ]);;
let Q_VALUES = prove
 (`!S cval psi. q_formerVal S cval quotName psi = c_quotV (st_core S) (psi uParamName) /\
    q_mkVal S cval quotName psi = c_quotV (st_core S) (psi uParamName) /\
    q_mkVal S cval quotMkName psi = c_quotMkV (st_core S) (psi uParamName) /\
    q_liftVal S cval quotName psi = c_quotV (st_core S) (psi uParamName) /\
    q_liftVal S cval quotMkName psi = c_quotMkV (st_core S) (psi uParamName) /\
    q_indVal S cval quotName psi = c_quotV (st_core S) (psi uParamName) /\
    q_indVal S cval quotMkName psi = c_quotMkV (st_core S) (psi uParamName)`,
  REWRITE_TAC[q_formerVal; q_mkVal; q_liftVal; q_indVal; extend_cval; Q_NAMES; EQ_SYM_EQ]);;
let Q_QUOTCONST_INTERP = prove
 (`!S env cval phi rho u. Env_find env quotName = SOME q_raw /\
    (!psi. cval quotName psi = c_quotV (st_core S) (psi uParamName))
    ==> interp S cval env (q_quotConst u) phi rho = c_quotV (st_core S) (Level_eval phi u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[q_quotConst] THEN
  MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`;
    `rho:num->V`; `quotName`; `[u:klevel]`; `q_raw`] INTERP_ECONST_SOME) THEN
  ASM_REWRITE_TAC[q_raw; toConstantVal; cv_lparams; LEVEL_SUBSTFN_UPARAM_SINGLE]);;
let Q_MKCONST_INTERP = prove
 (`!S env cval phi rho u. Env_find env quotMkName = SOME q_mkRaw /\
    (!psi. cval quotMkName psi = c_quotMkV (st_core S) (psi uParamName))
    ==> interp S cval env (q_mkConst u) phi rho = c_quotMkV (st_core S) (Level_eval phi u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[q_mkConst] THEN
  MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`;
    `rho:num->V`; `quotMkName`; `[u:klevel]`; `q_mkRaw`] INTERP_ECONST_SOME) THEN
  ASM_REWRITE_TAC[q_mkRaw; toConstantVal; cv_lparams; LEVEL_SUBSTFN_UPARAM_SINGLE]);;
let Q_EQCONST_INTERP = prove
 (`!S env cval phi rho u. Env_find env eqName = SOME eqCI
    ==> interp S cval env (q_eqConst u) phi rho = cval eqName (Level_substFn phi [uParamName] [u])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[q_eqConst] THEN
  MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`;
    `rho:num->V`; `eqName`; `[u:klevel]`; `eqCI`] INTERP_ECONST_SOME) THEN
  ASM_REWRITE_TAC[eqCI; toConstantVal; cv_lparams]);;
let Q_REL_CORE = prove
 (`!S a. SetTheory S ==> st_piV S a (\x. st_piV S a (\y. st_typeU S 0)) = c_relSpace (st_core S) a`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[c_relSpace; ST_PIV_CORE; st_typeU; st_univ]);;
let Q_QUOT_APP = prove
 (`!S u a r. SetTheory S /\ st_mem S a (st_typeU S u) /\
    st_mem S r (c_relSpace (st_core S) a)
    ==> st_app S (st_app S (c_quotV (st_core S) u) a) r = c_quotSet (st_core S) u a r`,
  REWRITE_TAC[SET_THEORY; st_mem; st_typeU; st_univ; st_app] THEN SIMP_TAC[C_QUOTV_APP]);;
let Q_MK_APP = prove
 (`!S u a r x. SetTheory S /\ st_mem S a (st_typeU S u) /\
    st_mem S r (c_relSpace (st_core S) a) /\ st_mem S x a
    ==> st_app S (st_app S (st_app S (c_quotMkV (st_core S) u) a) r) x = c_quotClass (st_core S) u a r x`,
  REWRITE_TAC[SET_THEORY; st_mem; st_typeU; st_univ; st_app] THEN SIMP_TAC[C_QUOTMKV_APP]);;
let Q_EQ_APP = prove
 (`!S env cval u phi a x y. SetTheory S /\ EnvModel_pred S env cval /\ Env_find env eqName = SOME eqCI /\
    st_mem S a (st_typeU S (Level_eval phi u)) /\ st_mem S x a /\ st_mem S y a
    ==> st_app S (st_app S (st_app S (cval eqName (Level_substFn phi [uParamName] [u])) a) x) y =
      c_eqv (st_core S) x y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`; `eqCI`; `u:klevel`;
    `phi:kname->num`; `a:V`; `x:V`; `y:V`] EM_EQ_LAW) THEN
  ASM_SIMP_TAC[eqCI; toConstantVal; cv_lparams; st_eqv; ST_TRUTHVAL_CORE; c_eqv]);;
let () = Printf.printf "[QUOT INSTALL] Q_TYPE_INTERP\n%!";;
let Q_TYPE_INTERP = prove
 (`!S env cval phi rho. SetTheory S ==> interp S cval env q_type phi rho =
    st_piV S (st_typeU S (phi uParamName)) (\a. st_piV S (c_relSpace (st_core S) a) (\r. st_typeU S (phi uParamName)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[q_type; q_rel; q_u; interp; LEVEL_EVAL; ONE; vpush; Q_REL_CORE]);;
let () = Printf.printf "[QUOT INSTALL] Q_MK_INTERP\n%!";;
let Q_MK_INTERP = prove
 (`!S env cval phi rho. SetTheory S /\ Env_find env quotName = SOME q_raw /\
    (!psi. cval quotName psi = c_quotV (st_core S) (psi uParamName))
    ==> interp S cval env q_mkType phi rho =
    st_piV S (st_typeU S (phi uParamName)) (\a. st_piV S (c_relSpace (st_core S) a) (\r.
      st_piV S a (\x. c_quotSet (st_core S) (phi uParamName) a r)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[q_mkType; q_rel; q_ap2; interp; Q_QUOTCONST_INTERP;
    q_u; LEVEL_EVAL; num_CONV `2`; ONE; vpush; Q_REL_CORE] THEN
  MATCH_MP_TAC ST_PIV_CONGR THEN X_GEN_TAC `a:V` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC ST_PIV_CONGR THEN X_GEN_TAC `r:V` THEN DISCH_TAC THEN BETA_TAC THEN
  ASM_SIMP_TAC[Q_QUOT_APP]);;
let Q_FUN_APP = prove
 (`!S a d f x. SetTheory S /\ st_mem S f (st_piV S a (\x. d)) /\ st_mem S x a
    ==> st_mem S (st_app S f x) d`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC (BETA_RULE(ISPECL [`S:st_ops`; `a:V`; `\x:V. (d:V)`; `f:V`; `x:V`] ST_APP_MEM_PIV_ALL)) THEN
  ASM_REWRITE_TAC[]);;
let () = Printf.printf "[QUOT INSTALL] Q_LIFT_INTERP\n%!";;
let Q_LIFT_INTERP = prove
 (`!S env cval phi rho. SetTheory S /\ EnvModel_pred S env cval /\
    Env_find env quotName = SOME q_raw /\ Env_find env eqName = SOME eqCI /\
    (!psi. cval quotName psi = c_quotV (st_core S) (psi uParamName))
    ==> interp S cval env q_liftType phi rho =
    st_piV S (st_typeU S (phi uParamName)) (\a. st_piV S (c_relSpace (st_core S) a) (\r.
     st_piV S (st_typeU S (phi vParamName)) (\d. st_piV S (st_piV S a (\x. d)) (\f.
      st_piV S (c_quotInvSpace (st_core S) a r f) (\h.
       st_piV S (c_quotSet (st_core S) (phi uParamName) a r) (\q. d))))))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[q_liftType; q_rel; q_liftF; q_liftH; q_ap2; q_ap3;
    interp; Q_QUOTCONST_INTERP; Q_EQCONST_INTERP; q_u; q_v; LEVEL_EVAL;
    num_CONV `4`; num_CONV `3`; num_CONV `2`; ONE; vpush; Q_REL_CORE] THEN
  MATCH_MP_TAC ST_PIV_CONGR THEN X_GEN_TAC `a:V` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC ST_PIV_CONGR THEN X_GEN_TAC `r:V` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC ST_PIV_CONGR THEN X_GEN_TAC `d:V` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC ST_PIV_CONGR THEN X_GEN_TAC `f:V` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN
   `st_piV S a (\x. st_piV S a (\y. st_piV S (st_app S (st_app S r x) y) (\h.
     st_app S (st_app S (st_app S (cval eqName (Level_substFn phi [uParamName] [LParam vParamName])) d)
       (st_app S f x)) (st_app S f y)))) = c_quotInvSpace (st_core S) a r f`
   SUBST1_TAC THENL
   [REWRITE_TAC[c_quotInvSpace] THEN ASM_SIMP_TAC[GSYM ST_PIV_CORE; GSYM st_app] THEN
    MATCH_MP_TAC ST_PIV_CONGR THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC ST_PIV_CONGR THEN X_GEN_TAC `y:V` THEN DISCH_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC ST_PIV_CONGR THEN X_GEN_TAC `h:V` THEN DISCH_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC Q_EQ_APP THEN EXISTS_TAC `env:kenv` THEN ASM_REWRITE_TAC[LEVEL_EVAL] THEN
    ASM_MESON_TAC[Q_FUN_APP];
    ASM_SIMP_TAC[Q_QUOT_APP]]);;
let () = Printf.printf "[QUOT INSTALL] Q_IND_INTERP\n%!";;
let Q_IND_INTERP = prove
 (`!S env cval phi rho. SetTheory S /\
    Env_find env quotName = SOME q_raw /\ Env_find env quotMkName = SOME q_mkRaw /\
    (!psi. cval quotName psi = c_quotV (st_core S) (psi uParamName)) /\
    (!psi. cval quotMkName psi = c_quotMkV (st_core S) (psi uParamName))
    ==> interp S cval env q_indType phi rho =
    st_piV S (st_typeU S (phi uParamName)) (\a. st_piV S (c_relSpace (st_core S) a) (\r.
      st_piV S (c_quotIndMotive (st_core S) (phi uParamName) a r) (\motive.
        st_piV S (c_quotIndMinor (st_core S) (phi uParamName) a r motive) (\mk.
          st_piV S (c_quotSet (st_core S) (phi uParamName) a r) (\q. st_app S motive q)))))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[q_indType; q_rel; q_indMotive; q_indMinor; q_ap2; q_ap3;
    interp; Q_QUOTCONST_INTERP; Q_MKCONST_INTERP; q_u; LEVEL_EVAL;
    num_CONV `3`; num_CONV `2`; ONE; vpush; Q_REL_CORE] THEN
  MATCH_MP_TAC ST_PIV_CONGR THEN X_GEN_TAC `a:V` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC ST_PIV_CONGR THEN X_GEN_TAC `r:V` THEN DISCH_TAC THEN BETA_TAC THEN
  ASM_SIMP_TAC[Q_QUOT_APP; c_quotIndMotive; GSYM ST_PIV_CORE; GSYM st_univ; GSYM st_typeU] THEN
  MATCH_MP_TAC ST_PIV_CONGR THEN X_GEN_TAC `motive:V` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN
   `st_piV S a (\x. st_app S motive (st_app S (st_app S (st_app S (c_quotMkV (st_core S) (phi uParamName)) a) r) x)) =
    c_quotIndMinor (st_core S) (phi uParamName) a r motive`
   SUBST1_TAC THENL
   [REWRITE_TAC[c_quotIndMinor] THEN ASM_SIMP_TAC[GSYM ST_PIV_CORE; GSYM st_app] THEN
    MATCH_MP_TAC ST_PIV_CONGR THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN BETA_TAC THEN ASM_SIMP_TAC[Q_MK_APP];
    REFL_TAC]);;
let () = Printf.printf "[QUOT INSTALL] Q_SOUND_INTERP\n%!";;
let Q_SOUND_INTERP = prove
 (`!S env cval phi rho. SetTheory S /\ EnvModel_pred S env cval /\
    Env_find env quotName = SOME q_raw /\ Env_find env quotMkName = SOME q_mkRaw /\ Env_find env eqName = SOME eqCI /\
    (!psi. cval quotName psi = c_quotV (st_core S) (psi uParamName)) /\
    (!psi. cval quotMkName psi = c_quotMkV (st_core S) (psi uParamName))
    ==> interp S cval env q_soundType phi rho =
    st_piV S (st_typeU S (phi uParamName)) (\a. st_piV S (c_relSpace (st_core S) a) (\r.
      st_piV S a (\x. st_piV S a (\y. st_piV S (st_app S (st_app S r x) y) (\h.
        c_eqv (st_core S) (c_quotClass (st_core S) (phi uParamName) a r x)
          (c_quotClass (st_core S) (phi uParamName) a r y))))))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[q_soundType; q_rel; q_ap2; q_ap3;
    interp; Q_QUOTCONST_INTERP; Q_MKCONST_INTERP; Q_EQCONST_INTERP; q_u; LEVEL_EVAL;
    num_CONV `4`; num_CONV `3`; num_CONV `2`; ONE; vpush; Q_REL_CORE] THEN
  MATCH_MP_TAC ST_PIV_CONGR THEN X_GEN_TAC `a:V` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC ST_PIV_CONGR THEN X_GEN_TAC `r:V` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC ST_PIV_CONGR THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC ST_PIV_CONGR THEN X_GEN_TAC `y:V` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC ST_PIV_CONGR THEN X_GEN_TAC `h:V` THEN DISCH_TAC THEN BETA_TAC THEN
  ASM_SIMP_TAC[Q_QUOT_APP; Q_MK_APP] THEN MATCH_MP_TAC Q_EQ_APP THEN EXISTS_TAC `env:kenv` THEN
  ASM_REWRITE_TAC[LEVEL_EVAL] THEN REWRITE_TAC[st_mem; st_typeU; st_univ] THEN
  ASM_SIMP_TAC[C_QUOTSET_MEM_TYU; C_QUOTCLASS_MEM; GSYM SET_THEORY; GSYM st_mem; GSYM st_univ; GSYM st_typeU]);;
let Q_WD_TAC = REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[q_type; q_mkType; q_liftType; q_indType; q_soundType;
  q_rel; q_liftF; q_liftH; q_indMotive; q_indMinor; q_ap2; q_ap3; q_quotConst; q_mkConst; q_eqConst;
  WellDenoted; injectivity "option"; UNWIND_THM1; q_raw; q_mkRaw; eqCI; toConstantVal; cv_lparams; LENGTH];;
let Q_TYPE_WD = prove (`!S env cval phi rho. WellDenoted S cval env q_type phi rho`,Q_WD_TAC);;
let Q_MK_WD = prove
 (`!S env cval phi rho. Env_find env quotName = SOME q_raw ==> WellDenoted S cval env q_mkType phi rho`,Q_WD_TAC);;
let Q_LIFT_WD = prove
 (`!S env cval phi rho. Env_find env quotName = SOME q_raw /\ Env_find env eqName = SOME eqCI
    ==> WellDenoted S cval env q_liftType phi rho`,Q_WD_TAC);;
let Q_IND_WD = prove
 (`!S env cval phi rho. Env_find env quotName = SOME q_raw /\ Env_find env quotMkName = SOME q_mkRaw
    ==> WellDenoted S cval env q_indType phi rho`,Q_WD_TAC);;
let Q_SOUND_WD = prove
 (`!S env cval phi rho. Env_find env quotName = SOME q_raw /\ Env_find env quotMkName = SOME q_mkRaw /\
    Env_find env eqName = SOME eqCI ==> WellDenoted S cval env q_soundType phi rho`,Q_WD_TAC);;
let () = Printf.printf "[QUOT INSTALL] Q_FORMER_MODEL\n%!";;
let Q_FORMER_MODEL = prove
 (`!S env cval. SetTheory S /\ EnvModel_pred S env cval /\ Env_find env quotName = NONE
    ==> EnvModel_pred S (q_formerEnv env) (q_formerVal S cval)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `env:kenv`; `q_raw`;
    `\(cv:kname->(kname->num)->V) (psi:kname->num). c_quotV (st_core S) (psi uParamName)`;
    `cval:kname->(kname->num)->V`] EXTEND_ENVMODEL_PRED) THEN
  ASM_REWRITE_TAC[q_formerEnv; n_add; q_formerVal; q_raw; ci_name; toConstantVal; cv_name;
    cv_type; const_value; distinctness "option"; Q_NAMES] THEN
  ANTS_TAC THENL
   [REPEAT GEN_TAC THEN ASM_SIMP_TAC[Q_TYPE_WD; Q_TYPE_INTERP; ST_ISTY_PIV] THEN
    ASM_SIMP_TAC[ST_PIV_CORE; st_mem; st_typeU; st_univ] THEN
    MATCH_MP_TAC C_QUOTV_MEM THEN ASM_REWRITE_TAC[GSYM SET_THEORY]; SIMP_TAC[]]);;
let () = Printf.printf "[QUOT INSTALL] Q_MK_MODEL\n%!";;
let Q_MK_MODEL = prove
 (`!S env cval. SetTheory S /\ EnvModel_pred S (q_formerEnv env) (q_formerVal S cval) /\
    Env_find (q_formerEnv env) quotMkName = NONE
    ==> EnvModel_pred S (q_mkEnv env) (q_mkVal S cval)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `q_formerEnv env`; `q_mkRaw`;
    `\(cv:kname->(kname->num)->V) (psi:kname->num). c_quotMkV (st_core S) (psi uParamName)`;
    `q_formerVal S cval`] EXTEND_ENVMODEL_PRED) THEN
  ASM_REWRITE_TAC[q_mkEnv; n_add; q_mkVal; q_mkRaw; ci_name; toConstantVal; cv_name;
    cv_type; const_value; distinctness "option"; Q_NAMES] THEN
  ANTS_TAC THENL
   [REPEAT GEN_TAC THEN ASM_SIMP_TAC[Q_MK_WD; Q_MK_INTERP; Q_LOOKUPS; Q_VALUES; ST_ISTY_PIV] THEN
    ASM_SIMP_TAC[ST_PIV_CORE; st_mem; st_typeU; st_univ] THEN
    MATCH_MP_TAC C_QUOTMKV_MEM THEN ASM_REWRITE_TAC[GSYM SET_THEORY]; SIMP_TAC[]]);;
let () = Printf.printf "[QUOT INSTALL] Q_LIFT_MODEL\n%!";;
let Q_LIFT_MODEL = prove
 (`!S env cval. SetTheory S /\ EnvModel_pred S (q_mkEnv env) (q_mkVal S cval) /\
    Env_find env eqName = SOME eqCI /\ Env_find (q_mkEnv env) quotLiftName = NONE
    ==> EnvModel_pred S (q_liftEnv env) (q_liftVal S cval)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `q_mkEnv env`; `q_liftRaw`;
    `\(cv:kname->(kname->num)->V) (psi:kname->num). c_quotLiftV (st_core S) (psi uParamName) (psi vParamName)`;
    `q_mkVal S cval`] EXTEND_ENVMODEL_PRED) THEN
  ASM_REWRITE_TAC[q_liftEnv; n_add; q_liftVal; q_liftRaw; ci_name; toConstantVal; cv_name;
    cv_type; const_value; distinctness "option"; Q_NAMES] THEN
  ANTS_TAC THENL
   [REPEAT GEN_TAC THEN ASM_SIMP_TAC[Q_LIFT_WD; Q_LIFT_INTERP; Q_LOOKUPS; Q_VALUES; ST_ISTY_PIV] THEN
    ASM_SIMP_TAC[ST_PIV_CORE; st_mem; st_typeU; st_univ] THEN
    MATCH_MP_TAC C_QUOTLIFTV_MEM THEN ASM_REWRITE_TAC[GSYM SET_THEORY]; SIMP_TAC[]]);;
let () = Printf.printf "[QUOT INSTALL] Q_IND_MODEL\n%!";;
let Q_IND_MODEL = prove
 (`!S env cval. SetTheory S /\ EnvModel_pred S (q_liftEnv env) (q_liftVal S cval) /\
    Env_find (q_liftEnv env) quotIndName = NONE
    ==> EnvModel_pred S (q_indEnv env) (q_indVal S cval)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `q_liftEnv env`; `q_indRaw`;
    `\(cv:kname->(kname->num)->V) (psi:kname->num). c_quotIndV (st_core S)`;
    `q_liftVal S cval`] EXTEND_ENVMODEL_PRED) THEN
  ASM_REWRITE_TAC[q_indEnv; n_add; q_indVal; q_indRaw; ci_name; toConstantVal; cv_name;
    cv_type; const_value; distinctness "option"; Q_NAMES] THEN
  ANTS_TAC THENL
   [REPEAT GEN_TAC THEN ASM_SIMP_TAC[Q_IND_WD; Q_IND_INTERP; Q_LOOKUPS; Q_VALUES; ST_ISTY_PIV] THEN
    ASM_SIMP_TAC[ST_PIV_CORE; st_mem; st_typeU; st_univ; st_app] THEN
    MATCH_MP_TAC C_QUOTINDV_MEM THEN ASM_REWRITE_TAC[GSYM SET_THEORY]; SIMP_TAC[]]);;
let () = Printf.printf "[QUOT INSTALL] Q_SOUND_MODEL\n%!";;
let Q_SOUND_MODEL = prove
 (`!S env cval. SetTheory S /\ EnvModel_pred S (q_indEnv env) (q_indVal S cval) /\
    Env_find env eqName = SOME eqCI /\ Env_find (q_indEnv env) quotSoundName = NONE
    ==> EnvModel_pred S (q_installedEnv env) (q_soundVal S cval)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `q_indEnv env`; `q_soundRaw`;
    `\(cv:kname->(kname->num)->V) (psi:kname->num). c_quotSoundV (st_core S)`;
    `q_indVal S cval`] EXTEND_ENVMODEL_PRED) THEN
  ASM_REWRITE_TAC[q_installedEnv; n_add; q_soundVal; q_soundRaw; ci_name; toConstantVal; cv_name;
    cv_type; const_value; distinctness "option"; Q_NAMES] THEN
  ANTS_TAC THENL
   [REPEAT GEN_TAC THEN ASM_SIMP_TAC[Q_SOUND_WD; Q_SOUND_INTERP; Q_LOOKUPS; Q_VALUES; ST_ISTY_PIV] THEN
    ASM_SIMP_TAC[ST_PIV_CORE; st_mem; st_typeU; st_univ; st_app] THEN
    MATCH_MP_TAC C_QUOTSOUNDV_MEM THEN ASM_REWRITE_TAC[GSYM SET_THEORY]; SIMP_TAC[]]);;
let Q_INSTALL_PRED = prove
 (`!S env cval. SetTheory S /\ EnvModel_pred S env cval /\ Env_find env eqName = SOME eqCI /\
    Env_find env quotName = NONE /\ Env_find (q_formerEnv env) quotMkName = NONE /\
    Env_find (q_mkEnv env) quotLiftName = NONE /\ Env_find (q_liftEnv env) quotIndName = NONE /\
    Env_find (q_indEnv env) quotSoundName = NONE
    ==> EnvModel_pred S (q_installedEnv env) (q_soundVal S cval)`,
  MESON_TAC[Q_FORMER_MODEL; Q_MK_MODEL; Q_LIFT_MODEL; Q_IND_MODEL; Q_SOUND_MODEL]);;
let Q_INSTALL_MODEL = prove
 (`!S env. SetTheory S /\ EnvModel S env /\ Env_find env eqName = SOME eqCI /\
    Env_find env quotName = NONE /\ Env_find (q_formerEnv env) quotMkName = NONE /\
    Env_find (q_mkEnv env) quotLiftName = NONE /\ Env_find (q_liftEnv env) quotIndName = NONE /\
    Env_find (q_indEnv env) quotSoundName = NONE
    ==> EnvModel S (q_installedEnv env)`,
  REWRITE_TAC[ENVMODEL_DEF] THEN REPEAT STRIP_TAC THEN EXISTS_TAC `q_soundVal S cval` THEN
  MATCH_MP_TAC Q_INSTALL_PRED THEN ASM_REWRITE_TAC[]);;
let () = List.iter (fun (name,th) -> assert(hyp th = []); Printf.printf "[QUOT INSTALL VERIFIED] %s\n%!" name)
 ["Q_TYPE_INTERP",Q_TYPE_INTERP; "Q_MK_INTERP",Q_MK_INTERP; "Q_LIFT_INTERP",Q_LIFT_INTERP;
  "Q_IND_INTERP",Q_IND_INTERP; "Q_SOUND_INTERP",Q_SOUND_INTERP;
  "Q_INSTALL_PRED",Q_INSTALL_PRED; "Q_INSTALL_MODEL",Q_INSTALL_MODEL];;
end;;
