(* Constructed semantic installation of the pinned four-constant Nat block.
   The functor is instantiated after the checker's syntax and generic
   environment-extension theorems have been defined. *)
open Checker_foundation;;
open Set_model_nat;;
module Make (Checker : sig val facts : (string * thm) list end) = struct
let fact s = List.assoc s Checker.facts;;
let natName = fact "natName";;
let natZeroName = fact "natZeroName";;
let natSuccName = fact "natSuccName";;
let natRecName = fact "natRecName";;
let falseName = fact "falseName";;
let emptyName = fact "emptyName";;
let eqName = fact "eqName";;
let uParamName = fact "uParamName";;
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
let INTERP_ECONST_SOME = fact "INTERP_ECONST_SOME";;
let extend_cval = fact "extend_cval";;
let ENVMODEL_DEF = fact "ENVMODEL_DEF";;
let EXTEND_ENVMODEL_PRED = fact "EXTEND_ENVMODEL_PRED";;
let ST_PIV_CONGR = fact "ST_PIV_CONGR";;
let n_natT = new_definition `n_natT = EConst natName []`;;
let n_natRaw = new_definition `n_natRaw = CIIndAll (MK_constant_val natName [] (ESort (LSucc LZero)))
    (MK_ind_caps F NAnon 0 0 F 0 F NONE [natName] 0 [natZeroName; natSuccName])`;;
let n_zeroRaw = new_definition `n_zeroRaw = CICtor (MK_constant_val natZeroName [] n_natT) 0 0`;;
let n_succRaw = new_definition `n_succRaw = CICtor (MK_constant_val natSuccName [] (EForall n_natT n_natT)) 0 1`;;
let n_recMotive = new_definition `n_recMotive = EForall n_natT (ESort (LParam uParamName))`;;
let n_recSucc = new_definition
 `n_recSucc = EForall n_natT (EForall (EApp (EBVar 2) (EBVar 0))
   (EApp (EBVar 3) (EApp (EConst natSuccName []) (EBVar 1))))`;;
let n_recType = new_definition
 `n_recType = EForall n_recMotive (EForall (EApp (EBVar 0) (EConst natZeroName []))
    (EForall n_recSucc (EForall n_natT (EApp (EBVar 3) (EBVar 0)))))`;;
let n_recRaw = new_definition
 `n_recRaw = CIRec (MK_constant_val natRecName [uParamName] n_recType) 3 3
  [MK_rec_rule natZeroName 0 (ELam n_recMotive
    (ELam (EApp (EBVar 0) (EConst natZeroName [])) (ELam n_recSucc (EBVar 1))));
   MK_rec_rule natSuccName 1 (ELam n_recMotive
    (ELam (EApp (EBVar 0) (EConst natZeroName [])) (ELam n_recSucc
      (ELam n_natT (EApp (EApp (EBVar 1) (EBVar 0))
        (EApp (EApp (EApp (EApp (EConst natRecName [LParam uParamName])
          (EBVar 3)) (EBVar 2)) (EBVar 1)) (EBVar 0)))))))]`;;
let n_add = new_definition `n_add ci env = MK_env (CONS ci (env_consts env)) (env_tables env)`;;
let n_natEnv = new_definition `n_natEnv env = n_add n_natRaw env`;;
let n_zeroEnv = new_definition `n_zeroEnv env = n_add n_zeroRaw (n_natEnv env)`;;
let n_succEnv = new_definition `n_succEnv env = n_add n_succRaw (n_zeroEnv env)`;;
let n_installedEnv = new_definition `n_installedEnv env = n_add n_recRaw (n_succEnv env)`;;
let n_natVal = new_definition `n_natVal S cval = extend_cval natName (\psi. st_omega S) cval`;;
let n_zeroVal = new_definition `n_zeroVal S cval = extend_cval natZeroName (\psi. st_empty S) (n_natVal S cval)`;;
let n_succVal = new_definition `n_succVal S cval = extend_cval natSuccName (\psi. c_natSuccV (st_core S)) (n_zeroVal S cval)`;;
let n_recVal = new_definition `n_recVal S cval = extend_cval natRecName (\psi. c_natRecV (st_core S) (psi uParamName)) (n_succVal S cval)`;;
let () = Printf.printf "[NAT INSTALL] N_NAMES\n%!";;
let N_NAMES = prove
 (`~(natName = natZeroName) /\ ~(natName = natSuccName) /\ ~(natName = natRecName) /\
   ~(natZeroName = natSuccName) /\ ~(natZeroName = natRecName) /\ ~(natSuccName = natRecName) /\
   ~(natName = falseName) /\ ~(natName = emptyName) /\ ~(natName = eqName) /\
   ~(natZeroName = falseName) /\ ~(natZeroName = emptyName) /\ ~(natZeroName = eqName) /\
   ~(natSuccName = falseName) /\ ~(natSuccName = emptyName) /\ ~(natSuccName = eqName) /\
   ~(natRecName = falseName) /\ ~(natRecName = emptyName) /\ ~(natRecName = eqName)`,
  REWRITE_TAC[natName; natZeroName; natSuccName; natRecName; falseName; emptyName; eqName;
    injectivity "kname"; distinctness "kname"; injectivity "list"; distinctness "list"; ARITH_EQ]);;
let () = Printf.printf "[NAT INSTALL] N_LOOKUPS\n%!";;
let N_LOOKUPS = prove
 (`!env. Env_find (n_natEnv env) natName = SOME n_natRaw /\
    Env_find (n_zeroEnv env) natName = SOME n_natRaw /\
    Env_find (n_zeroEnv env) natZeroName = SOME n_zeroRaw /\
    Env_find (n_succEnv env) natName = SOME n_natRaw /\
    Env_find (n_succEnv env) natZeroName = SOME n_zeroRaw /\
    Env_find (n_succEnv env) natSuccName = SOME n_succRaw`,
  GEN_TAC THEN REWRITE_TAC[n_natEnv; n_zeroEnv; n_succEnv; n_add; ENV_FIND; env_consts;
    find_const; n_natRaw; n_zeroRaw; n_succRaw; ci_name; toConstantVal; cv_name] THEN
  REWRITE_TAC[N_NAMES; EQ_SYM_EQ]);;
let () = Printf.printf "[NAT INSTALL] N_VALUES\n%!";;
let N_VALUES = prove
 (`!S cval psi. n_natVal S cval natName psi = st_omega S /\
    n_zeroVal S cval natName psi = st_omega S /\ n_zeroVal S cval natZeroName psi = st_empty S /\
    n_succVal S cval natName psi = st_omega S /\ n_succVal S cval natZeroName psi = st_empty S /\
    n_succVal S cval natSuccName psi = c_natSuccV (st_core S)`,
  REWRITE_TAC[n_natVal; n_zeroVal; n_succVal; extend_cval; N_NAMES; EQ_SYM_EQ]);;
let () = Printf.printf "[NAT INSTALL] N_NATT_INTERP\n%!";;
let N_NATT_INTERP = prove
 (`!S env cval phi rho. Env_find env natName = SOME n_natRaw /\
    (!psi. cval natName psi = st_omega S) ==> interp S cval env n_natT phi rho = st_omega S`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[n_natT] THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `rho:num->V`;`natName`;`[]:klevel list`;`n_natRaw`] INTERP_ECONST_SOME) THEN ASM_REWRITE_TAC[]);;
let () = Printf.printf "[NAT INSTALL] N_NATT_WD\n%!";;
let N_NATT_WD = prove
 (`!S env cval phi rho. Env_find env natName = SOME n_natRaw ==> WellDenoted S cval env n_natT phi rho`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[n_natT; WellDenoted] THEN EXISTS_TAC `n_natRaw` THEN
  ASM_REWRITE_TAC[n_natRaw; toConstantVal; cv_lparams; LENGTH]);;
let () = Printf.printf "[NAT INSTALL] N_REC_WD\n%!";;
let N_REC_WD = prove
 (`!S env cval phi rho. Env_find env natName = SOME n_natRaw /\
    Env_find env natZeroName = SOME n_zeroRaw /\ Env_find env natSuccName = SOME n_succRaw
    ==> WellDenoted S cval env n_recType phi rho`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[n_recType; n_recMotive; n_recSucc; n_natT; WellDenoted;
    injectivity "option"; UNWIND_THM1; n_natRaw; n_zeroRaw; n_succRaw; toConstantVal; cv_lparams; LENGTH]);;
let () = Printf.printf "[NAT INSTALL] N_REC_INTERP\n%!";;
let N_REC_INTERP = prove
 (`!S env cval phi rho. SetTheory S /\
    Env_find env natName = SOME n_natRaw /\
    Env_find env natZeroName = SOME n_zeroRaw /\ Env_find env natSuccName = SOME n_succRaw /\
    (!psi. cval natName psi = st_omega S) /\
    (!psi. cval natZeroName psi = st_empty S) /\
    (!psi. cval natSuccName psi = c_natSuccV (st_core S))
    ==> interp S cval env n_recType phi rho = c_natRecType (st_core S) (phi uParamName)`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[n_recType; n_recMotive; n_recSucc; n_natT; interp;
    injectivity "option"; UNWIND_THM1; SELECT_REFL; EXISTS_REFL; GSYM EXISTS_REFL; LEVEL_EVAL;
    num_CONV `3`; num_CONV `2`; ONE; vpush] THEN
  REWRITE_TAC[c_natRecType; c_natMotiveSpace; c_natStepSpace] THEN
  ASM_SIMP_TAC[GSYM ST_PIV_CORE; GSYM st_omega; GSYM st_app;
    GSYM ST_EMPTY_CORE; GSYM st_univ; GSYM st_typeU] THEN
  MATCH_MP_TAC ST_PIV_CONGR THEN X_GEN_TAC `motive:V` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC ST_PIV_CONGR THEN X_GEN_TAC `z:V` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN
    `st_piV S (st_omega S) (\n. st_piV S (st_app S motive n)
       (\ih. st_app S motive (st_app S (c_natSuccV (st_core S)) n))) =
     st_piV S (st_omega S) (\n. st_piV S (st_app S motive n)
       (\ih. st_app S motive (c_vsucc (st_core S) n)))`
    SUBST1_TAC THENL
  [MATCH_MP_TAC ST_PIV_CONGR THEN GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN
   MATCH_MP_TAC ST_PIV_CONGR THEN GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN AP_TERM_TAC THEN
   REWRITE_TAC[st_app] THEN MATCH_MP_TAC C_NATSUCCV_APP THEN
   ASM_REWRITE_TAC[GSYM SET_THEORY; GSYM st_mem; GSYM st_omega];
   REFL_TAC]);;
let () = Printf.printf "[NAT INSTALL] N_NAT_MODEL\n%!";;
let N_NAT_MODEL = prove
 (`!S env cval. SetTheory S /\ EnvModel_pred S env cval /\ Env_find env natName = NONE
    ==> EnvModel_pred S (n_natEnv env) (n_natVal S cval)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `env:kenv`; `n_natRaw`;
    `\(cv:kname->(kname->num)->V) (psi:kname->num). st_omega S`;
    `cval:kname->(kname->num)->V`] EXTEND_ENVMODEL_PRED) THEN
  ASM_SIMP_TAC[n_natRaw; n_natEnv; n_add; n_natVal; ci_name; toConstantVal; cv_name;
    cv_type; const_value; distinctness "option"; N_NAMES; WellDenoted; interp;
    LEVEL_EVAL; ST_ISTY_TYPEU; ST_OMEGA_MEM_TYPEU; NOT_SUC]);;
let () = Printf.printf "[NAT INSTALL] N_ZERO_MODEL\n%!";;
let N_ZERO_MODEL = prove
 (`!S env cval. SetTheory S /\ EnvModel_pred S (n_natEnv env) (n_natVal S cval) /\
    Env_find (n_natEnv env) natZeroName = NONE
    ==> EnvModel_pred S (n_zeroEnv env) (n_zeroVal S cval)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `n_natEnv env`; `n_zeroRaw`;
    `\(cv:kname->(kname->num)->V) (psi:kname->num). st_empty S`;
    `n_natVal S cval`] EXTEND_ENVMODEL_PRED) THEN
  ASM_REWRITE_TAC[n_zeroEnv; n_add; n_zeroVal; n_zeroRaw; ci_name; toConstantVal; cv_name;
    cv_type; const_value; distinctness "option"; N_NAMES] THEN
  ANTS_TAC THENL
  [REPEAT GEN_TAC THEN ASM_SIMP_TAC[N_NATT_WD; N_NATT_INTERP; N_LOOKUPS; N_VALUES] THEN
   ASM_SIMP_TAC[ST_ISTY_CORE; ST_EMPTY_CORE; st_mem; st_omega] THEN
   ASM_MESON_TAC[SET_THEORY; C_IS_TY_OMEGA; C_EMPTY_MEM_OMEGA];
   SIMP_TAC[]]);;
let () = Printf.printf "[NAT INSTALL] N_SUCC_MODEL\n%!";;
let N_SUCC_MODEL = prove
 (`!S env cval. SetTheory S /\ EnvModel_pred S (n_zeroEnv env) (n_zeroVal S cval) /\
    Env_find (n_zeroEnv env) natSuccName = NONE
    ==> EnvModel_pred S (n_succEnv env) (n_succVal S cval)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `n_zeroEnv env`; `n_succRaw`;
    `\(cv:kname->(kname->num)->V) (psi:kname->num). c_natSuccV (st_core S)`;
    `n_zeroVal S cval`] EXTEND_ENVMODEL_PRED) THEN
  ASM_REWRITE_TAC[n_succEnv; n_add; n_succVal; n_succRaw; ci_name; toConstantVal; cv_name;
    cv_type; const_value; distinctness "option"; N_NAMES] THEN
  ANTS_TAC THENL
  [REPEAT GEN_TAC THEN ASM_SIMP_TAC[WellDenoted; interp; N_NATT_WD; N_NATT_INTERP; N_LOOKUPS; N_VALUES] THEN
   ASM_SIMP_TAC[ST_ISTY_CORE; ST_PIV_CORE; st_mem; st_omega] THEN
   CONJ_TAC THENL
   [MATCH_MP_TAC C_IS_TY_PIV THEN ASM_REWRITE_TAC[GSYM SET_THEORY];
    MATCH_MP_TAC C_NATSUCCV_MEM THEN ASM_REWRITE_TAC[GSYM SET_THEORY]];
   SIMP_TAC[]]);;
let () = Printf.printf "[NAT INSTALL] N_REC_MODEL\n%!";;
let N_REC_MODEL = prove
 (`!S env cval. SetTheory S /\ EnvModel_pred S (n_succEnv env) (n_succVal S cval) /\
    Env_find (n_succEnv env) natRecName = NONE
    ==> EnvModel_pred S (n_installedEnv env) (n_recVal S cval)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `n_succEnv env`; `n_recRaw`;
    `\(cv:kname->(kname->num)->V) (psi:kname->num). c_natRecV (st_core S) (psi uParamName)`;
    `n_succVal S cval`] EXTEND_ENVMODEL_PRED) THEN
  ASM_REWRITE_TAC[n_installedEnv; n_add; n_recVal; n_recRaw; ci_name; toConstantVal; cv_name;
    cv_type; const_value; distinctness "option"; N_NAMES] THEN
  ANTS_TAC THENL
  [REPEAT GEN_TAC THEN ASM_SIMP_TAC[N_REC_WD; N_REC_INTERP; N_LOOKUPS; N_VALUES] THEN
   ASM_SIMP_TAC[ST_ISTY_CORE; st_mem] THEN
   CONJ_TAC THENL
   [REWRITE_TAC[c_natRecType] THEN MATCH_MP_TAC C_IS_TY_PIV THEN ASM_REWRITE_TAC[GSYM SET_THEORY];
    MATCH_MP_TAC C_NATRECV_MEM THEN ASM_REWRITE_TAC[GSYM SET_THEORY]];
   SIMP_TAC[]]);;
let () = Printf.printf "[NAT INSTALL] N_INSTALL_MODEL\n%!";;
let N_INSTALL_MODEL = prove
 (`!S env. SetTheory S /\ EnvModel S env /\
    Env_find env natName = NONE /\ Env_find (n_natEnv env) natZeroName = NONE /\
    Env_find (n_zeroEnv env) natSuccName = NONE /\ Env_find (n_succEnv env) natRecName = NONE
    ==> EnvModel S (n_installedEnv env)`,
  REWRITE_TAC[ENVMODEL_DEF] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `n_recVal S cval` THEN
  ASM_MESON_TAC[N_NAT_MODEL; N_ZERO_MODEL; N_SUCC_MODEL; N_REC_MODEL]);;
let N_INSTALL_PRED = prove
 (`!S env cval. SetTheory S /\ EnvModel_pred S env cval /\
    Env_find env natName = NONE /\ Env_find (n_natEnv env) natZeroName = NONE /\
    Env_find (n_zeroEnv env) natSuccName = NONE /\ Env_find (n_succEnv env) natRecName = NONE
    ==> EnvModel_pred S (n_installedEnv env) (n_recVal S cval)`,
  MESON_TAC[N_NAT_MODEL; N_ZERO_MODEL; N_SUCC_MODEL; N_REC_MODEL]);;
let N_INSTALLED_LOOKUPS = prove
 (`!env. Env_find (n_installedEnv env) natName = SOME n_natRaw /\
    Env_find (n_installedEnv env) natZeroName = SOME n_zeroRaw /\
    Env_find (n_installedEnv env) natSuccName = SOME n_succRaw /\
    Env_find (n_installedEnv env) natRecName = SOME n_recRaw`,
  GEN_TAC THEN REWRITE_TAC[n_installedEnv; n_add; ENV_FIND; env_consts;
    find_const; n_recRaw; ci_name; toConstantVal; cv_name] THEN
  REWRITE_TAC[N_NAMES; EQ_SYM_EQ; GSYM ENV_FIND; N_LOOKUPS]);;
let N_INSTALLED_VALUES = prove
 (`!S cval psi. n_recVal S cval natName psi = st_omega S /\
    n_recVal S cval natZeroName psi = st_empty S /\
    n_recVal S cval natSuccName psi = c_natSuccV (st_core S) /\
    n_recVal S cval natRecName psi = c_natRecV (st_core S) (psi uParamName)`,
  REWRITE_TAC[n_recVal; extend_cval; N_NAMES; EQ_SYM_EQ; N_VALUES]);;
let () = List.iter (fun (name,th) ->
  if hyp th <> [] then failwith (name ^ ": open hypotheses") else
  Printf.printf "[NAT INSTALL VERIFIED] %s\n%!" name)
  ["N_REC_INTERP",N_REC_INTERP; "N_INSTALL_MODEL",N_INSTALL_MODEL;
   "N_INSTALL_PRED",N_INSTALL_PRED; "N_INSTALLED_LOOKUPS",N_INSTALLED_LOOKUPS;
   "N_INSTALLED_VALUES",N_INSTALLED_VALUES];;
end;;
