(* Complete False and Empty installations, including empty eliminators. *)
open Checker_foundation;;
open Set_model_quot;;
module Make (Checker : sig val facts : (string * thm) list end) = struct
let fact s = List.assoc s Checker.facts;;
let falseName = fact "falseName";;
let emptyName = fact "emptyName";;
let eqName = fact "eqName";;
let falseRecName = fact "falseRecName";;
let emptyRecName = fact "emptyRecName";;
let uParamName = fact "uParamName";;
let falseCI = fact "falseCI";;
let emptyCI = fact "emptyCI";;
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
let extend_cval = fact "extend_cval";;
let ENVMODEL_DEF = fact "ENVMODEL_DEF";;
let EXTEND_ENVMODEL_PRED = fact "EXTEND_ENVMODEL_PRED";;
let FALSE_EMPTY_EQ_DISTINCT = fact "FALSE_EMPTY_EQ_DISTINCT";;
let n_add = fact "n_add";;
let z_recType = new_definition
 `z_recType carrier = EForall (EForall (EConst carrier []) (ESort (LParam uParamName)))
    (EForall (EConst carrier []) (EApp (EBVar 1) (EBVar 0)))`;;
let z_recRaw = new_definition
 `z_recRaw carrier recursor = CIRec (MK_constant_val recursor [uParamName] (z_recType carrier)) 1 1 []`;;
let z_falseRec = new_definition `z_falseRec = z_recRaw falseName falseRecName`;;
let z_emptyRec = new_definition `z_emptyRec = z_recRaw emptyName emptyRecName`;;
let z_falseEnv = new_definition `z_falseEnv env = n_add falseCI env`;;
let z_emptyEnv = new_definition `z_emptyEnv env = n_add emptyCI env`;;
let z_falseInstalled = new_definition `z_falseInstalled env = n_add z_falseRec (z_falseEnv env)`;;
let z_emptyInstalled = new_definition `z_emptyInstalled env = n_add z_emptyRec (z_emptyEnv env)`;;
let z_falseVal = new_definition `z_falseVal S cval = extend_cval falseName (\psi. st_empty S) cval`;;
let z_emptyVal = new_definition `z_emptyVal S cval = extend_cval emptyName (\psi. st_empty S) cval`;;
let Z_NAMES = prove
 (`~(falseRecName = falseName) /\ ~(falseRecName = emptyName) /\ ~(falseRecName = eqName) /\
   ~(emptyRecName = falseName) /\ ~(emptyRecName = emptyName) /\ ~(emptyRecName = eqName)`,
  REWRITE_TAC[falseRecName; emptyRecName; falseName; emptyName; eqName;
    injectivity "kname"; distinctness "kname"; injectivity "list"; distinctness "list"; ARITH_EQ]);;
let () = Printf.printf "[ZERO INSTALL] Z_REC_PROPS\n%!";;
let Z_REC_PROPS = prove
 (`!S env cval carrier ci phi rho. SetTheory S /\ Env_find env carrier = SOME ci /\
    cv_lparams (toConstantVal ci) = [] /\ (!psi. cval carrier psi = st_empty S)
    ==> WellDenoted S cval env (z_recType carrier) phi rho /\
      st_IsTy S (interp S cval env (z_recType carrier) phi rho) /\
      st_mem S (st_pt S) (interp S cval env (z_recType carrier) phi rho)`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[z_recType; WellDenoted; interp; injectivity "option"; UNWIND_THM1;
    SELECT_REFL; EXISTS_REFL; GSYM EXISTS_REFL; LENGTH; ONE; vpush; LEVEL_EVAL] THEN
  ASM_SIMP_TAC[ST_ISTY_PIV; ST_PIV_CORE; st_mem; st_pt; ST_EMPTY_CORE] THEN
  MATCH_MP_TAC C_PT_MEM_PIV THEN ASM_SIMP_TAC[GSYM SET_THEORY; C_IS_TY_PIV] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC C_PT_MEM_PIV THEN ASM_REWRITE_TAC[GSYM SET_THEORY] THEN
  ASM_MESON_TAC[C_NOT_MEM_EMPTY; SET_THEORY]);;
let () = Printf.printf "[ZERO INSTALL] Z_FALSE_FORMER\n%!";;
let Z_FALSE_FORMER = prove
 (`!S env cval. SetTheory S /\ EnvModel_pred S env cval /\ Env_find env falseName = NONE
    ==> EnvModel_pred S (z_falseEnv env) (z_falseVal S cval)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `env:kenv`; `falseCI`;
    `\(cv:kname->(kname->num)->V) (psi:kname->num). st_empty S`;
    `cval:kname->(kname->num)->V`] EXTEND_ENVMODEL_PRED) THEN
  ASM_SIMP_TAC[z_falseEnv; n_add; z_falseVal; falseCI; ci_name; toConstantVal; cv_name;
    cv_type; const_value; distinctness "option"; FALSE_EMPTY_EQ_DISTINCT; WellDenoted; interp;
    LEVEL_EVAL; ST_ISTY_TYPEU; ST_EMPTY_MEM_TYPEU]);;
let () = Printf.printf "[ZERO INSTALL] Z_EMPTY_FORMER\n%!";;
let Z_EMPTY_FORMER = prove
 (`!S env cval. SetTheory S /\ EnvModel_pred S env cval /\ Env_find env emptyName = NONE
    ==> EnvModel_pred S (z_emptyEnv env) (z_emptyVal S cval)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `env:kenv`; `emptyCI`;
    `\(cv:kname->(kname->num)->V) (psi:kname->num). st_empty S`;
    `cval:kname->(kname->num)->V`] EXTEND_ENVMODEL_PRED) THEN
  ASM_SIMP_TAC[z_emptyEnv; n_add; z_emptyVal; emptyCI; ci_name; toConstantVal; cv_name;
    cv_type; const_value; distinctness "option"; FALSE_EMPTY_EQ_DISTINCT; WellDenoted; interp;
    LEVEL_EVAL; ST_ISTY_TYPEU; ST_EMPTY_MEM_TYPEU]);;
let () = Printf.printf "[ZERO INSTALL] Z_REC_MODEL\n%!";;
let Z_REC_MODEL = prove
 (`!S env cval carrier recursor ci. SetTheory S /\ EnvModel_pred S env cval /\
    Env_find env carrier = SOME ci /\ cv_lparams (toConstantVal ci) = [] /\
    (!psi. cval carrier psi = st_empty S) /\ Env_find env recursor = NONE /\
    ~(recursor = falseName) /\ ~(recursor = emptyName) /\ ~(recursor = eqName)
    ==> EnvModel_pred S (n_add (z_recRaw carrier recursor) env)
      (extend_cval recursor (\psi. st_pt S) cval)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `env:kenv`; `z_recRaw carrier recursor`;
    `\(cv:kname->(kname->num)->V) (psi:kname->num). st_pt S`;
    `cval:kname->(kname->num)->V`] EXTEND_ENVMODEL_PRED) THEN
  ASM_REWRITE_TAC[n_add; z_recRaw; ci_name; toConstantVal; cv_name;
    cv_type; const_value; distinctness "option"] THEN
  ANTS_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC Z_REC_PROPS THEN EXISTS_TAC `ci:constant_info` THEN ASM_REWRITE_TAC[];
    SIMP_TAC[]]);;
let () = Printf.printf "[ZERO INSTALL] Z_FALSE_INSTALL\n%!";;
let Z_FALSE_INSTALL = prove
 (`!S env. SetTheory S /\ EnvModel S env /\ Env_find env falseName = NONE /\
    Env_find (z_falseEnv env) falseRecName = NONE ==> EnvModel S (z_falseInstalled env)`,
  REWRITE_TAC[ENVMODEL_DEF] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `extend_cval falseRecName (\psi. st_pt S) (z_falseVal S cval)` THEN
  REWRITE_TAC[z_falseInstalled; z_falseRec] THEN MATCH_MP_TAC Z_REC_MODEL THEN
  EXISTS_TAC `falseCI` THEN ASM_REWRITE_TAC[Z_NAMES] THEN
  CONJ_TAC THENL [MATCH_MP_TAC Z_FALSE_FORMER THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[z_falseEnv; n_add; ENV_FIND; env_consts; find_const; falseCI; ci_name;
    toConstantVal; cv_name; cv_lparams; z_falseVal; extend_cval]);;
let () = Printf.printf "[ZERO INSTALL] Z_EMPTY_INSTALL\n%!";;
let Z_EMPTY_INSTALL = prove
 (`!S env. SetTheory S /\ EnvModel S env /\ Env_find env emptyName = NONE /\
    Env_find (z_emptyEnv env) emptyRecName = NONE ==> EnvModel S (z_emptyInstalled env)`,
  REWRITE_TAC[ENVMODEL_DEF] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `extend_cval emptyRecName (\psi. st_pt S) (z_emptyVal S cval)` THEN
  REWRITE_TAC[z_emptyInstalled; z_emptyRec] THEN MATCH_MP_TAC Z_REC_MODEL THEN
  EXISTS_TAC `emptyCI` THEN ASM_REWRITE_TAC[Z_NAMES] THEN
  CONJ_TAC THENL [MATCH_MP_TAC Z_EMPTY_FORMER THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[z_emptyEnv; n_add; ENV_FIND; env_consts; find_const; emptyCI; ci_name;
    toConstantVal; cv_name; cv_lparams; z_emptyVal; extend_cval]);;
let () = List.iter (fun (name,th) -> assert(hyp th = []); Printf.printf "[ZERO INSTALL VERIFIED] %s\n%!" name)
 ["Z_REC_PROPS",Z_REC_PROPS; "Z_FALSE_INSTALL",Z_FALSE_INSTALL; "Z_EMPTY_INSTALL",Z_EMPTY_INSTALL];;
end;;
