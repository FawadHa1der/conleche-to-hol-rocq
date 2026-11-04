(* The source installs both empty carriers with their actual recursors. *)
open Con_leche;;
open Spine_model;;
open Graded_kernel;;
open Recursor_transfer;;
open Source_basis_stage;;
open Source_basis_grading;;
let SOURCE_EMPTY_ISTY = prove
 (`!S. SetTheory S ==> st_IsTy S (st_empty S)`,
  MESON_TAC[ST_EMPTY_MEM_TYPEU; ST_ISTY_OF_MEM_TYPEU]);;
let SOURCE_ZERO_REC_GRADED = prove
 (`!S env cval carrier ci phi rho. SetTheory S /\ Env_find env carrier=SOME ci /\
    cv_lparams(toConstantVal ci)=[] /\ (!psi. cval carrier psi=st_empty S) ==>
    GradedDenoted S cval env (z_recType carrier) phi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[z_recType; GradedDenoted; interp; injectivity "option"; UNWIND_THM1;
    SELECT_REFL; EXISTS_REFL; GSYM EXISTS_REFL; LENGTH] THEN
  ASM_SIMP_TAC[SOURCE_EMPTY_ISTY; ST_NOT_MEM_EMPTY; ST_ISTY_PIV]);;
let SOURCE_FALSE_FORMER_GRADED = prove
 (`!S env cval. SetTheory S /\ GradedEnvModel S env cval /\ Env_find env falseName=NONE ==>
    GradedEnvModel S (z_falseEnv env) (z_falseVal S cval)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`falseCI`;`\psi:kname->num. st_empty S`] SOURCE_GRADED_MODEL_LIFT) THEN
  REWRITE_TAC[ci_name; falseCI; toConstantVal; cv_name; cv_type; const_value; distinctness "option"; GradedDenoted] THEN
  ASM_REWRITE_TAC[GSYM falseCI; GSYM z_falseEnv; GSYM z_falseVal] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC Z_FALSE_FORMER THEN ASM_MESON_TAC[GEM_LEGACY]);;
let SOURCE_EMPTY_FORMER_GRADED = prove
 (`!S env cval. SetTheory S /\ GradedEnvModel S env cval /\ Env_find env emptyName=NONE ==>
    GradedEnvModel S (z_emptyEnv env) (z_emptyVal S cval)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`emptyCI`;`\psi:kname->num. st_empty S`] SOURCE_GRADED_MODEL_LIFT) THEN
  REWRITE_TAC[ci_name; emptyCI; toConstantVal; cv_name; cv_type; const_value; distinctness "option"; GradedDenoted] THEN
  ASM_REWRITE_TAC[GSYM emptyCI; GSYM z_emptyEnv; GSYM z_emptyVal] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC Z_EMPTY_FORMER THEN ASM_MESON_TAC[GEM_LEGACY]);;
let SOURCE_ZERO_REC_MODEL = prove
 (`!S env cval carrier recursor ci. SetTheory S /\ GradedEnvModel S env cval /\
    Env_find env carrier=SOME ci /\ cv_lparams(toConstantVal ci)=[] /\ (!psi. cval carrier psi=st_empty S) /\
    Env_find env recursor=NONE /\ ~(recursor=falseName) /\ ~(recursor=emptyName) /\ ~(recursor=eqName) ==>
    GradedEnvModel S (n_add (z_recRaw carrier recursor) env) (extend_cval recursor (\psi. st_pt S) cval)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`z_recRaw carrier recursor`;`\psi:kname->num. st_pt S`] SOURCE_GRADED_MODEL_LIFT) THEN
  REWRITE_TAC[ci_name; z_recRaw; toConstantVal; cv_name; cv_type; const_value; distinctness "option"] THEN
  ASM_REWRITE_TAC[GSYM z_recRaw] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC Z_REC_MODEL THEN EXISTS_TAC `ci:constant_info` THEN ASM_MESON_TAC[GEM_LEGACY];
    REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`z_recType carrier`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
      `z_recRaw carrier recursor`;`\psi:kname->num. st_pt S`;`phi:kname->num`;`rho:num->V`] GRADED_EXTEND) THEN
    ASM_REWRITE_TAC[ci_name; z_recRaw; toConstantVal; cv_name; GSYM n_add] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC SOURCE_ZERO_REC_GRADED THEN EXISTS_TAC `ci:constant_info` THEN ASM_REWRITE_TAC[]]);;
let SOURCE_FALSE_INSTALL_GRADED = prove
 (`!S env cval. SetTheory S /\ GradedEnvModel S env cval /\ Env_find env falseName=NONE /\
    Env_find (z_falseEnv env) falseRecName=NONE ==>
    GradedEnvModel S (z_falseInstalled env) (extend_cval falseRecName (\psi. st_pt S) (z_falseVal S cval))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[z_falseInstalled; z_falseRec] THEN
  MATCH_MP_TAC SOURCE_ZERO_REC_MODEL THEN EXISTS_TAC `falseCI` THEN ASM_REWRITE_TAC[Z_NAMES] THEN
  CONJ_TAC THENL [MATCH_MP_TAC SOURCE_FALSE_FORMER_GRADED THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[z_falseEnv; n_add; ENV_FIND; env_consts; find_const; falseCI; ci_name;
    toConstantVal; cv_name; cv_lparams; z_falseVal; extend_cval]);;
let SOURCE_EMPTY_INSTALL_GRADED = prove
 (`!S env cval. SetTheory S /\ GradedEnvModel S env cval /\ Env_find env emptyName=NONE /\
    Env_find (z_emptyEnv env) emptyRecName=NONE ==>
    GradedEnvModel S (z_emptyInstalled env) (extend_cval emptyRecName (\psi. st_pt S) (z_emptyVal S cval))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[z_emptyInstalled; z_emptyRec] THEN
  MATCH_MP_TAC SOURCE_ZERO_REC_MODEL THEN EXISTS_TAC `emptyCI` THEN ASM_REWRITE_TAC[Z_NAMES] THEN
  CONJ_TAC THENL [MATCH_MP_TAC SOURCE_EMPTY_FORMER_GRADED THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[z_emptyEnv; n_add; ENV_FIND; env_consts; find_const; emptyCI; ci_name;
    toConstantVal; cv_name; cv_lparams; z_emptyVal; extend_cval]);;
let SOURCE_FALSE_BASIS_GRADED = prove
 (`!S env cval out. SetTheory S /\ GradedEnvModel S env cval /\ source_checkBasis env BasisFalse=INR out ==>
    GradedEnvModel S out (extend_cval falseRecName (\psi. st_pt S) (z_falseVal S cval))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_BASIS_RUN; SOURCE_BASIS_PREREQUISITE; SOURCE_BASIS_INSTALLED_EXACT;
    SOURCE_BASIS_DECLARATIONS; SOURCE_BASIS_FRESH; SOURCE_BASIS_NAMES] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_FALSE_INSTALL_GRADED THEN ASM_REWRITE_TAC[z_falseEnv]);;
let SOURCE_EMPTY_BASIS_GRADED = prove
 (`!S env cval out. SetTheory S /\ GradedEnvModel S env cval /\ source_checkBasis env BasisEmpty=INR out ==>
    GradedEnvModel S out (extend_cval emptyRecName (\psi. st_pt S) (z_emptyVal S cval))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_BASIS_RUN; SOURCE_BASIS_PREREQUISITE; SOURCE_BASIS_INSTALLED_EXACT;
    SOURCE_BASIS_DECLARATIONS; SOURCE_BASIS_FRESH; SOURCE_BASIS_NAMES] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_EMPTY_INSTALL_GRADED THEN ASM_REWRITE_TAC[z_emptyEnv]);;
let source_zero_grading_theorems = [
 "SOURCE_FALSE_BASIS_GRADED",SOURCE_FALSE_BASIS_GRADED;
 "SOURCE_EMPTY_BASIS_GRADED",SOURCE_EMPTY_BASIS_GRADED;
 "SOURCE_EMPTY_ISTY",SOURCE_EMPTY_ISTY;
 "SOURCE_ZERO_REC_GRADED",SOURCE_ZERO_REC_GRADED;
 "SOURCE_FALSE_FORMER_GRADED",SOURCE_FALSE_FORMER_GRADED;
 "SOURCE_EMPTY_FORMER_GRADED",SOURCE_EMPTY_FORMER_GRADED;
 "SOURCE_ZERO_REC_MODEL",SOURCE_ZERO_REC_MODEL;
 "SOURCE_FALSE_INSTALL_GRADED",SOURCE_FALSE_INSTALL_GRADED;
 "SOURCE_EMPTY_INSTALL_GRADED",SOURCE_EMPTY_INSTALL_GRADED];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE ZERO GRADING VERIFIED] %s\n%!" name) source_zero_grading_theorems;;
