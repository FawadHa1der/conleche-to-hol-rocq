(* The exact Quot basis stage installs a graded model for all five constants. *)
open Con_leche;;
open Spine_model;;
open Graded_kernel;;
open Recursor_transfer;;
open Source_basis_stage;;
open Source_basis_grading;;
open Source_quot_execution;;
open Source_quot_signatures;;
open Source_quot_lift_signature;;
open Source_quot_ind_signature;;
open Source_quot_sound_signature;;
let SOURCE_QUOT_INSTALLED_EQ = prove
 (`!env. Env_find (q_installedEnv env) eqName=Env_find env eqName`,
  REWRITE_TAC[q_installedEnv; n_add; ENV_FIND; env_consts; find_const; q_soundRaw; ci_name; toConstantVal; cv_name] THEN
  REWRITE_TAC[Q_NAMES; EQ_SYM_EQ; GSYM ENV_FIND; Q_LOOKUPS]);;
let SOURCE_QUOT_INSTALLED_FORMERS = prove
 (`!S cval psi. q_soundVal S cval quotName psi=c_quotV (st_core S) (psi uParamName) /\
    q_soundVal S cval quotMkName psi=c_quotMkV (st_core S) (psi uParamName)`,
  REWRITE_TAC[q_soundVal; extend_cval; Q_NAMES; EQ_SYM_EQ; Q_VALUES]);;
let SOURCE_QUOT_TYPES_GRADED = prove
 (`!S env cval ci phi rho. SetTheory S /\ EnvModel_pred S (q_installedEnv env) (q_soundVal S cval) /\
    Env_find env eqName=SOME eqCI /\ MEM ci (source_basisDeclarations BasisQuot) ==>
    GradedDenoted S (q_soundVal S cval) (q_installedEnv env) (cv_type(toConstantVal ci)) phi rho /\ const_value ci=NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BASIS_DECLARATIONS; MEM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[q_raw; q_mkRaw; q_liftRaw; q_indRaw; q_soundRaw; toConstantVal; cv_type; const_value] THEN
  ASM_SIMP_TAC[SOURCE_QUOT_TYPE_GRADED; SOURCE_QUOT_MKTYPE_GRADED; SOURCE_QUOT_LIFTTYPE_GRADED; SOURCE_QUOT_INDTYPE_GRADED;
    SOURCE_QUOT_SOUNDTYPE_GRADED; SOURCE_QUOT_INSTALLED_LOOKUPS; SOURCE_QUOT_INSTALLED_FORMERS; SOURCE_QUOT_INSTALLED_EQ]);;
let SOURCE_QUOT_TRANSFER = prove
 (`!S env cval. Env_find env quotName=NONE /\ Env_find (q_formerEnv env) quotMkName=NONE /\
    Env_find (q_mkEnv env) quotLiftName=NONE /\ Env_find (q_liftEnv env) quotIndName=NONE /\
    Env_find (q_indEnv env) quotSoundName=NONE ==> GradedTransfer S cval env (q_soundVal S cval) (q_installedEnv env)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `GradedTransfer S (cval) (env) (q_formerVal S cval) (q_formerEnv env)` ASSUME_TAC THENL
   [REWRITE_TAC[q_formerVal; q_formerEnv; n_add] THEN
    MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`q_raw`;`\psi:kname->num. c_quotV (st_core S) (psi uParamName)`] GRADED_TRANSFER_FRESH) THEN
    ASM_REWRITE_TAC[ci_name; q_raw; toConstantVal; cv_name]; ALL_TAC] THEN
  SUBGOAL_THEN `GradedTransfer S (q_formerVal S cval) (q_formerEnv env) (q_mkVal S cval) (q_mkEnv env)` ASSUME_TAC THENL
   [REWRITE_TAC[q_mkVal; q_mkEnv; n_add] THEN
    MP_TAC(ISPECL [`S:st_ops`;`q_formerVal S cval`;`q_formerEnv env`;`q_mkRaw`;`\psi:kname->num. c_quotMkV (st_core S) (psi uParamName)`] GRADED_TRANSFER_FRESH) THEN
    ASM_REWRITE_TAC[ci_name; q_mkRaw; toConstantVal; cv_name]; ALL_TAC] THEN
  SUBGOAL_THEN `GradedTransfer S (q_mkVal S cval) (q_mkEnv env) (q_liftVal S cval) (q_liftEnv env)` ASSUME_TAC THENL
   [REWRITE_TAC[q_liftVal; q_liftEnv; n_add] THEN
    MP_TAC(ISPECL [`S:st_ops`;`q_mkVal S cval`;`q_mkEnv env`;`q_liftRaw`;`\psi:kname->num. c_quotLiftV (st_core S) (psi uParamName) (psi vParamName)`] GRADED_TRANSFER_FRESH) THEN
    ASM_REWRITE_TAC[ci_name; q_liftRaw; toConstantVal; cv_name]; ALL_TAC] THEN
  SUBGOAL_THEN `GradedTransfer S (q_liftVal S cval) (q_liftEnv env) (q_indVal S cval) (q_indEnv env)` ASSUME_TAC THENL
   [REWRITE_TAC[q_indVal; q_indEnv; n_add] THEN
    MP_TAC(ISPECL [`S:st_ops`;`q_liftVal S cval`;`q_liftEnv env`;`q_indRaw`;`\psi:kname->num. c_quotIndV (st_core S)`] GRADED_TRANSFER_FRESH) THEN
    ASM_REWRITE_TAC[ci_name; q_indRaw; toConstantVal; cv_name]; ALL_TAC] THEN
  SUBGOAL_THEN `GradedTransfer S (q_indVal S cval) (q_indEnv env) (q_soundVal S cval) (q_installedEnv env)` ASSUME_TAC THENL
   [REWRITE_TAC[q_soundVal; q_installedEnv; n_add] THEN
    MP_TAC(ISPECL [`S:st_ops`;`q_indVal S cval`;`q_indEnv env`;`q_soundRaw`;`\psi:kname->num. c_quotSoundV (st_core S)`] GRADED_TRANSFER_FRESH) THEN
    ASM_REWRITE_TAC[ci_name; q_soundRaw; toConstantVal; cv_name]; ASM_MESON_TAC[SOURCE_GRADED_TRANSFER_TRANS]]);;
let SOURCE_QUOT_INSTALL_GRADED = prove
 (`!S env cval. SetTheory S /\ GradedEnvModel S env cval /\ Env_find env eqName=SOME eqCI /\
    Env_find env quotName=NONE /\ Env_find (q_formerEnv env) quotMkName=NONE /\
    Env_find (q_mkEnv env) quotLiftName=NONE /\ Env_find (q_liftEnv env) quotIndName=NONE /\
    Env_find (q_indEnv env) quotSoundName=NONE ==> GradedEnvModel S (q_installedEnv env) (q_soundVal S cval)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `EnvModel_pred S (q_installedEnv env) (q_soundVal S cval)` ASSUME_TAC THENL
   [MATCH_MP_TAC Q_INSTALL_PRED THEN ASM_MESON_TAC[GEM_LEGACY]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`q_soundVal S cval`;`source_basisDeclarations BasisQuot`] SOURCE_BASIS_GRADE_FOLD) THEN
  REWRITE_TAC[SOURCE_BASIS_INSTALLED_EXACT] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [MATCH_MP_TAC SOURCE_QUOT_TRANSFER THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`ci:constant_info`] SOURCE_QUOT_TYPES_GRADED) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[distinctness "option"]);;
let SOURCE_QUOT_BASIS_GRADED = prove
 (`!S env cval out. SetTheory S /\ GradedEnvModel S env cval /\ source_checkBasis env BasisQuot=INR out ==>
    GradedEnvModel S out (q_soundVal S cval)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_BASIS_RUN; SOURCE_BASIS_PREREQUISITE; SOURCE_BASIS_INSTALLED_EXACT;
    SOURCE_BASIS_DECLARATIONS; SOURCE_BASIS_FRESH; SOURCE_BASIS_NAMES] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_QUOT_INSTALL_GRADED THEN ASM_REWRITE_TAC[q_formerEnv; q_mkEnv; q_liftEnv; q_indEnv]);;
let source_quot_grading_theorems = [
 "SOURCE_QUOT_INSTALLED_EQ",SOURCE_QUOT_INSTALLED_EQ;
 "SOURCE_QUOT_INSTALLED_FORMERS",SOURCE_QUOT_INSTALLED_FORMERS;
 "SOURCE_QUOT_TYPES_GRADED",SOURCE_QUOT_TYPES_GRADED;
 "SOURCE_QUOT_TRANSFER",SOURCE_QUOT_TRANSFER;
 "SOURCE_QUOT_INSTALL_GRADED",SOURCE_QUOT_INSTALL_GRADED;
 "SOURCE_QUOT_BASIS_GRADED",SOURCE_QUOT_BASIS_GRADED];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE QUOT GRADING VERIFIED] %s\n%!" name) source_quot_grading_theorems;;
