(* The complete installed Nat basis has graded dependent signatures. *)
open Con_leche;;
open Spine_model;;
open Graded_kernel;;
open Recursor_transfer;;
open Nat_iota;;
open Nat_plain_rules;;
open Source_basis_stage;;
open Source_basis_grading;;
let SOURCE_NAT_TYPES_GRADED = prove
 (`!S env cval ci phi rho. SetTheory S /\ NatInterpretation S env cval /\ MEM ci (source_basisDeclarations BasisNat) ==>
    GradedDenoted S cval env (cv_type(toConstantVal ci)) phi rho /\ const_value ci=NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BASIS_DECLARATIONS; MEM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[n_natRaw; n_zeroRaw; n_succRaw; n_recRaw; toConstantVal; cv_type; const_value] THEN
  ASM_SIMP_TAC[GradedDenoted; GSYM n_natT; NAT_CTOR_TYPES_GRADED; NAT_REC_TYPE_GRADED]);;
let SOURCE_NAT_TRANSFER = prove
 (`!S env cval. Env_find env natName=NONE /\ Env_find (n_natEnv env) natZeroName=NONE /\
    Env_find (n_zeroEnv env) natSuccName=NONE /\ Env_find (n_succEnv env) natRecName=NONE ==>
    GradedTransfer S cval env (n_recVal S cval) (n_installedEnv env)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `GradedTransfer S cval env (n_natVal S cval) (n_natEnv env)` ASSUME_TAC THENL
   [REWRITE_TAC[n_natVal; n_natEnv; n_add] THEN
    MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`n_natRaw`;`\psi:kname->num. st_omega S`] GRADED_TRANSFER_FRESH) THEN
    ASM_REWRITE_TAC[ci_name; n_natRaw; toConstantVal; cv_name]; ALL_TAC] THEN
  SUBGOAL_THEN `GradedTransfer S (n_natVal S cval) (n_natEnv env) (n_zeroVal S cval) (n_zeroEnv env)` ASSUME_TAC THENL
   [REWRITE_TAC[n_zeroVal; n_zeroEnv; n_add] THEN
    MP_TAC(ISPECL [`S:st_ops`;`n_natVal S cval`;`n_natEnv env`;`n_zeroRaw`;`\psi:kname->num. st_empty S`] GRADED_TRANSFER_FRESH) THEN
    ASM_REWRITE_TAC[ci_name; n_zeroRaw; toConstantVal; cv_name]; ALL_TAC] THEN
  SUBGOAL_THEN `GradedTransfer S (n_zeroVal S cval) (n_zeroEnv env) (n_succVal S cval) (n_succEnv env)` ASSUME_TAC THENL
   [REWRITE_TAC[n_succVal; n_succEnv; n_add] THEN
    MP_TAC(ISPECL [`S:st_ops`;`n_zeroVal S cval`;`n_zeroEnv env`;`n_succRaw`;`\psi:kname->num. c_natSuccV (st_core S)`] GRADED_TRANSFER_FRESH) THEN
    ASM_REWRITE_TAC[ci_name; n_succRaw; toConstantVal; cv_name]; ALL_TAC] THEN
  SUBGOAL_THEN `GradedTransfer S (n_succVal S cval) (n_succEnv env) (n_recVal S cval) (n_installedEnv env)` ASSUME_TAC THENL
   [REWRITE_TAC[n_recVal; n_installedEnv; n_add] THEN
    MP_TAC(ISPECL [`S:st_ops`;`n_succVal S cval`;`n_succEnv env`;`n_recRaw`;`\psi:kname->num. c_natRecV (st_core S) (psi uParamName)`] GRADED_TRANSFER_FRESH) THEN
    ASM_REWRITE_TAC[ci_name; n_recRaw; toConstantVal; cv_name];
    ASM_MESON_TAC[SOURCE_GRADED_TRANSFER_TRANS]]);;
let SOURCE_NAT_INSTALL_GRADED = prove
 (`!S env cval. SetTheory S /\ GradedEnvModel S env cval /\ Env_find env natName=NONE /\
    Env_find (n_natEnv env) natZeroName=NONE /\ Env_find (n_zeroEnv env) natSuccName=NONE /\
    Env_find (n_succEnv env) natRecName=NONE ==> GradedEnvModel S (n_installedEnv env) (n_recVal S cval)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`n_recVal S cval`;`source_basisDeclarations BasisNat`] SOURCE_BASIS_GRADE_FOLD) THEN
  REWRITE_TAC[SOURCE_BASIS_INSTALLED_EXACT] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [MATCH_MP_TAC N_INSTALL_PRED THEN ASM_MESON_TAC[GEM_LEGACY]; ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC SOURCE_NAT_TRANSFER THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`n_installedEnv env`;`n_recVal S cval`;`ci:constant_info`] SOURCE_NAT_TYPES_GRADED) THEN
  ASM_REWRITE_TAC[NAT_INSTALLED_INTERPRETATION] THEN MESON_TAC[distinctness "option"]);;
let SOURCE_NAT_BASIS_GRADED = prove
 (`!S env cval out. SetTheory S /\ GradedEnvModel S env cval /\ source_checkBasis env BasisNat=INR out ==>
    GradedEnvModel S out (n_recVal S cval)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_BASIS_RUN; SOURCE_BASIS_PREREQUISITE; SOURCE_BASIS_INSTALLED_EXACT;
    SOURCE_BASIS_DECLARATIONS; SOURCE_BASIS_FRESH; SOURCE_BASIS_NAMES] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_NAT_INSTALL_GRADED THEN ASM_REWRITE_TAC[n_natEnv; n_zeroEnv; n_succEnv]);;
let source_nat_grading_theorems = [
 "SOURCE_NAT_TYPES_GRADED",SOURCE_NAT_TYPES_GRADED;
 "SOURCE_NAT_TRANSFER",SOURCE_NAT_TRANSFER;
 "SOURCE_NAT_INSTALL_GRADED",SOURCE_NAT_INSTALL_GRADED;
 "SOURCE_NAT_BASIS_GRADED",SOURCE_NAT_BASIS_GRADED];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT GRADING VERIFIED] %s\n%!" name) source_nat_grading_theorems;;
