(* Grading is transported separately from the ordinary model construction. *)
open Con_leche;;
open Spine_model;;
open Graded_kernel;;
open Recursor_transfer;;
open Source_value_install;;
open Source_basis_stage;;
let SOURCE_GRADED_EMPTY = prove
 (`!S cval. SetTheory S ==> GradedEnvModel S Env_empty cval`,
  REWRITE_TAC[GradedEnvModel; ENVMODEL_PRED; ENV_EMPTY; ENV_FIND; env_consts; find_const;
    ENV_FINDPROJ; env_tables; find_proj; distinctness "option"; MEM] THEN REPEAT STRIP_TAC THEN AP_TERM_TAC THEN ASM_REWRITE_TAC[FUN_EQ_THM]);;
let SOURCE_GRADED_TRANSFER_TRANS = prove
 (`!S cval env midval midenv outval outenv. GradedTransfer S cval env midval midenv /\
    GradedTransfer S midval midenv outval outenv ==> GradedTransfer S cval env outval outenv`,
  REWRITE_TAC[GradedTransfer] THEN MESON_TAC[]);;
let SOURCE_BASIS_LOOKUP = prove
 (`!ds env c ci. Env_find (source_basisInstalled ds env) c=SOME ci ==>
    MEM ci ds \/ Env_find env c=SOME ci`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_BASIS_INSTALLED; MEM];
    REWRITE_TAC[SOURCE_BASIS_INSTALLED; MEM] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL [`n_add h env`;`c:kname`;`ci:constant_info`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THENL
     [ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`env:kenv`;`h:constant_info`;`c:kname`;`ci:constant_info`] SOURCE_LOOKUP_FRESH_ENTRY) THEN
      ASM_REWRITE_TAC[GSYM n_add] THEN MESON_TAC[]]]);;
let SOURCE_BASIS_GRADE_FOLD = prove
 (`!S cval env outval ds. GradedEnvModel S env cval /\
    EnvModel_pred S (source_basisInstalled ds env) outval /\
    GradedTransfer S cval env outval (source_basisInstalled ds env) /\
    (!ci. MEM ci ds ==> (!phi rho. GradedDenoted S outval (source_basisInstalled ds env) (cv_type(toConstantVal ci)) phi rho) /\
      (!v phi rho. const_value ci=SOME v ==> GradedDenoted S outval (source_basisInstalled ds env) v phi rho)) ==>
    GradedEnvModel S (source_basisInstalled ds env) outval`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GradedEnvModel; GradedTransfer] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_BASIS_LOOKUP]);;
let SOURCE_GRADED_MODEL_LIFT = prove
 (`!S env cval ci w. GradedEnvModel S env cval /\ Env_find env (ci_name ci)=NONE /\
    EnvModel_pred S (n_add ci env) (extend_cval (ci_name ci) w cval) /\
    (!phi rho. GradedDenoted S (extend_cval (ci_name ci) w cval) (n_add ci env) (cv_type(toConstantVal ci)) phi rho) /\
    (!v phi rho. const_value ci=SOME v ==> GradedDenoted S (extend_cval (ci_name ci) w cval) (n_add ci env) v phi rho) ==>
    GradedEnvModel S (n_add ci env) (extend_cval (ci_name ci) w cval)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `extend_cval (ci_name ci) w cval`;`[ci:constant_info]`] SOURCE_BASIS_GRADE_FOLD) THEN
  ASM_REWRITE_TAC[SOURCE_BASIS_INSTALLED; MEM] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL [REWRITE_TAC[n_add] THEN MATCH_MP_TAC GRADED_TRANSFER_FRESH THEN ASM_REWRITE_TAC[]; ASM_MESON_TAC[]]);;
let source_basis_grading_theorems = [
 "SOURCE_GRADED_EMPTY",SOURCE_GRADED_EMPTY;
 "SOURCE_GRADED_TRANSFER_TRANS",SOURCE_GRADED_TRANSFER_TRANS;
 "SOURCE_BASIS_LOOKUP",SOURCE_BASIS_LOOKUP;
 "SOURCE_BASIS_GRADE_FOLD",SOURCE_BASIS_GRADE_FOLD;
 "SOURCE_GRADED_MODEL_LIFT",SOURCE_GRADED_MODEL_LIFT];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE BASIS GRADING VERIFIED] %s\n%!" name) source_basis_grading_theorems;;
