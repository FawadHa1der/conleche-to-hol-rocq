(* Typed quotient former and constructor applications for stored signatures. *)
open Con_leche;;
open Spine_model;;
open Nat_plain_rules;;
open Quot_rule_graded;;
open Quot_spine_values;;
let source_quot_bvars = [CONJUNCT1 GradedDenoted; CONJUNCT1 interp; num_CONV `5`; num_CONV `4`; num_CONV `3`; num_CONV `2`; ONE; vpush];;
let SOURCE_QUOT_HEAD_GRADED = prove
 (`!S env cval phi rho u. Env_find env quotName=SOME q_raw ==> GradedDenoted S cval env (q_quotConst u) phi rho`,
  SIMP_TAC[q_quotConst; GradedDenoted; injectivity "option"; UNWIND_THM1; q_raw; toConstantVal; cv_lparams; LENGTH]);;
let SOURCE_QUOT_HEAD_MEM = prove
 (`!S env cval phi rho u. SetTheory S /\ EnvModel_pred S env cval /\ Env_find env quotName=SOME q_raw ==>
    st_mem S (interp S cval env (q_quotConst u) phi rho)
      (st_piV S (st_typeU S (Level_eval phi u)) (\a. st_piV S (c_relSpace (st_core S) a) (\r. st_typeU S (Level_eval phi u))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`quotName`;`q_raw`;
    `phi:kname->num`;`rho:num->V`;`[u:klevel]`] EM_TYPE_OK) THEN
  ASM_SIMP_TAC[q_raw; toConstantVal; cv_lparams; cv_type; LENGTH; INTERP_INSTL; Q_TYPE_INTERP; LEVEL_SUBSTFN_UPARAM_SINGLE; q_quotConst] THEN MESON_TAC[]);;
let SOURCE_QUOT_APP_GRADED = prove
 (`!S env cval phi rho u a r. SetTheory S /\ EnvModel_pred S env cval /\ Env_find env quotName=SOME q_raw /\
    GradedDenoted S cval env a phi rho /\ GradedDenoted S cval env r phi rho /\
    st_mem S (interp S cval env a phi rho) (st_typeU S (Level_eval phi u)) /\
    st_mem S (interp S cval env r phi rho) (c_relSpace (st_core S) (interp S cval env a phi rho)) ==>
    GradedDenoted S cval env (q_ap2 (q_quotConst u) a r) phi rho /\
    st_mem S (interp S cval env (q_ap2 (q_quotConst u) a r) phi rho) (st_typeU S (Level_eval phi u)) /\
    st_IsTy S (interp S cval env (q_ap2 (q_quotConst u) a r) phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
    `q_quotConst u`;`a:kexpr`;`st_typeU S (Level_eval phi u)`;
    `\a:V. st_piV S (c_relSpace (st_core S) a) (\r:V. st_typeU S (Level_eval phi u))`] GRADED_APP_MEM) THEN
  ASM_SIMP_TAC[SOURCE_QUOT_HEAD_MEM; ST_ISTY_TYPEU; SOURCE_QUOT_HEAD_GRADED] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
    `EApp (q_quotConst u) a`;`r:kexpr`;`c_relSpace (st_core S) (interp S cval env a phi rho)`;
    `\r:V. st_typeU S (Level_eval phi u)`] GRADED_APP_MEM) THEN
  ASM_SIMP_TAC[QUOT_SPACES_ISTY; GSYM q_ap2] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ST_ISTY_OF_MEM_TYPEU THEN EXISTS_TAC `Level_eval phi u` THEN ASM_REWRITE_TAC[]);;
let SOURCE_QUOT_APP_INTERP = prove
 (`!S env cval phi rho u a r. SetTheory S /\ Env_find env quotName=SOME q_raw /\
    (!psi. cval quotName psi=c_quotV (st_core S) (psi uParamName)) /\
    st_mem S (interp S cval env a phi rho) (st_typeU S (Level_eval phi u)) /\
    st_mem S (interp S cval env r phi rho) (c_relSpace (st_core S) (interp S cval env a phi rho)) ==>
    interp S cval env (q_ap2 (q_quotConst u) a r) phi rho =
      c_quotSet (st_core S) (Level_eval phi u) (interp S cval env a phi rho) (interp S cval env r phi rho)`,
  SIMP_TAC[q_ap2; interp; Q_QUOTCONST_INTERP; Q_QUOT_APP]);;
let SOURCE_QUOT_MK_APP_GRADED = prove
 (`!S env cval phi rho u a r x. SetTheory S /\ Env_find env quotMkName=SOME q_mkRaw /\
    (!psi. cval quotMkName psi=c_quotMkV (st_core S) (psi uParamName)) /\
    GradedDenoted S cval env a phi rho /\ GradedDenoted S cval env r phi rho /\ GradedDenoted S cval env x phi rho /\
    st_mem S (interp S cval env a phi rho) (st_typeU S (Level_eval phi u)) /\
    st_mem S (interp S cval env r phi rho) (c_relSpace (st_core S) (interp S cval env a phi rho)) /\
    st_mem S (interp S cval env x phi rho) (interp S cval env a phi rho) ==>
    GradedDenoted S cval env (q_ap3 (q_mkConst u) a r x) phi rho /\
    st_mem S (interp S cval env (q_ap3 (q_mkConst u) a r x) phi rho)
      (c_quotSet (st_core S) (Level_eval phi u) (interp S cval env a phi rho) (interp S cval env r phi rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
    `q_mkConst u`;`a:kexpr`;`r:kexpr`;`x:kexpr`;`st_typeU S (Level_eval phi u)`;
    `\a:V. c_relSpace (st_core S) a`;`\a:V. \r:V. a`;`\a:V. \r:V. \x:V. c_quotSet (st_core S) (Level_eval phi u) a r`] QUOT_GRADED_SPINE3)) THEN
  ASM_SIMP_TAC[Q_MKCONST_INTERP; QUOT_MK_VALUE_MEM; ST_ISTY_TYPEU; QUOT_SPACES_ISTY] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[q_mkConst; GradedDenoted; injectivity "option"; UNWIND_THM1; q_mkRaw; toConstantVal; cv_lparams; LENGTH];
    ASM_MESON_TAC[ST_ISTY_OF_MEM_TYPEU]]);;
let SOURCE_QUOT_TYPE_GRADED = prove
 (`!S env cval phi rho. SetTheory S ==> GradedDenoted S cval env q_type phi rho`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[q_type] THEN MATCH_MP_TAC GRADED_FORALL_TYPED THEN
  ASM_SIMP_TAC[QUOT_SORT_GRADED; QUOT_SORT_INTERP; ST_ISTY_TYPEU] THEN X_GEN_TAC `a:V` THEN DISCH_TAC THEN
  SUBGOAL_THEN `st_IsTy S a` ASSUME_TAC THENL [ASM_MESON_TAC[ST_ISTY_OF_MEM_TYPEU]; ALL_TAC] THEN
  ASM_SIMP_TAC[interp; ST_ISTY_PIV] THEN MATCH_MP_TAC GRADED_FORALL_TYPED THEN
  ASM_SIMP_TAC[QUOT_REL_GRADED; QUOT_LIFT_ANNOTATION_READ; QUOT_SPACES_ISTY; GradedDenoted; interp; ST_ISTY_TYPEU]);;
let SOURCE_QUOT_MKTYPE_GRADED = prove
 (`!S env cval phi rho. SetTheory S /\ EnvModel_pred S env cval /\ Env_find env quotName=SOME q_raw ==>
    GradedDenoted S cval env q_mkType phi rho /\ st_IsTy S (interp S cval env q_mkType phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[q_mkType] THEN MATCH_MP_TAC GRADED_FORALL_PAIR THEN
  ASM_SIMP_TAC[QUOT_SORT_GRADED; QUOT_SORT_INTERP; ST_ISTY_TYPEU; q_u; LEVEL_EVAL] THEN X_GEN_TAC `a:V` THEN DISCH_TAC THEN
  SUBGOAL_THEN `st_IsTy S a` ASSUME_TAC THENL [ASM_MESON_TAC[ST_ISTY_OF_MEM_TYPEU]; ALL_TAC] THEN
  MATCH_MP_TAC GRADED_FORALL_PAIR THEN ASM_SIMP_TAC[QUOT_REL_GRADED; QUOT_LIFT_ANNOTATION_READ; QUOT_SPACES_ISTY] THEN
  X_GEN_TAC `r:V` THEN DISCH_TAC THEN MATCH_MP_TAC GRADED_FORALL_PAIR THEN ASM_REWRITE_TAC source_quot_bvars THEN
  X_GEN_TAC `x:V` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;
    `vpush x (vpush r (vpush a (rho:num->V)))`;`q_u`;`EBVar 2`;`EBVar 1`] SOURCE_QUOT_APP_GRADED) THEN
  ASM_REWRITE_TAC(q_u::LEVEL_EVAL::source_quot_bvars) THEN MESON_TAC[]);;
let source_quot_signatures_theorems = [
 "SOURCE_QUOT_HEAD_GRADED",SOURCE_QUOT_HEAD_GRADED;
 "SOURCE_QUOT_HEAD_MEM",SOURCE_QUOT_HEAD_MEM;
 "SOURCE_QUOT_APP_GRADED",SOURCE_QUOT_APP_GRADED;
 "SOURCE_QUOT_APP_INTERP",SOURCE_QUOT_APP_INTERP;
 "SOURCE_QUOT_MK_APP_GRADED",SOURCE_QUOT_MK_APP_GRADED;
 "SOURCE_QUOT_TYPE_GRADED",SOURCE_QUOT_TYPE_GRADED;
 "SOURCE_QUOT_MKTYPE_GRADED",SOURCE_QUOT_MKTYPE_GRADED];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE QUOT SIGNATURES VERIFIED] %s\n%!" name) source_quot_signatures_theorems;;
