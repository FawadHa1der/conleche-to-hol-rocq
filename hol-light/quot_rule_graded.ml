(* Grading of the actual quotient rule RHS, including the Eq-valued
   invariance-proof annotation. These proofs use the installed Eq law. *)
open Con_leche;;
open Set_model_quot;;
open Spine_model;;
open Source_quot_execution;;
open Quot_rule_values;;
open Quot_spine_values;;
let QUOT_GRADED_SPINE3 = prove
 (`!S cval env phi rho g a b c A B D R.
    SetTheory S /\ GradedDenoted S cval env g phi rho /\
    GradedDenoted S cval env a phi rho /\ GradedDenoted S cval env b phi rho /\ GradedDenoted S cval env c phi rho /\
    st_mem S (interp S cval env g phi rho) (st_piV S A (\a. st_piV S (B a) (\b. st_piV S (D a b) (R a b)))) /\
    st_mem S (interp S cval env a phi rho) A /\ st_IsTy S A /\
    st_mem S (interp S cval env b phi rho) (B (interp S cval env a phi rho)) /\ st_IsTy S (B (interp S cval env a phi rho)) /\
    st_mem S (interp S cval env c phi rho) (D (interp S cval env a phi rho) (interp S cval env b phi rho)) /\
    st_IsTy S (D (interp S cval env a phi rho) (interp S cval env b phi rho)) ==>
    GradedDenoted S cval env (q_ap3 g a b c) phi rho /\
    st_mem S (interp S cval env (q_ap3 g a b c) phi rho)
      (R (interp S cval env a phi rho) (interp S cval env b phi rho) (interp S cval env c phi rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `interp S cval env g phi rho`; `interp S cval env a phi rho`;
    `interp S cval env b phi rho`; `interp S cval env c phi rho`; `A:V`; `B:V->V`; `D:V->V->V`; `R:V->V->V->V`]
    SPINE_SLOTS_THREE_TYPED) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`[a:kexpr;b;c]`; `S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
    `phi:kname->num`; `rho:num->V`; `g:kexpr`] GRADED_SPINE_OF_SLOTS) THEN
  ASM_REWRITE_TAC[MAP; ALL] THEN REWRITE_TAC[mkAppN; q_ap3; q_ap2] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[spine_apps; interp]) THEN ASM_REWRITE_TAC[interp]);;
let QUOT_EQ_HEAD_MEM = prove
 (`!S env cval phi rho u. EnvModel_pred S env cval /\ Env_find env eqName = SOME eqCI ==>
    st_mem S (interp S cval env (q_eqConst u) phi rho)
      (st_piV S (st_typeU S (Level_eval phi u)) (\a. st_piV S a (\x. st_piV S a (\y. st_typeU S 0))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`; `eqName`; `eqCI`;
    `phi:kname->num`; `rho:num->V`; `[u:klevel]`] EM_TYPE_OK) THEN
  ASM_REWRITE_TAC[eqCI; toConstantVal; cv_lparams; cv_type; LENGTH; INTERP_INSTL; eqType;
    interp; LEVEL_EVAL; LEVEL_SUBSTFN_UPARAM_SINGLE; ONE; vpush; q_eqConst] THEN MESON_TAC[]);;
let QUOT_EQ_HEAD_GRADED = prove
 (`!S env cval phi rho u. Env_find env eqName = SOME eqCI ==>
    GradedDenoted S cval env (q_eqConst u) phi rho`,
  SIMP_TAC[q_eqConst; GradedDenoted; injectivity "option"; UNWIND_THM1; eqCI; toConstantVal; cv_lparams; LENGTH]);;
let QUOT_EQ_APP_GRADED = prove
 (`!S env cval phi rho u a x y. SetTheory S /\ EnvModel_pred S env cval /\ Env_find env eqName = SOME eqCI /\
    GradedDenoted S cval env a phi rho /\ GradedDenoted S cval env x phi rho /\ GradedDenoted S cval env y phi rho /\
    st_mem S (interp S cval env a phi rho) (st_typeU S (Level_eval phi u)) /\
    st_mem S (interp S cval env x phi rho) (interp S cval env a phi rho) /\
    st_mem S (interp S cval env y phi rho) (interp S cval env a phi rho) ==>
    GradedDenoted S cval env (q_ap3 (q_eqConst u) a x y) phi rho /\
    st_IsTy S (interp S cval env (q_ap3 (q_eqConst u) a x y) phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `rho:num->V`;
    `q_eqConst u`; `a:kexpr`; `x:kexpr`; `y:kexpr`; `st_typeU S (Level_eval phi u)`;
    `\a:V. a`; `\a:V. \x:V. a`; `\a:V. \x:V. \y:V. st_typeU S 0`] QUOT_GRADED_SPINE3)) THEN
  ASM_SIMP_TAC[QUOT_EQ_HEAD_MEM; QUOT_EQ_HEAD_GRADED; ST_ISTY_TYPEU] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[ST_ISTY_OF_MEM_TYPEU]; ASM_MESON_TAC[ST_ISTY_OF_MEM_TYPEU]]);;
let QUOT_FUN_APP_GRADED = prove
 (`!S env cval phi rho f x a d. SetTheory S /\ st_IsTy S a /\
    GradedDenoted S cval env f phi rho /\ GradedDenoted S cval env x phi rho /\
    st_mem S (interp S cval env f phi rho) (st_piV S a (\x. d)) /\ st_mem S (interp S cval env x phi rho) a ==>
    GradedDenoted S cval env (EApp f x) phi rho /\ st_mem S (interp S cval env (EApp f x) phi rho) d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `rho:num->V`;
    `f:kexpr`; `x:kexpr`; `a:V`; `\x:V. d:V`] GRADED_APP_MEM)) THEN ASM_REWRITE_TAC[]);;
let QUOT_REL_APP_GRADED = prove
 (`!S env cval phi rho r x y a. SetTheory S /\ st_IsTy S a /\
    GradedDenoted S cval env r phi rho /\ GradedDenoted S cval env x phi rho /\ GradedDenoted S cval env y phi rho /\
    st_mem S (interp S cval env r phi rho) (c_relSpace (st_core S) a) /\
    st_mem S (interp S cval env x phi rho) a /\ st_mem S (interp S cval env y phi rho) a ==>
    GradedDenoted S cval env (q_ap2 r x y) phi rho /\ st_IsTy S (interp S cval env (q_ap2 r x y) phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`; `phi:kname->num`; `rho:num->V`;
    `r:kexpr`; `x:kexpr`; `a:V`; `st_piV S a (\y. st_typeU S 0)`] QUOT_FUN_APP_GRADED) THEN
  ASM_SIMP_TAC[Q_REL_CORE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`; `phi:kname->num`; `rho:num->V`;
    `EApp r x`; `y:kexpr`; `a:V`; `st_typeU S 0`] QUOT_FUN_APP_GRADED) THEN
  ASM_REWRITE_TAC[q_ap2] THEN ASM_MESON_TAC[ST_ISTY_OF_MEM_TYPEU]);;
let QUOT_REL_GRADED = prove
 (`!S env cval phi rho a. SetTheory S /\ st_IsTy S a ==>
    GradedDenoted S cval env q_rel phi (vpush a rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[q_rel] THEN MATCH_MP_TAC GRADED_FORALL_TYPED THEN
  ASM_REWRITE_TAC[CONJUNCT1 GradedDenoted; interp; vpush] THEN
  X_GEN_TAC `x:V` THEN DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC GRADED_FORALL_TYPED THEN ASM_SIMP_TAC[GradedDenoted; interp; ONE; vpush; ST_ISTY_TYPEU];
    REWRITE_TAC[interp] THEN ASM_SIMP_TAC[ST_ISTY_PIV]]);;
let QUOT_LIFT_FUN_GRADED = prove
 (`!S env cval phi rho a r d. SetTheory S /\ st_IsTy S a /\ st_IsTy S d ==>
    GradedDenoted S cval env q_liftF phi (vpush d (vpush r (vpush a rho)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[q_liftF] THEN MATCH_MP_TAC GRADED_FORALL_TYPED THEN
  ASM_SIMP_TAC[GradedDenoted; interp; num_CONV `2`; ONE; vpush]);;
let quot_use th rews = ASSUM_LIST(fun hs -> STRIP_ASSUME_TAC(SIMP_RULE (hs @ rews) th));;
let quot_bvars = [CONJUNCT1 GradedDenoted; interp; num_CONV `4`; num_CONV `3`; num_CONV `2`; ONE; vpush];;
let QUOT_LIFT_INV_GRADED = prove
 (`!S env cval phi rho a r d f. SetTheory S /\ EnvModel_pred S env cval /\ Env_find env eqName = SOME eqCI /\
    st_IsTy S a /\ st_mem S r (c_relSpace (st_core S) a) /\ st_mem S d (st_typeU S (phi vParamName)) /\
    st_mem S f (st_piV S a (\x. d)) ==>
    GradedDenoted S cval env q_liftH phi (vpush f (vpush d (vpush r (vpush a rho))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[q_liftH] THEN MATCH_MP_TAC GRADED_FORALL_TYPED THEN
  ASM_REWRITE_TAC quot_bvars THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC GRADED_FORALL_TYPED THEN ASM_REWRITE_TAC quot_bvars THEN
    X_GEN_TAC `y:V` THEN DISCH_TAC THEN CONJ_TAC THENL
     [quot_use (ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`; `phi:kname->num`;
        `vpush y (vpush x (vpush f (vpush d (vpush r (vpush a (rho:num->V))))))`;
        `EBVar 4`; `EBVar 1`; `EBVar 0`; `a:V`] QUOT_REL_APP_GRADED) quot_bvars THEN
      MATCH_MP_TAC GRADED_FORALL_TYPED THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `proof:V` THEN DISCH_TAC THEN
      quot_use (ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`; `phi:kname->num`;
        `vpush proof (vpush y (vpush x (vpush f (vpush d (vpush r (vpush a (rho:num->V)))))))`;
        `EBVar 3`; `EBVar 2`; `a:V`; `d:V`] QUOT_FUN_APP_GRADED) quot_bvars THEN
      quot_use (ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`; `phi:kname->num`;
        `vpush proof (vpush y (vpush x (vpush f (vpush d (vpush r (vpush a (rho:num->V)))))))`;
        `EBVar 3`; `EBVar 1`; `a:V`; `d:V`] QUOT_FUN_APP_GRADED) quot_bvars THEN
      MATCH_MP_TAC QUOT_EQ_APP_GRADED THEN ASM_REWRITE_TAC(q_v::LEVEL_EVAL::quot_bvars);
      REWRITE_TAC[interp] THEN ASM_SIMP_TAC[ST_ISTY_PIV]];
    REWRITE_TAC[interp] THEN ASM_SIMP_TAC[ST_ISTY_PIV]]);;
let QUOT_SORT_GRADED = prove
 (`!S env cval phi rho u. GradedDenoted S cval env (ESort u) phi rho`, REWRITE_TAC[GradedDenoted]);;
let QUOT_SORT_INTERP = prove
 (`!S env cval phi rho u. interp S cval env (ESort u) phi rho = st_typeU S (Level_eval phi u)`, REWRITE_TAC[interp]);;
let QUOT_LIFT_ANNOTATION_READ = prove
 (`!S env cval phi rho a r d. SetTheory S ==>
    interp S cval env q_rel phi (vpush a rho) = c_relSpace (st_core S) a /\
    interp S cval env q_liftF phi (vpush d (vpush r (vpush a rho))) = st_piV S a (\x. d)`,
  SIMP_TAC[q_rel; q_liftF; interp; num_CONV `2`; ONE; vpush; LEVEL_EVAL; Q_REL_CORE]);;
let QUOT_LIFT_RHS_GRADED_TYPED = prove
 (`!S env cval phi rho. SetTheory S /\ EnvModel_pred S env cval /\ Env_find env eqName = SOME eqCI ==>
    GradedDenoted S cval env source_quotLiftRhs phi rho /\
    st_mem S (interp S cval env source_quotLiftRhs phi rho) (quot_liftTowerType S (phi uParamName) (phi vParamName))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_QUOT_LIFT_RHS; SOURCE_QUOT_LIFT_RULE; q_liftRaw; HD; rr_rhs; QUOT_LIFT_TOWER_TYPE] THEN
  MATCH_MP_TAC GRADED_LAM_MEM_AS THEN ASM_SIMP_TAC[QUOT_SORT_GRADED; QUOT_SORT_INTERP; q_u; LEVEL_EVAL; ST_ISTY_TYPEU] THEN
  X_GEN_TAC `a:V` THEN DISCH_TAC THEN ASM_SIMP_TAC[ST_ISTY_PIV] THEN
  SUBGOAL_THEN `st_IsTy S a` ASSUME_TAC THENL [ASM_MESON_TAC[ST_ISTY_OF_MEM_TYPEU]; ALL_TAC] THEN
  MATCH_MP_TAC GRADED_LAM_MEM_AS THEN ASM_SIMP_TAC[QUOT_REL_GRADED; QUOT_LIFT_ANNOTATION_READ; QUOT_SPACES_ISTY] THEN
  X_GEN_TAC `r:V` THEN DISCH_TAC THEN ASM_SIMP_TAC[ST_ISTY_PIV] THEN
  MATCH_MP_TAC GRADED_LAM_MEM_AS THEN ASM_SIMP_TAC[QUOT_SORT_GRADED; QUOT_SORT_INTERP; q_v; LEVEL_EVAL; ST_ISTY_TYPEU] THEN
  X_GEN_TAC `d:V` THEN DISCH_TAC THEN ASM_SIMP_TAC[ST_ISTY_PIV] THEN
  SUBGOAL_THEN `st_IsTy S d` ASSUME_TAC THENL [ASM_MESON_TAC[ST_ISTY_OF_MEM_TYPEU]; ALL_TAC] THEN
  MATCH_MP_TAC GRADED_LAM_MEM_AS THEN ASM_SIMP_TAC[QUOT_LIFT_FUN_GRADED; QUOT_LIFT_ANNOTATION_READ; ST_ISTY_PIV] THEN
  X_GEN_TAC `f:V` THEN DISCH_TAC THEN ASM_SIMP_TAC[ST_ISTY_PIV] THEN
  MATCH_MP_TAC GRADED_LAM_MEM_AS THEN ASM_SIMP_TAC[QUOT_LIFT_INV_GRADED; QUOT_LIFT_INV_INTERP; QUOT_SPACES_ISTY] THEN
  X_GEN_TAC `h:V` THEN DISCH_TAC THEN ASM_SIMP_TAC[ST_ISTY_PIV] THEN
  MATCH_MP_TAC GRADED_LAM_MEM_AS THEN ASM_SIMP_TAC[CONJUNCT1 GradedDenoted; CONJUNCT1 interp; num_CONV `4`; num_CONV `3`; num_CONV `2`; ONE; vpush] THEN
  X_GEN_TAC `x:V` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`; `phi:kname->num`;
    `vpush x (vpush h (vpush f (vpush d (vpush r (vpush a (rho:num->V))))))`;
    `EBVar 2`; `EBVar 0`; `a:V`; `d:V`] QUOT_FUN_APP_GRADED) THEN
  ASM_REWRITE_TAC quot_bvars);;
let quot_rule_graded_theorems = [
 "QUOT_GRADED_SPINE3",QUOT_GRADED_SPINE3;
 "QUOT_EQ_HEAD_MEM",QUOT_EQ_HEAD_MEM;
 "QUOT_EQ_HEAD_GRADED",QUOT_EQ_HEAD_GRADED;
 "QUOT_EQ_APP_GRADED",QUOT_EQ_APP_GRADED;
 "QUOT_FUN_APP_GRADED",QUOT_FUN_APP_GRADED;
 "QUOT_REL_APP_GRADED",QUOT_REL_APP_GRADED;
 "QUOT_REL_GRADED",QUOT_REL_GRADED;
 "QUOT_LIFT_FUN_GRADED",QUOT_LIFT_FUN_GRADED;
 "QUOT_LIFT_INV_GRADED",QUOT_LIFT_INV_GRADED;
 "QUOT_SORT_GRADED",QUOT_SORT_GRADED;
 "QUOT_SORT_INTERP",QUOT_SORT_INTERP;
 "QUOT_LIFT_ANNOTATION_READ",QUOT_LIFT_ANNOTATION_READ;
 "QUOT_LIFT_RHS_GRADED_TYPED",QUOT_LIFT_RHS_GRADED_TYPED];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[QUOT RULE GRADED VERIFIED] %s\n%!" name) quot_rule_graded_theorems;;
