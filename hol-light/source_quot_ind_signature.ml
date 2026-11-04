(* Grading of the exact propositional quotient induction signature. *)
open Con_leche;;
open Set_model_quot;;
open Set_theory_quotient;;
open Spine_model;;
open Nat_plain_rules;;
open Quot_rule_graded;;
open Source_quot_signatures;;
let SOURCE_QUOT_SET_ISTY = prove
 (`!S u a r. SetTheory S /\ st_mem S a (st_typeU S u) /\ st_mem S r (c_relSpace (st_core S) a) ==>
    st_IsTy S (c_quotSet (st_core S) u a r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC ST_ISTY_OF_MEM_TYPEU THEN EXISTS_TAC `u:num` THEN
  ASM_REWRITE_TAC[st_mem; st_typeU; st_univ] THEN MATCH_MP_TAC C_QUOTSET_MEM_TYU THEN
  ASM_REWRITE_TAC[GSYM SET_THEORY; GSYM st_mem; GSYM st_univ; GSYM st_typeU]);;
let SOURCE_QUOT_MOTIVE_SPACE = prove
 (`!S u a r. SetTheory S ==> c_quotIndMotive (st_core S) u a r =
    st_piV S (c_quotSet (st_core S) u a r) (\q. st_typeU S 0)`,
  SIMP_TAC[c_quotIndMotive; ST_PIV_CORE; st_typeU; st_univ]);;
let SOURCE_QUOT_MOTIVE_APP = prove
 (`!S env cval phi rho m q u a r. SetTheory S /\ st_IsTy S (c_quotSet (st_core S) u a r) /\
    GradedDenoted S cval env m phi rho /\ GradedDenoted S cval env q phi rho /\
    st_mem S (interp S cval env m phi rho) (c_quotIndMotive (st_core S) u a r) /\
    st_mem S (interp S cval env q phi rho) (c_quotSet (st_core S) u a r) ==>
    GradedDenoted S cval env (EApp m q) phi rho /\ st_IsTy S (interp S cval env (EApp m q) phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
    `m:kexpr`;`q:kexpr`;`c_quotSet (st_core S) u a r`;`\q:V. st_typeU S 0`] GRADED_APP_MEM) THEN
  ASM_SIMP_TAC[GSYM SOURCE_QUOT_MOTIVE_SPACE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ST_ISTY_OF_MEM_TYPEU THEN EXISTS_TAC `0` THEN ASM_REWRITE_TAC[]);;
let SOURCE_QUOT_MOTIVE_GRADED = prove
 (`!S env cval phi rho a r. SetTheory S /\ EnvModel_pred S env cval /\ Env_find env quotName=SOME q_raw /\
    st_mem S a (st_typeU S (phi uParamName)) /\ st_mem S r (c_relSpace (st_core S) a) ==>
    GradedDenoted S cval env q_indMotive phi (vpush r (vpush a rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  quot_use (ISPECL [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;
    `vpush r (vpush a (rho:num->V))`;`q_u`;`EBVar 1`;`EBVar 0`] SOURCE_QUOT_APP_GRADED)
    (q_u::LEVEL_EVAL::source_quot_bvars) THEN
  REWRITE_TAC[q_indMotive] THEN MATCH_MP_TAC GRADED_FORALL_TYPED THEN
  ASM_SIMP_TAC(q_u::QUOT_SORT_GRADED::QUOT_SORT_INTERP::ST_ISTY_TYPEU::source_quot_bvars));;
let SOURCE_QUOT_MOTIVE_INTERP = prove
 (`!S env cval phi rho a r. SetTheory S /\ Env_find env quotName=SOME q_raw /\
    (!psi. cval quotName psi=c_quotV (st_core S) (psi uParamName)) /\
    st_mem S a (st_typeU S (phi uParamName)) /\ st_mem S r (c_relSpace (st_core S) a) ==>
    interp S cval env q_indMotive phi (vpush r (vpush a rho))=c_quotIndMotive (st_core S) (phi uParamName) a r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[q_indMotive] THEN
  ASM_SIMP_TAC[interp; q_ap2; Q_QUOTCONST_INTERP; q_u; LEVEL_EVAL; ONE; vpush; Q_QUOT_APP; SOURCE_QUOT_MOTIVE_SPACE]);;
let SOURCE_QUOT_MINOR_GRADED = prove
 (`!S env cval phi rho a r m. SetTheory S /\ Env_find env quotMkName=SOME q_mkRaw /\
    (!psi. cval quotMkName psi=c_quotMkV (st_core S) (psi uParamName)) /\
    st_mem S a (st_typeU S (phi uParamName)) /\ st_mem S r (c_relSpace (st_core S) a) /\
    st_mem S m (c_quotIndMotive (st_core S) (phi uParamName) a r) ==>
    GradedDenoted S cval env q_indMinor phi (vpush m (vpush r (vpush a rho))) /\
    st_IsTy S (interp S cval env q_indMinor phi (vpush m (vpush r (vpush a rho))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN `st_IsTy S a` ASSUME_TAC THENL
   [ASM_MESON_TAC[ST_ISTY_OF_MEM_TYPEU]; ALL_TAC] THEN
  REWRITE_TAC[q_indMinor] THEN MATCH_MP_TAC GRADED_FORALL_PAIR THEN ASM_REWRITE_TAC source_quot_bvars THEN
  X_GEN_TAC `x:V` THEN DISCH_TAC THEN
  quot_use (ISPECL [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;
    `vpush x (vpush m (vpush r (vpush a (rho:num->V))))`;`q_u`;`EBVar 3`;`EBVar 2`;`EBVar 0`] SOURCE_QUOT_MK_APP_GRADED)
    (q_u::LEVEL_EVAL::source_quot_bvars) THEN
  MATCH_MP_TAC SOURCE_QUOT_MOTIVE_APP THEN MAP_EVERY EXISTS_TAC [`(phi:kname->num) uParamName`;`a:V`;`r:V`] THEN
  ASM_SIMP_TAC(q_u::SOURCE_QUOT_SET_ISTY::source_quot_bvars));;
let SOURCE_QUOT_INDTYPE_GRADED = prove
 (`!S env cval phi rho. SetTheory S /\ EnvModel_pred S env cval /\ Env_find env quotName=SOME q_raw /\
    Env_find env quotMkName=SOME q_mkRaw /\ (!psi. cval quotName psi=c_quotV (st_core S) (psi uParamName)) /\
    (!psi. cval quotMkName psi=c_quotMkV (st_core S) (psi uParamName)) ==>
    GradedDenoted S cval env q_indType phi rho /\ st_IsTy S (interp S cval env q_indType phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[q_indType] THEN MATCH_MP_TAC GRADED_FORALL_PAIR THEN
  ASM_SIMP_TAC[QUOT_SORT_GRADED; QUOT_SORT_INTERP; q_u; LEVEL_EVAL; ST_ISTY_TYPEU] THEN
  X_GEN_TAC `a:V` THEN DISCH_TAC THEN SUBGOAL_THEN `st_IsTy S a` ASSUME_TAC THENL
   [ASM_MESON_TAC[ST_ISTY_OF_MEM_TYPEU]; ALL_TAC] THEN
  MATCH_MP_TAC GRADED_FORALL_PAIR THEN ASM_SIMP_TAC[QUOT_REL_GRADED; QUOT_LIFT_ANNOTATION_READ; QUOT_SPACES_ISTY] THEN
  X_GEN_TAC `r:V` THEN DISCH_TAC THEN MATCH_MP_TAC GRADED_FORALL_PAIR THEN
  ASM_SIMP_TAC[SOURCE_QUOT_MOTIVE_GRADED; SOURCE_QUOT_MOTIVE_INTERP; SOURCE_QUOT_MOTIVE_SPACE; ST_ISTY_PIV] THEN
  X_GEN_TAC `m:V` THEN DISCH_TAC THEN
  SUBGOAL_THEN `st_mem S m (c_quotIndMotive (st_core S) (phi uParamName) a r)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SOURCE_QUOT_MOTIVE_SPACE]; ALL_TAC] THEN
  quot_use (ISPECL [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`rho:num->V`;`a:V`;`r:V`;`m:V`]
    SOURCE_QUOT_MINOR_GRADED) [] THEN MATCH_MP_TAC GRADED_FORALL_PAIR THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `minor:V` THEN DISCH_TAC THEN
  quot_use (ISPECL [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;
    `vpush minor (vpush m (vpush r (vpush a (rho:num->V))))`;`q_u`;`EBVar 3`;`EBVar 2`] SOURCE_QUOT_APP_GRADED)
    (q_u::LEVEL_EVAL::source_quot_bvars) THEN
  MATCH_MP_TAC GRADED_FORALL_PAIR THEN ASM_REWRITE_TAC(q_u::source_quot_bvars) THEN
  ASM_SIMP_TAC[SOURCE_QUOT_APP_INTERP; LEVEL_EVAL; CONJUNCT1 interp; num_CONV `3`; num_CONV `2`; ONE; vpush] THEN
  X_GEN_TAC `q:V` THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_QUOT_MOTIVE_APP THEN
  MAP_EVERY EXISTS_TAC [`(phi:kname->num) uParamName`;`a:V`;`r:V`] THEN
  ASM_SIMP_TAC(SOURCE_QUOT_SET_ISTY::source_quot_bvars));;
let source_quot_ind_signature_theorems = [
 "SOURCE_QUOT_SET_ISTY",SOURCE_QUOT_SET_ISTY;
 "SOURCE_QUOT_MOTIVE_SPACE",SOURCE_QUOT_MOTIVE_SPACE;
 "SOURCE_QUOT_MOTIVE_APP",SOURCE_QUOT_MOTIVE_APP;
 "SOURCE_QUOT_MOTIVE_GRADED",SOURCE_QUOT_MOTIVE_GRADED;
 "SOURCE_QUOT_MOTIVE_INTERP",SOURCE_QUOT_MOTIVE_INTERP;
 "SOURCE_QUOT_MINOR_GRADED",SOURCE_QUOT_MINOR_GRADED;
 "SOURCE_QUOT_INDTYPE_GRADED",SOURCE_QUOT_INDTYPE_GRADED];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE QUOT IND SIGNATURE VERIFIED] %s\n%!" name) source_quot_ind_signature_theorems;;
