(* The Eq recursor signature keeps the actual reflexivity minor and proof domain. *)
open Con_leche;;
open Set_model_eq;;
open Spine_model;;
open Nat_plain_rules;;
open Quot_rule_graded;;
open Source_eq_signatures;;
let eq_bvars = [CONJUNCT1 GradedDenoted; CONJUNCT1 interp; num_CONV `5`; num_CONV `4`; num_CONV `3`; num_CONV `2`; ONE; vpush];;
let SOURCE_EQ_MINOR_GRADED = prove
 (`!S env cval phi rho a x m. SetTheory S /\ Env_find env eqReflName=SOME e_reflRaw /\
    (!psi. cval eqReflName psi=st_pt S) /\ st_mem S a (st_typeU S (phi uParamName)) /\ st_mem S x a /\
    st_mem S m (c_eqMotiveSpace (st_core S) (phi u1ParamName) a x) ==>
    GradedDenoted S cval env e_recMinor phi (vpush m (vpush x (vpush a rho))) /\
    st_IsTy S (interp S cval env e_recMinor phi (vpush m (vpush x (vpush a rho))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `st_IsTy S a` ASSUME_TAC THENL [ASM_MESON_TAC[ST_ISTY_OF_MEM_TYPEU]; ALL_TAC] THEN
  quot_use (ISPECL [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;
    `vpush m (vpush x (vpush a (rho:num->V)))`;`EBVar 2`;`EBVar 1`;`e_u`] SOURCE_EQ_REFL_APP) (e_u::LEVEL_EVAL::eq_bvars) THEN
  REWRITE_TAC[e_recMinor] THEN MATCH_MP_TAC SOURCE_EQ_MOTIVE_APP THEN
  MAP_EVERY EXISTS_TAC [`a:V`;`x:V`;`(phi:kname->num) u1ParamName`] THEN ASM_REWRITE_TAC(e_u::LEVEL_EVAL::eq_bvars));;
let SOURCE_EQ_REC_GRADED = prove
 (`!S env cval phi rho. SetTheory S /\ EnvModel_pred S env cval /\ Env_find env eqName=SOME eqCI /\
    Env_find env eqReflName=SOME e_reflRaw /\ (!psi. cval eqName psi=c_eqV (st_core S) (psi uParamName)) /\
    (!psi. cval eqReflName psi=st_pt S) ==>
    GradedDenoted S cval env e_recType phi rho /\ st_IsTy S (interp S cval env e_recType phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[e_recType] THEN MATCH_MP_TAC GRADED_FORALL_PAIR THEN
  ASM_SIMP_TAC[QUOT_SORT_GRADED; QUOT_SORT_INTERP; ST_ISTY_TYPEU; e_u; LEVEL_EVAL] THEN X_GEN_TAC `a:V` THEN DISCH_TAC THEN
  SUBGOAL_THEN `st_IsTy S a` ASSUME_TAC THENL [ASM_MESON_TAC[ST_ISTY_OF_MEM_TYPEU]; ALL_TAC] THEN
  MATCH_MP_TAC GRADED_FORALL_PAIR THEN ASM_REWRITE_TAC eq_bvars THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
  MATCH_MP_TAC GRADED_FORALL_PAIR THEN ASM_SIMP_TAC[SOURCE_EQ_MOTIVE_GRADED; SOURCE_EQ_MOTIVE_INTERP; SOURCE_EQ_MOTIVE_SPACE; ST_ISTY_PIV] THEN
  X_GEN_TAC `m:V` THEN DISCH_TAC THEN
  SUBGOAL_THEN `st_mem S m (c_eqMotiveSpace (st_core S) (phi u1ParamName) a x)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SOURCE_EQ_MOTIVE_SPACE]; ALL_TAC] THEN
  quot_use (ISPECL [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`rho:num->V`;`a:V`;`x:V`;`m:V`] SOURCE_EQ_MINOR_GRADED) [] THEN
  MATCH_MP_TAC GRADED_FORALL_PAIR THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `r:V` THEN DISCH_TAC THEN
  MATCH_MP_TAC GRADED_FORALL_PAIR THEN ASM_REWRITE_TAC eq_bvars THEN X_GEN_TAC `y:V` THEN DISCH_TAC THEN
  quot_use (ISPECL [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;
    `vpush y (vpush r (vpush m (vpush x (vpush a (rho:num->V)))))`;`e_u`;`EBVar 4`;`EBVar 3`;`EBVar 0`] QUOT_EQ_APP_GRADED)
    (GSYM SOURCE_EQ_SYNTAX::e_u::LEVEL_EVAL::eq_bvars) THEN
  MATCH_MP_TAC GRADED_FORALL_PAIR THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[e_ap3; e_ap2; interp; E_EQCONST_INTERP; e_u; LEVEL_EVAL; num_CONV `4`; num_CONV `3`; num_CONV `2`; ONE; vpush; E_EQ_APP] THEN
  X_GEN_TAC `h:V` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;
    `vpush h (vpush y (vpush r (vpush m (vpush x (vpush a (rho:num->V))))))`;
    `EBVar 3`;`EBVar 1`;`EBVar 0`;`a:V`;`x:V`;`(phi:kname->num) u1ParamName`] SOURCE_EQ_MOTIVE_APP) THEN
  ASM_REWRITE_TAC(e_ap2::interp::eq_bvars));;
let source_eq_recursor_theorems = [
 "SOURCE_EQ_MINOR_GRADED",SOURCE_EQ_MINOR_GRADED;
 "SOURCE_EQ_REC_GRADED",SOURCE_EQ_REC_GRADED];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE EQ RECURSOR VERIFIED] %s\n%!" name) source_eq_recursor_theorems;;
