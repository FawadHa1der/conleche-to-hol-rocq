(* Grading of the exact Eq.rec stored RHS, including its motive and
   reflexivity application annotations. *)
open Con_leche;;
open Spine_model;;
open Quot_rule_graded;;
open Source_eq_signatures;;
open Source_eq_recursor;;
open Source_eq_execution;;
open Eq_rule_values;;
open Eq_spine_values;;
let EQ_MINOR_INTERP = prove
 (`!S env cval phi rho a x m. SetTheory S /\ Env_find env eqReflName=SOME e_reflRaw /\
   (!psi. cval eqReflName psi=st_pt S) ==>
   interp S cval env e_recMinor phi(vpush m(vpush x(vpush a rho)))=st_app S(st_app S m x)(st_pt S)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[e_recMinor;e_ap2;interp;E_REFLCONST_INTERP;
    e_u;LEVEL_EVAL;num_CONV `2`;ONE;vpush;ST_APP_PT]);;
let EQ_RULE_RHS_GRADED_TYPED = prove
 (`!S env cval phi rho. SetTheory S /\ EnvModel_pred S env cval /\ Env_find env eqName=SOME eqCI /\
   Env_find env eqReflName=SOME e_reflRaw /\
   (!psi. cval eqName psi=c_eqV(st_core S)(psi uParamName)) /\
   (!psi. cval eqReflName psi=st_pt S) ==>
   GradedDenoted S cval env source_eqRhs phi rho /\
   st_mem S(interp S cval env source_eqRhs phi rho)(eq_ruleTowerType S(phi uParamName)(phi u1ParamName))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_EQ_RHS;SOURCE_EQ_RULE;e_recRaw;HD;rr_rhs;EQ_RULE_TOWER_TYPE] THEN
  MATCH_MP_TAC GRADED_LAM_MEM_AS THEN
  ASM_SIMP_TAC[QUOT_SORT_GRADED;QUOT_SORT_INTERP;e_u;LEVEL_EVAL;ST_ISTY_TYPEU] THEN
  X_GEN_TAC `a:V` THEN DISCH_TAC THEN ASM_SIMP_TAC[ST_ISTY_PIV] THEN
  SUBGOAL_THEN `st_IsTy S a` ASSUME_TAC THENL [ASM_MESON_TAC[ST_ISTY_OF_MEM_TYPEU];ALL_TAC] THEN
  MATCH_MP_TAC GRADED_LAM_MEM_AS THEN ASM_REWRITE_TAC eq_bvars THEN
  X_GEN_TAC `x:V` THEN DISCH_TAC THEN ASM_SIMP_TAC[ST_ISTY_PIV] THEN
  MATCH_MP_TAC GRADED_LAM_MEM_AS THEN
  ASM_SIMP_TAC[SOURCE_EQ_MOTIVE_GRADED;SOURCE_EQ_MOTIVE_INTERP;EQ_MOTIVE_SPACE_ISTY] THEN
  X_GEN_TAC `m:V` THEN DISCH_TAC THEN ASM_SIMP_TAC[ST_ISTY_PIV] THEN
  MP_TAC(ISPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`rho:num->V`;
    `a:V`;`x:V`;`m:V`]SOURCE_EQ_MINOR_GRADED) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `st_IsTy S(st_app S(st_app S m x)(st_pt S))` ASSUME_TAC THENL
   [ASM_MESON_TAC[EQ_MOTIVE_MINOR_ISTY];ALL_TAC] THEN
  MATCH_MP_TAC GRADED_LAM_MEM_AS THEN ASM_SIMP_TAC[EQ_MINOR_INTERP] THEN
  X_GEN_TAC `r:V` THEN DISCH_TAC THEN ASM_REWRITE_TAC eq_bvars THEN ASM_MESON_TAC[EQ_MOTIVE_MINOR_ISTY]);;
let eq_rule_graded_theorems = [
 "EQ_MINOR_INTERP",EQ_MINOR_INTERP;
 "EQ_RULE_RHS_GRADED_TYPED",EQ_RULE_RHS_GRADED_TYPED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[EQ RULE GRADED VERIFIED] %s\n%!" name)eq_rule_graded_theorems;;
