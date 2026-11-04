(* Grading of the exact Quot.lift signature, retaining its invariance proof. *)
open Con_leche;;
open Spine_model;;
open Nat_plain_rules;;
open Quot_rule_values;;
open Quot_spine_values;;
open Quot_rule_graded;;
open Source_quot_signatures;;
let SOURCE_QUOT_LIFTTYPE_GRADED = prove
 (`!S env cval phi rho. SetTheory S /\ EnvModel_pred S env cval /\ Env_find env quotName=SOME q_raw /\
    Env_find env eqName=SOME eqCI ==> GradedDenoted S cval env q_liftType phi rho /\
      st_IsTy S (interp S cval env q_liftType phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[q_liftType] THEN MATCH_MP_TAC GRADED_FORALL_PAIR THEN
  ASM_SIMP_TAC[QUOT_SORT_GRADED; QUOT_SORT_INTERP; q_u; LEVEL_EVAL; ST_ISTY_TYPEU] THEN
  X_GEN_TAC `a:V` THEN DISCH_TAC THEN SUBGOAL_THEN `st_IsTy S a` ASSUME_TAC THENL
   [ASM_MESON_TAC[ST_ISTY_OF_MEM_TYPEU]; ALL_TAC] THEN
  MATCH_MP_TAC GRADED_FORALL_PAIR THEN ASM_SIMP_TAC[QUOT_REL_GRADED; QUOT_LIFT_ANNOTATION_READ; QUOT_SPACES_ISTY] THEN
  X_GEN_TAC `r:V` THEN DISCH_TAC THEN MATCH_MP_TAC GRADED_FORALL_PAIR THEN
  ASM_SIMP_TAC[QUOT_SORT_GRADED; QUOT_SORT_INTERP; q_v; LEVEL_EVAL; ST_ISTY_TYPEU] THEN
  X_GEN_TAC `d:V` THEN DISCH_TAC THEN SUBGOAL_THEN `st_IsTy S d` ASSUME_TAC THENL
   [ASM_MESON_TAC[ST_ISTY_OF_MEM_TYPEU]; ALL_TAC] THEN
  MATCH_MP_TAC GRADED_FORALL_PAIR THEN ASM_SIMP_TAC[QUOT_LIFT_FUN_GRADED; QUOT_LIFT_ANNOTATION_READ; ST_ISTY_PIV] THEN
  X_GEN_TAC `f:V` THEN DISCH_TAC THEN MATCH_MP_TAC GRADED_FORALL_PAIR THEN
  ASM_SIMP_TAC[QUOT_LIFT_INV_GRADED; QUOT_LIFT_INV_INTERP; QUOT_SPACES_ISTY] THEN
  X_GEN_TAC `h:V` THEN DISCH_TAC THEN
  quot_use (ISPECL [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;
    `vpush h (vpush f (vpush d (vpush r (vpush a (rho:num->V)))))`;`q_u`;`EBVar 4`;`EBVar 3`] SOURCE_QUOT_APP_GRADED)
    (q_u::LEVEL_EVAL::source_quot_bvars) THEN
  MATCH_MP_TAC GRADED_FORALL_PAIR THEN ASM_REWRITE_TAC(q_u::source_quot_bvars));;
let source_quot_lift_signature_theorems = ["SOURCE_QUOT_LIFTTYPE_GRADED",SOURCE_QUOT_LIFTTYPE_GRADED];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE QUOT LIFT SIGNATURE VERIFIED] %s\n%!" name) source_quot_lift_signature_theorems;;
