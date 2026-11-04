(* Quot.sound keeps both constructor applications and the actual Eq result. *)
open Con_leche;;
open Spine_model;;
open Nat_plain_rules;;
open Quot_rule_graded;;
open Source_quot_signatures;;
let SOURCE_QUOT_SOUNDTYPE_GRADED = prove
 (`!S env cval phi rho. SetTheory S /\ EnvModel_pred S env cval /\ Env_find env quotName=SOME q_raw /\
    Env_find env quotMkName=SOME q_mkRaw /\ Env_find env eqName=SOME eqCI /\
    (!psi. cval quotName psi=c_quotV (st_core S) (psi uParamName)) /\
    (!psi. cval quotMkName psi=c_quotMkV (st_core S) (psi uParamName)) ==>
    GradedDenoted S cval env q_soundType phi rho /\ st_IsTy S (interp S cval env q_soundType phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[q_soundType] THEN MATCH_MP_TAC GRADED_FORALL_PAIR THEN
  ASM_SIMP_TAC[QUOT_SORT_GRADED; QUOT_SORT_INTERP; q_u; LEVEL_EVAL; ST_ISTY_TYPEU] THEN
  X_GEN_TAC `a:V` THEN DISCH_TAC THEN SUBGOAL_THEN `st_IsTy S a` ASSUME_TAC THENL
   [ASM_MESON_TAC[ST_ISTY_OF_MEM_TYPEU]; ALL_TAC] THEN
  MATCH_MP_TAC GRADED_FORALL_PAIR THEN ASM_SIMP_TAC[QUOT_REL_GRADED; QUOT_LIFT_ANNOTATION_READ; QUOT_SPACES_ISTY] THEN
  X_GEN_TAC `r:V` THEN DISCH_TAC THEN MATCH_MP_TAC GRADED_FORALL_PAIR THEN ASM_REWRITE_TAC source_quot_bvars THEN
  X_GEN_TAC `x:V` THEN DISCH_TAC THEN MATCH_MP_TAC GRADED_FORALL_PAIR THEN ASM_REWRITE_TAC source_quot_bvars THEN
  X_GEN_TAC `y:V` THEN DISCH_TAC THEN
  quot_use (ISPECL [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;
    `vpush y (vpush x (vpush r (vpush a (rho:num->V))))`;`EBVar 2`;`EBVar 1`;`EBVar 0`;`a:V`] QUOT_REL_APP_GRADED)
    source_quot_bvars THEN MATCH_MP_TAC GRADED_FORALL_PAIR THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `h:V` THEN DISCH_TAC THEN
  quot_use (ISPECL [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;
    `vpush h (vpush y (vpush x (vpush r (vpush a (rho:num->V)))))`;`q_u`;`EBVar 4`;`EBVar 3`] SOURCE_QUOT_APP_GRADED)
    (q_u::LEVEL_EVAL::source_quot_bvars) THEN
  quot_use (ISPECL [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;
    `vpush h (vpush y (vpush x (vpush r (vpush a (rho:num->V)))))`;`q_u`;`EBVar 4`;`EBVar 3`;`EBVar 2`] SOURCE_QUOT_MK_APP_GRADED)
    (q_u::LEVEL_EVAL::source_quot_bvars) THEN
  quot_use (ISPECL [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;
    `vpush h (vpush y (vpush x (vpush r (vpush a (rho:num->V)))))`;`q_u`;`EBVar 4`;`EBVar 3`;`EBVar 1`] SOURCE_QUOT_MK_APP_GRADED)
    (q_u::LEVEL_EVAL::source_quot_bvars) THEN
  MATCH_MP_TAC QUOT_EQ_APP_GRADED THEN ASM_REWRITE_TAC[q_u; LEVEL_EVAL] THEN
  ASM_SIMP_TAC(SOURCE_QUOT_APP_INTERP::LEVEL_EVAL::source_quot_bvars));;
let source_quot_sound_signature_theorems = ["SOURCE_QUOT_SOUNDTYPE_GRADED",SOURCE_QUOT_SOUNDTYPE_GRADED];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE QUOT SOUND SIGNATURE VERIFIED] %s\n%!" name) source_quot_sound_signature_theorems;;
