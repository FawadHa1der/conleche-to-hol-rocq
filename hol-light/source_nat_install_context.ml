(* Move the exact recurrence context and substituted annotations across
   insertion of a structural Nat operation. *)
open Con_leche;;
open Spine_model;;
open Source_syntax;;
open Source_constants;;
open Source_nat_context;;
open Source_nat_fragment;;
open Source_nat_substitution;;
open Source_reduce_retained;;
let SOURCE_NAT_SUBSTITUTED_SHAPE = prove
 (`!e n value. source_natFragment e /\ source_closedWithParams [] value ==>
   source_frame 2(source_substConst0 n value e) /\ source_natLeaves(source_substConst0 n value e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_SUBST_CONST0_FRAME THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_CLOSED_FRAME THEN ASM_MESON_TAC[SOURCE_CLOSED_WITH_PARAMS];
      ASM_MESON_TAC[SOURCE_NAT_FRAGMENT_FRAME]];
    SUBGOAL_THEN `source_fvarLeaves(source_substConst0 n value e)=source_fvarLeaves e` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_SUBST_CONST0_LEAVES; SOURCE_CLOSED_WITH_PARAMS];
      ASM_REWRITE_TAC[SOURCE_NAT_LEAVES] THEN ASM_MESON_TAC[SOURCE_NAT_FRAGMENT_LEAVES; SOURCE_NAT_LEAVES]]]);;
let SOURCE_NAT_CONTEXT_BACK = prove
 (`!S cval env ci w phi rho. SetTheory S /\ GradedEnvModel S env cval /\
   source_monoDecl env natName (ESort(LSucc LZero)) /\ ~(ci_name ci=natName) /\
   GSat S (extend_cval(ci_name ci)w cval)(MK_env(CONS ci(env_consts env))(env_tables env)) source_natEquationContext phi rho ==>
   GSat S cval env source_natEquationContext phi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`]
    SOURCE_NAT_CONTEXT_SAT) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `GSat S (extend_cval(ci_name ci)w cval)(MK_env(CONS ci(env_consts env))(env_tables env)) source_natEquationContext phi rho` THEN
  REWRITE_TAC[SOURCE_NAT_EQUATION_CONTEXT; GSat] THEN ASM_SIMP_TAC[SOURCE_CONSTANT_OTHER_EXTENSION] THEN
  REWRITE_TAC[interp; shiftE; LT; ADD_CLAUSES] THEN MESON_TAC[]);;
let source_nat_install_context_theorems = [
 "SOURCE_NAT_SUBSTITUTED_SHAPE",SOURCE_NAT_SUBSTITUTED_SHAPE;
 "SOURCE_NAT_CONTEXT_BACK",SOURCE_NAT_CONTEXT_BACK];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT INSTALL CONTEXT VERIFIED] %s\n%!" name) source_nat_install_context_theorems;;
