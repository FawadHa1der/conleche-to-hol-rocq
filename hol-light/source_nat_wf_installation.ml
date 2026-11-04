(* A successful pre-insertion certificate realizes the installed WF
   statement. Every context, grading and reading transport is constructed. *)
open Con_leche;;
open Spine_model;;
open Graded_kernel;;
open Source_syntax;;
open Source_constants;;
open Source_value_install;;
open Source_nat_context;;
open Source_nat_substitution;;
open Source_nat_install_context;;
open Source_nat_wf_context;;
open Source_nat_wf_reading;;
open Source_nat_wf_transport;;
open Source_nat_wf_realize;;
let SOURCE_WF_INSTALLED_STATEMENT = prove
 (`!S cval env cv value hint phi h1 h2 target applied inferred rho v1 v2.
   SetTheory S /\ GradedEnvModel S env cval /\ source_monoDecl env natName(ESort(LSucc LZero)) /\ ~(cv_name cv=natName) /\
   cv_lparams cv=[] /\ source_closedWithParams [] value /\ (!sigma. GradedDenoted S cval env value phi sigma) /\
   source_fullClaim S cval env phi 4 applied inferred /\ source_defeqClaim S cval env phi 4 inferred(source_substConst0(cv_name cv)value target) /\
   source_frame 2 h1 /\ source_frame 2 h2 /\ source_frame 2 target /\ source_natLeaves target /\
   source_wfSelfFragment(cv_name cv)h1 /\ source_wfSelfFragment(cv_name cv)h2 /\ source_wfSelfFragment(cv_name cv)target /\
   source_frame 4 applied /\ source_wfAllowed(source_substConst0(cv_name cv)value h1)(source_substConst0(cv_name cv)value h2)applied /\
   GSat S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)(MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env))source_natEquationContext phi rho /\
   source_gradedTy S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)(MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env))phi(rho)(source_readAt 2(h1)) /\ source_gradedTy S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)(MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env))phi(rho)(source_readAt 2(h2)) /\
   st_mem S v1(interp S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)(MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env))(source_readAt 2(h1))phi(rho)) /\ st_mem S v2(interp S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)(MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env))(source_readAt 2(h2))phi(rho)) /\
   GInferSem S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)(MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env))(source_wfContext h1 h2)(source_readAt 4(target))(ESort LZero) ==>
   ?w. st_mem S w(interp S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)(MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env))(source_readAt 2(target))phi(rho))`,
  let ne=`MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env)` in let nv=`extend_cval(cv_name cv)(source_valueReading S cval env value)cval` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame 2 value` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CLOSED_FRAME THEN ASM_MESON_TAC[SOURCE_CLOSED_WITH_PARAMS]; ALL_TAC] THEN
  SUBGOAL_THEN `source_frame 2(source_substConst0(cv_name cv)value h1) /\ source_frame 2(source_substConst0(cv_name cv)value h2) /\
    source_frame 2(source_substConst0(cv_name cv)value target) /\ source_natLeaves(source_substConst0(cv_name cv)value target)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SUBST_CONST0_FRAME; SOURCE_WF_SUBSTITUTED_SHAPE]; ALL_TAC] THEN
  SUBGOAL_THEN `GSat S cval env source_natEquationContext phi rho` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIDefn cv value hint`;
     `source_valueReading S cval env value`;`phi:kname->num`;`rho:num->V`] SOURCE_NAT_CONTEXT_BACK) THEN
    ASM_REWRITE_TAC[ci_name; toConstantVal]; ALL_TAC] THEN
  SUBGOAL_THEN `source_gradedTy S cval env phi rho(source_readAt 2(source_substConst0(cv_name cv)value h1))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_WF_GRADE_TRANSPORT THEN EXISTS_TAC `hint:reducibility_hint` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `st_mem S v1(interp S cval env(source_readAt 2(source_substConst0(cv_name cv)value h1))phi rho)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h1:kexpr`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`cv:constant_val`;`value:kexpr`;
     `hint:reducibility_hint`;`2`;`phi:kname->num`;`rho:num->V`] SOURCE_WF_DEFINITION_READING) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_gradedTy S cval env phi rho(source_readAt 2(source_substConst0(cv_name cv)value h2))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_WF_GRADE_TRANSPORT THEN EXISTS_TAC `hint:reducibility_hint` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `st_mem S v2(interp S cval env(source_readAt 2(source_substConst0(cv_name cv)value h2))phi rho)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h2:kexpr`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`cv:constant_val`;`value:kexpr`;
     `hint:reducibility_hint`;`2`;`phi:kname->num`;`rho:num->V`] SOURCE_WF_DEFINITION_READING) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `GSat S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)(MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env))(source_wfContext h1 h2)phi(vpush v2(vpush v1 rho))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_WF_CONTEXT_SAT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_gradedTy S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)(MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env))phi(vpush v2(vpush v1 rho))(source_readAt 4(target))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_WF_INFERRED_GRADE THEN MAP_EVERY EXISTS_TAC [`source_wfContext h1 h2`;`LZero`] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_gradedTy S cval env phi(vpush v2(vpush v1 rho))(source_readAt 4(source_substConst0(cv_name cv)value target))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_WF_GRADE_TRANSPORT THEN EXISTS_TAC `hint:reducibility_hint` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `st_mem S (interp S cval env(source_readAt 4 applied)phi(vpush v2(vpush v1 rho)))
    (interp S cval env(source_readAt 2(source_substConst0(cv_name cv)value target))phi rho)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_WF_REALIZE_CONTEXT THEN MAP_EVERY EXISTS_TAC
     [`source_substConst0(cv_name cv)value h1`;`source_substConst0(cv_name cv)value h2`;`inferred:kexpr`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `interp S cval env(source_readAt 4 applied)phi(vpush v2(vpush v1 rho)):V` THEN
  MP_TAC(ISPECL [`target:kexpr`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`cv:constant_val`;`value:kexpr`;
     `hint:reducibility_hint`;`2`;`phi:kname->num`;`rho:num->V`] SOURCE_WF_DEFINITION_READING) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_nat_wf_installation_theorems = ["SOURCE_WF_INSTALLED_STATEMENT",SOURCE_WF_INSTALLED_STATEMENT];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT WF INSTALLATION VERIFIED] %s\n%!" name) source_nat_wf_installation_theorems;;
