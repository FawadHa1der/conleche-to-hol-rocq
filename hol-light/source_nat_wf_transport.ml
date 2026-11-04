(* Transport the graded type and exact context facts of WF statements
   through the actual definition insertion, without changing Eq's level. *)
open Con_leche;;
open Spine_model;;
open Graded_kernel;;
open Source_syntax;;
open Source_constants;;
open Source_binder;;
open Source_value_install;;
open Source_nat_context;;
open Source_nat_substitution;;
open Source_nat_wf_context;;
open Source_nat_wf_reading;;
open Source_nat_wf_reading_grade;;
let SOURCE_WF_SUBSTITUTED_SHAPE = prove
 (`!e n value. source_frame 2 e /\ source_natLeaves e /\ source_closedWithParams [] value ==>
   source_frame 2(source_substConst0 n value e) /\ source_natLeaves(source_substConst0 n value e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_SUBST_CONST0_FRAME THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_CLOSED_FRAME THEN ASM_MESON_TAC[SOURCE_CLOSED_WITH_PARAMS];
    SUBGOAL_THEN `source_fvarLeaves(source_substConst0 n value e)=source_fvarLeaves e` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_SUBST_CONST0_LEAVES; SOURCE_CLOSED_WITH_PARAMS];
      ASM_REWRITE_TAC[SOURCE_NAT_LEAVES] THEN ASM_MESON_TAC[SOURCE_NAT_LEAVES]]]);;
let SOURCE_WF_GRADE_TRANSPORT = prove
 (`!S cval env cv value hint d e phi rho. source_wfSelfFragment(cv_name cv)e /\ cv_lparams cv=[] /\ source_closedWithParams [] value /\
   GradedDenoted S cval env value phi rho /\
   source_gradedTy S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)
     (MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env))phi rho(source_readAt d e) ==>
   source_gradedTy S cval env phi rho(source_readAt d(source_substConst0(cv_name cv)value e))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_GRADEDTY] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_WF_DEFINITION_GRADE THEN EXISTS_TAC `hint:reducibility_hint` THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[SOURCE_WF_DEFINITION_READING]]);;
let SOURCE_WF_INFERRED_GRADE = prove
 (`!S cval env Gamma phi rho e u. SetTheory S /\ GSat S cval env Gamma phi rho /\
   GInferSem S cval env Gamma e(ESort u) ==> source_gradedTy S cval env phi rho e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_GRADEDTY] THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`Gamma:kexpr list`;`e:kexpr`;`ESort u`;
    `phi:kname->num`;`rho:num->V`] GINFER_AT) THEN ASM_REWRITE_TAC[el 2(CONJUNCTS interp)] THEN
  ASM_MESON_TAC[ST_ISTY_OF_MEM_TYPEU]);;
let SOURCE_WF_READ_TWO_PUSH = prove
 (`!S cval env phi rho e v1 v2. source_frame 2 e ==>
   interp S cval env(source_readAt 4 e)phi(vpush v2(vpush v1 rho))=interp S cval env(source_readAt 2 e)phi rho`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN `source_frame 3 e` ASSUME_TAC THENL
   [REWRITE_TAC[num_CONV `3`] THEN ASM_SIMP_TAC[SOURCE_FRAME_WEAKEN];
    ASM_SIMP_TAC[num_CONV `4`; SOURCE_INTERP_WEAKEN] THEN ASM_SIMP_TAC[num_CONV `3`; SOURCE_INTERP_WEAKEN]]);;
let SOURCE_WF_CONTEXT_GOOD = prove
 (`!S cval env phi rho h1 h2 e. SetTheory S /\ GradedEnvModel S env cval /\
   source_monoDecl env natName(ESort(LSucc LZero)) /\ source_frame 4 e /\ source_wfAllowed h1 h2 e /\
   source_gradedTy S cval env phi rho(source_readAt 4 h1) /\ source_gradedTy S cval env phi rho(source_readAt 4 h2) ==>
   source_iotaGood S cval env phi 4(source_wfContext h1 h2)rho e`,
  REWRITE_TAC[SOURCE_IOTA_GOOD] THEN MESON_TAC[SOURCE_WF_CONTEXT_OK; SOURCE_WF_CONTEXT_LEAVES]);;
let source_nat_wf_transport_theorems = [
 "SOURCE_WF_SUBSTITUTED_SHAPE",SOURCE_WF_SUBSTITUTED_SHAPE;
 "SOURCE_WF_GRADE_TRANSPORT",SOURCE_WF_GRADE_TRANSPORT;
 "SOURCE_WF_INFERRED_GRADE",SOURCE_WF_INFERRED_GRADE;
 "SOURCE_WF_READ_TWO_PUSH",SOURCE_WF_READ_TWO_PUSH;
 "SOURCE_WF_CONTEXT_GOOD",SOURCE_WF_CONTEXT_GOOD];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT WF TRANSPORT VERIFIED] %s\n%!" name) source_nat_wf_transport_theorems;;
