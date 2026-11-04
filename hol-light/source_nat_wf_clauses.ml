(* Both actual certificate-application branches establish installed clauses.
   The unused fourth slot in the one-hypothesis case is filled by the same
   inhabited hypothesis; no extra guard or certificate is required. *)
open Con_leche;;
open Spine_model;;
open Graded_kernel;;
open Source_constants;;
open Source_value_install;;
open Source_nat_context;;
open Source_nat_wf_claims;;
open Source_nat_wf_context;;
open Source_nat_wf_applied;;
open Source_nat_wf_transport;;
open Source_nat_wf_installation;;
let SOURCE_WF_CLAUSE_ONE = prove
 (`!S cval env cv value hint phi h1 target proof rho v1.
   SetTheory S /\ GradedEnvModel S env cval /\ source_monoDecl env natName(ESort(LSucc LZero)) /\ ~(cv_name cv=natName) /\
   cv_lparams cv=[] /\ source_closedWithParams [] value /\ (!sigma. GradedDenoted S cval env value phi sigma) /\
   source_wfClaim S cval env phi(cv_name cv)value([h1],target)proof /\
   source_frame 2 h1 /\ source_natLeaves h1 /\ source_wfSelfFragment(cv_name cv)h1 /\
   source_frame 2 target /\ source_natLeaves target /\ source_wfSelfFragment(cv_name cv)target /\
   GSat S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)(MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env))source_natEquationContext phi rho /\
   GInferSem S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)(MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env))source_natEquationContext(source_readAt 2 h1)(ESort LZero) /\
   st_mem S v1(interp S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)(MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env))(source_readAt 2 h1)phi rho) /\
   GInferSem S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)(MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env))(source_wfContext h1 h1)(source_readAt 4 target)(ESort LZero) ==>
   ?w. st_mem S w(interp S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)(MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env))(source_readAt 2 target)phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_wfClaim S cval env phi(cv_name cv)value([h1],target)proof` THEN
  REWRITE_TAC[SOURCE_WF_CLAIM; FST; SND] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `inferred:kexpr` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_closedWithParams [](source_substConstAll(cv_name cv)value proof)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_WF_PROOF_SCOPE]; ALL_TAC] THEN
  SUBGOAL_THEN `source_frame 2(source_substConst0(cv_name cv)value h1) /\ source_natLeaves(source_substConst0(cv_name cv)value h1)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_WF_SUBSTITUTED_SHAPE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_gradedTy S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)(MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env))phi rho(source_readAt 2 h1)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_WF_INFERRED_GRADE THEN MAP_EVERY EXISTS_TAC [`source_natEquationContext`;`LZero`] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_frame 4(source_divModCertApplied(source_substConstAll(cv_name cv)value proof)(MAP(source_substConst0(cv_name cv)value)[h1])) /\ source_wfAllowed(source_substConst0(cv_name cv)value h1)(source_substConst0(cv_name cv)value h1)(source_divModCertApplied(source_substConstAll(cv_name cv)value proof)(MAP(source_substConst0(cv_name cv)value)[h1]))` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MAP] THEN MATCH_MP_TAC SOURCE_WF_APPLIED_ONE_FRAME THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_CLOSED_WITH_PARAMS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`cv:constant_val`;`value:kexpr`;`hint:reducibility_hint`;
    `phi:kname->num`;`h1:kexpr`;`h1:kexpr`;`target:kexpr`;`source_divModCertApplied(source_substConstAll(cv_name cv)value proof)(MAP(source_substConst0(cv_name cv)value)[h1])`;`inferred:kexpr`;`rho:num->V`;`v1:V`;`v1:V`]
    SOURCE_WF_INSTALLED_STATEMENT) THEN ASM_REWRITE_TAC[]);;
let SOURCE_WF_CLAUSE_TWO = prove
 (`!S cval env cv value hint phi h1 h2 target proof rho v1 v2.
   SetTheory S /\ GradedEnvModel S env cval /\ source_monoDecl env natName(ESort(LSucc LZero)) /\ ~(cv_name cv=natName) /\
   cv_lparams cv=[] /\ source_closedWithParams [] value /\ (!sigma. GradedDenoted S cval env value phi sigma) /\
   source_wfClaim S cval env phi(cv_name cv)value([h1;h2],target)proof /\
   source_frame 2 h1 /\ source_natLeaves h1 /\ source_wfSelfFragment(cv_name cv)h1 /\
   source_frame 2 h2 /\ source_natLeaves h2 /\ source_wfSelfFragment(cv_name cv)h2 /\
   source_frame 2 target /\ source_natLeaves target /\ source_wfSelfFragment(cv_name cv)target /\
   GSat S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)(MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env))source_natEquationContext phi rho /\
   GInferSem S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)(MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env))source_natEquationContext(source_readAt 2 h1)(ESort LZero) /\
   st_mem S v1(interp S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)(MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env))(source_readAt 2 h1)phi rho) /\
   GInferSem S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)(MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env))source_natEquationContext(source_readAt 2 h2)(ESort LZero) /\
   st_mem S v2(interp S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)(MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env))(source_readAt 2 h2)phi rho) /\
   GInferSem S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)(MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env))(source_wfContext h1 h2)(source_readAt 4 target)(ESort LZero) ==>
   ?w. st_mem S w(interp S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)(MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env))(source_readAt 2 target)phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_wfClaim S cval env phi(cv_name cv)value([h1;h2],target)proof` THEN
  REWRITE_TAC[SOURCE_WF_CLAIM; FST; SND] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `inferred:kexpr` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_closedWithParams [](source_substConstAll(cv_name cv)value proof)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_WF_PROOF_SCOPE]; ALL_TAC] THEN
  SUBGOAL_THEN `source_frame 2(source_substConst0(cv_name cv)value h1) /\ source_natLeaves(source_substConst0(cv_name cv)value h1)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_WF_SUBSTITUTED_SHAPE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_gradedTy S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)(MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env))phi rho(source_readAt 2 h1)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_WF_INFERRED_GRADE THEN MAP_EVERY EXISTS_TAC [`source_natEquationContext`;`LZero`] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_frame 2(source_substConst0(cv_name cv)value h2) /\ source_natLeaves(source_substConst0(cv_name cv)value h2)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_WF_SUBSTITUTED_SHAPE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_gradedTy S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)(MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env))phi rho(source_readAt 2 h2)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_WF_INFERRED_GRADE THEN MAP_EVERY EXISTS_TAC [`source_natEquationContext`;`LZero`] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_frame 4(source_divModCertApplied(source_substConstAll(cv_name cv)value proof)(MAP(source_substConst0(cv_name cv)value)[h1;h2])) /\ source_wfAllowed(source_substConst0(cv_name cv)value h1)(source_substConst0(cv_name cv)value h2)(source_divModCertApplied(source_substConstAll(cv_name cv)value proof)(MAP(source_substConst0(cv_name cv)value)[h1;h2]))` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MAP] THEN MATCH_MP_TAC SOURCE_WF_APPLIED_TWO_FRAME THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_CLOSED_WITH_PARAMS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`cv:constant_val`;`value:kexpr`;`hint:reducibility_hint`;
    `phi:kname->num`;`h1:kexpr`;`h2:kexpr`;`target:kexpr`;`source_divModCertApplied(source_substConstAll(cv_name cv)value proof)(MAP(source_substConst0(cv_name cv)value)[h1;h2])`;`inferred:kexpr`;`rho:num->V`;`v1:V`;`v2:V`]
    SOURCE_WF_INSTALLED_STATEMENT) THEN ASM_REWRITE_TAC[]);;
let source_nat_wf_clauses_theorems = ["SOURCE_WF_CLAUSE_ONE",SOURCE_WF_CLAUSE_ONE;"SOURCE_WF_CLAUSE_TWO",SOURCE_WF_CLAUSE_TWO];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT WF CLAUSES VERIFIED] %s\n%!" name) source_nat_wf_clauses_theorems;;
