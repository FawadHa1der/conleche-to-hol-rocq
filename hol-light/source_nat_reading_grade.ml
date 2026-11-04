(* The same source substitution transports all graded application slots,
   including both proof-fibre and strict-domain conditions. *)
open Con_leche;;
open Spine_model;;
open Source_syntax;;
open Source_constants;;
open Source_value_install;;
open Source_nat_equations;;
open Source_nat_fragment;;
open Source_nat_reading;;
let SOURCE_NAT_OTHER_CONSTANT_GRADE = prove
 (`!S cval env ci w c us phi rho. ~(ci_name ci=c) /\
   GradedDenoted S (extend_cval(ci_name ci)w cval)(MK_env(CONS ci(env_consts env))(env_tables env))(EConst c us)phi rho ==>
   GradedDenoted S cval env (EConst c us)phi rho`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GradedDenoted; ENV_FIND; env_consts; find_const] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let SOURCE_NAT_DEFINITION_GRADE = prove
 (`!e S cval env cv value hint d phi rho. source_natFragment e /\ cv_lparams cv=[] /\ source_closedWithParams [] value /\
   GradedDenoted S cval env value phi rho /\
   GradedDenoted S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)
     (MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env))(source_readAt d e)phi rho ==>
   GradedDenoted S cval env (source_readAt d (source_substConst0(cv_name cv)value e))phi rho`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NAT_FRAGMENT] THENL
   [SIMP_TAC[SOURCE_READ_AT; SOURCE_CLOSEN; SOURCE_SUBST_CONST0; GradedDenoted];
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_SUBST_CONST0] THEN COND_CASES_TAC THENL
     [REWRITE_TAC[SOURCE_READ_AT] THEN SUBGOAL_THEN `source_closeN d 0 value=value` SUBST1_TAC THENL
       [ASM_MESON_TAC[SOURCE_CLOSE_NO_FVARS; SOURCE_CLOSED_WITH_PARAMS]; ASM_REWRITE_TAC[]];
      RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_READ_AT; SOURCE_CLOSEN]) THEN REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN] THEN
      MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIDefn cv value hint`;
        `source_valueReading S cval env value`;`a0:kname`;`[]:klevel list`;`phi:kname->num`;`rho:num->V`]
        SOURCE_NAT_OTHER_CONSTANT_GRADE) THEN ASM_REWRITE_TAC[ci_name; toConstantVal] THEN ASM_MESON_TAC[]];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `interp S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)
      (MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env))(source_readAt d a0)phi rho=
      interp S cval env (source_readAt d(source_substConst0(cv_name cv)value a0))phi rho` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_NAT_DEFINITION_READING THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `interp S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)
      (MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env))(source_readAt d a1)phi rho=
      interp S cval env (source_readAt d(source_substConst0(cv_name cv)value a1))phi rho` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_NAT_DEFINITION_READING THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_READ_AT; SOURCE_CLOSEN; el 4(CONJUNCTS GradedDenoted)]) THEN
    REWRITE_TAC[SOURCE_READ_AT; SOURCE_SUBST_CONST0; SOURCE_CLOSEN; el 4(CONJUNCTS GradedDenoted)] THEN
    ASM_MESON_TAC[]]);;
let source_nat_reading_grade_theorems = [
 "SOURCE_NAT_OTHER_CONSTANT_GRADE",SOURCE_NAT_OTHER_CONSTANT_GRADE;
 "SOURCE_NAT_DEFINITION_GRADE",SOURCE_NAT_DEFINITION_GRADE];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT READING GRADE VERIFIED] %s\n%!" name) source_nat_reading_grade_theorems;;
