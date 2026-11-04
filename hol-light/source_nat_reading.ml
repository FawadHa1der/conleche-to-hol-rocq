(* Actual definition insertion commutes with pre-insertion substitution on
   the source recurrence fragment. No semantic value oracle is used. *)
open Con_leche;;
open Source_syntax;;
open Source_constants;;
open Source_value_install;;
open Source_reduce_retained;;
open Source_nat_equations;;
open Source_nat_fragment;;
open Source_nat_substitution;;
let SOURCE_NAT_DEFINITION_OWN_READING = prove
 (`!S cval env cv value hint phi rho. cv_lparams cv=[] /\ source_closedWithParams [] value ==>
   interp S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)
     (MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env))(EConst(cv_name cv)[])phi rho=
   interp S cval env value phi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`extend_cval(cv_name cv)(source_valueReading S cval env value)cval`;
    `MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env)`;`phi:kname->num`;`rho:num->V`;
    `cv_name cv`;`[]:klevel list`;`CIDefn cv value hint`] INTERP_ECONST_SOME) THEN
  ASM_REWRITE_TAC[ENV_FIND; env_consts; find_const; ci_name; toConstantVal; extend_cval] THEN
  ASM_MESON_TAC[SOURCE_NAT_MONO_VALUE_READING]);;
let SOURCE_NAT_DEFINITION_CONSTANT = prove
 (`!S cval env cv value hint c phi rho. cv_lparams cv=[] /\ source_closedWithParams [] value ==>
   interp S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)
     (MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env))(EConst c [])phi rho=
   interp S cval env (source_substConst0(cv_name cv)value(EConst c []))phi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_SUBST_CONST0] THEN COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_NAT_DEFINITION_OWN_READING];
    MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIDefn cv value hint`;
      `source_valueReading S cval env value`;`c:kname`;`[]:klevel list`;`phi:kname->num`;`rho:num->V`]
      SOURCE_CONSTANT_OTHER_EXTENSION) THEN ASM_REWRITE_TAC[ci_name; toConstantVal] THEN ASM_MESON_TAC[]]);;
let SOURCE_NAT_DEFINITION_READING = prove
 (`!e S cval env cv value hint d phi rho. source_natFragment e /\ cv_lparams cv=[] /\ source_closedWithParams [] value ==>
   interp S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)
     (MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env))(source_readAt d e)phi rho=
   interp S cval env (source_readAt d (source_substConst0(cv_name cv)value e))phi rho`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NAT_FRAGMENT] THENL
   [SIMP_TAC[SOURCE_READ_AT; SOURCE_CLOSEN; SOURCE_SUBST_CONST0; interp];
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN] THEN
    SUBGOAL_THEN `source_closeN d 0 (source_substConst0(cv_name cv)value(EConst a0 []))=
      source_substConst0(cv_name cv)value(EConst a0 [])` SUBST1_TAC THENL
     [REWRITE_TAC[SOURCE_SUBST_CONST0] THEN COND_CASES_TAC THEN REWRITE_TAC[SOURCE_CLOSEN] THEN
      ASM_MESON_TAC[SOURCE_CLOSE_NO_FVARS; SOURCE_CLOSED_WITH_PARAMS];
      ASM_MESON_TAC[SOURCE_NAT_DEFINITION_CONSTANT]];
    REPEAT STRIP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_READ_AT]) THEN
    ASM_SIMP_TAC[SOURCE_SUBST_CONST0; SOURCE_READ_AT; SOURCE_CLOSEN; el 4(CONJUNCTS interp)]]);;
let source_nat_reading_theorems = [
 "SOURCE_NAT_DEFINITION_OWN_READING",SOURCE_NAT_DEFINITION_OWN_READING;
 "SOURCE_NAT_DEFINITION_CONSTANT",SOURCE_NAT_DEFINITION_CONSTANT;
 "SOURCE_NAT_DEFINITION_READING",SOURCE_NAT_DEFINITION_READING];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT READING VERIFIED] %s\n%!" name) source_nat_reading_theorems;;
