(* Value and grading preservation for Eq.rec on any original proof major.
   All six domains come from the existing graded redex; no new runtime
   check or assumption about preparation is introduced. *)
open Con_leche;;
open Spine_model;;
open Source_eq_grading;;
open Eq_rule_values;;
open Eq_spine_values;;
open Eq_rule_graded;;
open Quot_rule_graded;;
let EQ_INTERPRETATION = new_definition
 `EqInterpretation S env cval <=> Env_find env eqName=SOME eqCI /\
   Env_find env eqReflName=SOME e_reflRaw /\ Env_find env eqRecName=SOME e_recRaw /\
   (!psi. cval eqName psi=c_eqV(st_core S)(psi uParamName)) /\
   (!psi. cval eqReflName psi=st_pt S) /\
   (!psi. cval eqRecName psi=c_eqRecV(st_core S)(psi uParamName)(psi u1ParamName))`;;
let EQ_INSTALLED_INTERPRETATION = prove
 (`!S env cval. SetTheory S ==> EqInterpretation S(e_installedEnv env)(e_recVal S cval)`,
  SIMP_TAC[EQ_INTERPRETATION;SOURCE_EQ_INSTALLED_LOOKUPS;SOURCE_EQ_INSTALLED_VALUES]);;
let EQ_INTERPRETATION_EXTEND = prove
 (`!S env cval ci value. EqInterpretation S env cval /\ Env_find env(ci_name ci)=NONE ==>
   EqInterpretation S(MK_env(CONS ci(env_consts env))(env_tables env))(extend_cval(ci_name ci)value cval)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EQ_INTERPRETATION] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(eqName=ci_name ci) /\ ~(eqReflName=ci_name ci) /\ ~(eqRecName=ci_name ci)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ENV_FIND_NONE_NE];
    ASM_SIMP_TAC[extend_cval] THEN REWRITE_TAC[ENV_FIND;env_consts;find_const] THEN
    ASM_REWRITE_TAC[EQ_SYM_EQ;GSYM ENV_FIND]]);;
let EQ_LEVEL_SUBST_U1U = prove
 (`!phi u v. Level_substFn phi[u1ParamName;uParamName][v;u]uParamName=Level_eval phi u /\
   Level_substFn phi[u1ParamName;uParamName][v;u]u1ParamName=Level_eval phi v`,
  REWRITE_TAC[LEVEL_SUBSTFN;LEVEL_SUBST_GO;LEVEL_SUBST_HEAD;uParamName;u1ParamName;
    injectivity "kname";injectivity "list";distinctness "list";ARITH_EQ]);;
let EQ_REC_HEAD_INTERP = prove
 (`!S env cval phi rho u v. EqInterpretation S env cval ==>
   interp S cval env(EConst eqRecName[v;u])phi rho=c_eqRecV(st_core S)(Level_eval phi u)(Level_eval phi v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EQ_INTERPRETATION] THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
    `eqRecName`;`[v:klevel;u]`;`e_recRaw`]INTERP_ECONST_SOME) THEN
  ASM_REWRITE_TAC[e_recRaw;toConstantVal;cv_lparams;EQ_LEVEL_SUBST_U1U]);;
let EQ_REDUCT_GRADED_VALUE = prove
 (`!S env cval phi rho u v A x m r y h. SetTheory S /\ EnvModel_pred S env cval /\ EqInterpretation S env cval /\
   GradedDenoted S cval env(mkAppN(EConst eqRecName[v;u])[A;x;m;r;y;h])phi rho /\
   ~(interp S cval env(mkAppN(EConst eqRecName[v;u])[A;x;m;r;y;h])phi rho=st_pt S) ==>
   GradedDenoted S cval env(mkAppN(instL[u1ParamName;uParamName][v;u]source_eqRhs)[A;x;m;r])phi rho /\
   interp S cval env(mkAppN(EConst eqRecName[v;u])[A;x;m;r;y;h])phi rho=
   interp S cval env(mkAppN(instL[u1ParamName;uParamName][v;u]source_eqRhs)[A;x;m;r])phi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  quot_use (ISPECL[`[A:kexpr;x;m;r;y;h]`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `phi:kname->num`;`rho:num->V`;`EConst eqRecName[v;u]`]GRADED_SPINE_INV)
    [ALL;MAP;EQ_REC_HEAD_INTERP] THEN
  SUBGOAL_THEN `~(spine_apps S(c_eqRecV(st_core S)(Level_eval phi u)(Level_eval phi v))
    [interp S cval env A phi rho;interp S cval env x phi rho;interp S cval env m phi rho;
     interp S cval env r phi rho;interp S cval env y phi rho;interp S cval env h phi rho]=st_pt S)` ASSUME_TAC THENL
   [UNDISCH_TAC `~(interp S cval env(mkAppN(EConst eqRecName[v;u])[A;x;m;r;y;h])phi rho=st_pt S)` THEN
    ASM_SIMP_TAC[SPINE_INTERP_APPS;EQ_REC_HEAD_INTERP;MAP];ALL_TAC] THEN
  quot_use (ISPECL[`S:st_ops`;`Level_eval phi u`;`Level_eval phi v`;
    `interp S cval env A phi rho`;`interp S cval env x phi rho`;`interp S cval env m phi rho`;
    `interp S cval env r phi rho`;`interp S cval env y phi rho`;`interp S cval env h phi rho`]EQ_REC_SPINE_DOMAINS) [] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[EQ_INTERPRETATION]) THEN CONJ_TAC THENL
   [quot_use (ISPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;
      `Level_substFn phi[u1ParamName;uParamName][v;u]`;`rho:num->V`]EQ_RULE_RHS_GRADED_TYPED) [] THEN
    MATCH_MP_TAC GRADED_SPINE_OF_SLOTS THEN
    ASM_SIMP_TAC[ALL;MAP;GRADED_INSTL;INTERP_INSTL;EQ_RULE_RHS_INTERP;EQ_LEVEL_SUBST_U1U] THEN
    MATCH_MP_TAC EQ_RULE_TOWER_SLOTS THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[SPINE_INTERP_APPS;MAP;INTERP_INSTL;EQ_RULE_RHS_INTERP;EQ_LEVEL_SUBST_U1U;
      EQ_REC_HEAD_INTERP;EQ_INTERPRETATION;EQ_REC_VALUE_APP;EQ_RULE_TOWER_APP]]);;
let eq_iota_reduction_theorems = [
 "EQ_INSTALLED_INTERPRETATION",EQ_INSTALLED_INTERPRETATION;
 "EQ_INTERPRETATION_EXTEND",EQ_INTERPRETATION_EXTEND;
 "EQ_LEVEL_SUBST_U1U",EQ_LEVEL_SUBST_U1U;
 "EQ_REC_HEAD_INTERP",EQ_REC_HEAD_INTERP;
 "EQ_REDUCT_GRADED_VALUE",EQ_REDUCT_GRADED_VALUE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[EQ IOTA REDUCTION VERIFIED] %s\n%!" name)eq_iota_reduction_theorems;;
