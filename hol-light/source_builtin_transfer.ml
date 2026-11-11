(* Primitive recursor interpretations survive fresh ordinary declarations. *)
open Con_leche;;
open Source_nat_growth;;
open Source_builtin_recursors;;
let SOURCE_QUOT_INTERPRETATION_EXTEND = prove
 (`!S env cval ci value. QuotInterpretation S env cval /\ Env_find env(ci_name ci)=NONE ==>
   QuotInterpretation S(MK_env(CONS ci(env_consts env))(env_tables env))(extend_cval(ci_name ci)value cval)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[QUOT_INTERPRETATION] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(quotName=ci_name ci) /\ ~(quotMkName=ci_name ci) /\ ~(quotLiftName=ci_name ci) /\
   ~(quotIndName=ci_name ci) /\ ~(quotSoundName=ci_name ci)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ENV_FIND_NONE_NE];
    ASM_SIMP_TAC[extend_cval] THEN REWRITE_TAC[ENV_FIND;env_consts;find_const] THEN
    ASM_REWRITE_TAC[EQ_SYM_EQ;GSYM ENV_FIND]]);;
let SOURCE_BUILTIN_RECURSORS_NONREC = prove
 (`!S cval env ci value. source_builtinRecursors S cval env /\ Env_find env(ci_name ci)=NONE /\
   (!cv mi rp rules. ~(ci=CIRec cv mi rp rules)) ==>
   source_builtinRecursors S(extend_cval(ci_name ci)value cval)(MK_env(CONS ci(env_consts env))(env_tables env))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_BUILTIN_RECURSORS] THEN
  MAP_EVERY X_GEN_TAC[`c:kname`;`cv:constant_val`;`mi:num`;`rp:num`;`rules:rec_rule list`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `Env_find env c=SOME(CIRec cv mi rp rules)` ASSUME_TAC THENL
   [UNDISCH_TAC `Env_find(MK_env(CONS ci(env_consts env))(env_tables env))c=SOME(CIRec cv mi rp rules)` THEN
    REWRITE_TAC[ENV_FIND;env_consts;find_const] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "option"] THEN
    ASM_MESON_TAC[ENV_FIND];ALL_TAC] THEN
  UNDISCH_TAC `source_builtinRecursors S cval env` THEN REWRITE_TAC[SOURCE_BUILTIN_RECURSORS] THEN
  DISCH_THEN(MP_TAC o SPECL[`c:kname`;`cv:constant_val`;`mi:num`;`rp:num`;`rules:rec_rule list`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[NAT_INTERPRETATION_EXTEND;EQ_INTERPRETATION_EXTEND;
   SOURCE_QUOT_INTERPRETATION_EXTEND;SOURCE_LOOKUP_GROWTH;SOURCE_LOOKUP_GROWTH_FRESH]);;
let SOURCE_BUILTIN_RECURSORS_ORDINARY = prove
 (`!S cval env cv value hint w. source_builtinRecursors S cval env /\ Env_find env(cv_name cv)=NONE ==>
   source_builtinRecursors S(extend_cval(cv_name cv)w cval)(MK_env(CONS(CIAxiom cv)(env_consts env))(env_tables env)) /\
   source_builtinRecursors S(extend_cval(cv_name cv)w cval)(MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env)) /\
   source_builtinRecursors S(extend_cval(cv_name cv)w cval)(MK_env(CONS(CIThm cv)(env_consts env))(env_tables env))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIAxiom cv`;`w:(kname->num)->V`]SOURCE_BUILTIN_RECURSORS_NONREC);
    MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIDefn cv value hint`;`w:(kname->num)->V`]SOURCE_BUILTIN_RECURSORS_NONREC);
    MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIThm cv`;`w:(kname->num)->V`]SOURCE_BUILTIN_RECURSORS_NONREC)] THEN
  ASM_REWRITE_TAC[ci_name;toConstantVal;distinctness "constant_info"]);;
let source_builtin_transfer_theorems = [
 "SOURCE_QUOT_INTERPRETATION_EXTEND",SOURCE_QUOT_INTERPRETATION_EXTEND;
 "SOURCE_BUILTIN_RECURSORS_NONREC",SOURCE_BUILTIN_RECURSORS_NONREC;
 "SOURCE_BUILTIN_RECURSORS_ORDINARY",SOURCE_BUILTIN_RECURSORS_ORDINARY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BUILTIN TRANSFER VERIFIED] %s\n%!" name)source_builtin_transfer_theorems;;
