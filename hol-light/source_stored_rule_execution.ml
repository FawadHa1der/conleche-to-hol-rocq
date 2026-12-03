(* A selected final rule retains its actual generated RHS and exact
   decoded constructor position, without assuming distinct class tags. *)
open Con_leche;;
open Source_checked_rule_position;;
open Source_stored_ordinary_rule;;
open Source_generated_call_callee;;
let SOURCE_STORED_RULE_EXECUTION = prove
 (`!r envT envR g recOf gens rd rows i q p tys find rp rl.
   source_classesCtors r envT p tys rd(source_genClasses g)0(source_genClasses g)=INR(source_genCtors g) /\
   source_classRecsRulesOk r envT envR g recOf gens(source_readClasses rd)=INR rows /\ source_nthOption rows i=SOME q /\
   MEM rl(source_tgtStoredRules find(FST q)rp(FST(SND q))(SND(SND q))) ==>
   ?c j x. source_nthOption(source_readClasses rd)i=SOME c /\ MEM c(source_readClasses rd) /\
    FST(SND q)=source_getDefault(source_genClasses g)c source_defaultMajor /\
    source_nthOption(source_getDefault(source_genCtors g)c [])j=SOME x /\
    source_classGenRule g recOf(MAP LParam(cv_lparams(FST q)))c x=SOME(rr_rhs rl) /\
    rr_ctor rl=cv_name(source_ctorVal x) /\ rr_nfields rl=source_ctorNumFields x /\
    rr_ctorParams rl=source_majorNumParams(FST(SND q)) /\
    source_callClass rd(source_callRecursor rd c)=c /\ source_callCtor g rd(source_callRecursor rd c)j=x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`gens:constant_val list`;`source_readClasses rd`;`r:source_calls`;`envT:kenv`;`envR:kenv`;
    `g:source_class_gen`;`recOf:num->kname option`;`rows:(constant_val#source_target_major#kexpr list)list`;
    `i:num`;`q:constant_val#source_target_major#kexpr list`]SOURCE_CLASS_RECS_RULES_EXECUTION_INDEX) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `MEM c(source_readClasses rd)` ASSUME_TAC THENL
   [UNDISCH_TAC `source_nthOption(source_readClasses rd)i=SOME c` THEN
    REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN MESON_TAC[MEM_EL];ALL_TAC] THEN
  SUBGOAL_THEN `MAP(\x. (source_ctorVal x,source_ctorNumFields x))(source_getDefault(source_genCtors g)c [])=
    source_majorCtors(FST(SND(q:constant_val#source_target_major#kexpr list)))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_GENERATED_CTORS_METADATA THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`envT:kenv`;`p:source_block_shape`;`tys:kexpr list`;`rd:source_class_read`] THEN
    FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`envT:kenv`;`envR:kenv`;`g:source_class_gen`;`recOf:num->kname option`;
    `FST(q:constant_val#source_target_major#kexpr list)`;`c:num`;`FST(SND(q:constant_val#source_target_major#kexpr list))`;
    `rp:num`;`SND(SND(q:constant_val#source_target_major#kexpr list))`;`find:kname->constant_info option`;`rl:rec_rule`]
    SOURCE_GENERATED_STORED_RULE_ORIGIN) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `x:source_class_ctor` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_callClass rd(source_callRecursor rd c)=c` ASSUME_TAC THENL
   [MP_TAC(SPECL[`rd:source_class_read`;`c:num`]SOURCE_CALL_RECURSOR_CLASS) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`c:num`;`j:num`;`x:source_class_ctor`] THEN ASM_REWRITE_TAC[SOURCE_CALL_CTOR] THEN
  MATCH_MP_TAC SOURCE_GET_DEFAULT_NTH THEN FIRST_ASSUM ACCEPT_TAC);;
let source_stored_rule_execution_theorems=["SOURCE_STORED_RULE_EXECUTION",SOURCE_STORED_RULE_EXECUTION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED RULE EXECUTION VERIFIED] %s\n%!" name)source_stored_rule_execution_theorems;;
