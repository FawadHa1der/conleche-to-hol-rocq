(* The actual selected stored rule's returned syntax is interpreted at
   its declared universe valuation and the runtime prefix/field values. *)
open Con_leche;;
open Source_checked_rule_closed;;
open Source_closed_rule_application;;
let SOURCE_STORED_RULE_RESULT_VALUE = prove
 (`!S cval env phi rho r envT envR g recOf gens classes rows i q find rp rl us d args prepared result.
   source_classRecsRulesOk r envT envR g recOf gens classes=INR rows /\ source_nthOption rows i=SOME q /\
   MEM rl(source_tgtStoredRules find(FST q)rp(FST(SND q))(SND(SND q))) /\
   LENGTH us=LENGTH(cv_lparams(FST q)) /\
   result=mkAppN(source_instantiateLevels(cv_lparams(FST q))us(rr_rhs rl))
     (APPEND(rule_take rp args)(rule_drop(rr_ctorParams rl)(getAppArgs prepared))) ==>
   interp S cval env(source_readAt d result)phi rho=
   spine_apps S(interp S cval env(source_readAt 0(rr_rhs rl))(Level_substFn phi(cv_lparams(FST q))us)(\i. st_empty S))
    (APPEND(MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_take rp args))
      (MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_drop(rr_ctorParams rl)(getAppArgs prepared))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_closedWithParams(cv_lparams(FST(q:constant_val#source_target_major#kexpr list)))(rr_rhs rl)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_STORED_RULE_CLOSED THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`envT:kenv`;`envR:kenv`;`g:source_class_gen`;`recOf:num->kname option`;
      `gens:constant_val list`;`classes:num list`;`rows:(constant_val#source_target_major#kexpr list)list`;
      `i:num`;`find:kname->constant_info option`;`rp:num`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  UNDISCH_TAC `result=mkAppN(source_instantiateLevels(cv_lparams(FST(q:constant_val#source_target_major#kexpr list)))us(rr_rhs rl))
    (APPEND(rule_take rp args)(rule_drop(rr_ctorParams rl)(getAppArgs prepared)))` THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM MAP_APPEND] THEN
  MATCH_MP_TAC SOURCE_CLOSED_RULE_APPLICATION THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_stored_rule_result_value_theorems=["SOURCE_STORED_RULE_RESULT_VALUE",SOURCE_STORED_RULE_RESULT_VALUE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED RULE RESULT VALUE VERIFIED] %s\n%!" name)source_stored_rule_result_value_theorems;;
