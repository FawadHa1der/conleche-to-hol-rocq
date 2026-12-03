(* Actual stored-rule selection preserves the checked RHS grading, and
   the returned runtime application is graded at its fitted argument slots. *)
open Con_leche;;
open Source_checked_rule_closed;;
open Source_closed_rule_grading;;
let SOURCE_STORED_RHS_PROPERTY = prove
 (`!find cv rp m rhss rl P.
   MEM rl(source_tgtStoredRules find cv rp m rhss) /\ ALL P rhss ==> P(rr_rhs rl)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`find:kname->constant_info option`;`cv:constant_val`;`rp:num`;`m:source_target_major`;
    `rhss:kexpr list`;`rl:rec_rule`]SOURCE_STORED_RULES_MEMBER) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `ca:constant_val#num`(X_CHOOSE_THEN `rhs:kexpr` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `rr_rhs rl=rhs` SUBST1_TAC THENL [ASM_REWRITE_TAC[rr_rhs];ALL_TAC] THEN
  MATCH_MP_TAC(SPEC `rhs:kexpr`(REWRITE_RULE[GSYM ALL_MEM](ASSUME `ALL(P:kexpr->bool)rhss`))) THEN
  UNDISCH_TAC `source_nthOption(rhss:kexpr list)j=SOME rhs` THEN
  REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN MESON_TAC[MEM_EL]);;
let SOURCE_STORED_RULE_RESULT_GRADED = prove
 (`!S cval env phi rho r envT envR g recOf gens classes rows i q find rp rl us d args prepared result.
   source_classRecsRulesOk r envT envR g recOf gens classes=INR rows /\ source_nthOption rows i=SOME q /\
   MEM rl(source_tgtStoredRules find(FST q)rp(FST(SND q))(SND(SND q))) /\
   LENGTH us=LENGTH(cv_lparams(FST q)) /\
   ALL(\row. ALL(\rhs. !base. GradedDenoted S cval env rhs(Level_substFn phi(cv_lparams(FST q))us)base)
      (SND(SND row)))rows /\
   ALL(\a. GradedDenoted S cval env(source_readAt d a)phi rho)
     (APPEND(rule_take rp args)(rule_drop(rr_ctorParams rl)(getAppArgs prepared))) /\
   spine_slots S(interp S cval env(source_readAt 0(rr_rhs rl))(Level_substFn phi(cv_lparams(FST q))us)(\i. st_empty S))
    (MAP(\a. interp S cval env(source_readAt d a)phi rho)
     (APPEND(rule_take rp args)(rule_drop(rr_ctorParams rl)(getAppArgs prepared)))) /\
   result=mkAppN(source_instantiateLevels(cv_lparams(FST q))us(rr_rhs rl))
     (APPEND(rule_take rp args)(rule_drop(rr_ctorParams rl)(getAppArgs prepared))) ==>
   GradedDenoted S cval env(source_readAt d result)phi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_closedWithParams(cv_lparams(FST(q:constant_val#source_target_major#kexpr list)))(rr_rhs rl)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_STORED_RULE_CLOSED THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`envT:kenv`;`envR:kenv`;`g:source_class_gen`;`recOf:num->kname option`;
      `gens:constant_val list`;`classes:num list`;`rows:(constant_val#source_target_major#kexpr list)list`;
      `i:num`;`find:kname->constant_info option`;`rp:num`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `MEM(q:constant_val#source_target_major#kexpr list)rows` ASSUME_TAC THENL
   [UNDISCH_TAC `source_nthOption rows i=SOME(q:constant_val#source_target_major#kexpr list)` THEN
    REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN MESON_TAC[MEM_EL];ALL_TAC] THEN
  SUBGOAL_THEN `!base. GradedDenoted S cval env(rr_rhs rl)(Level_substFn phi(cv_lparams(FST(q:constant_val#source_target_major#kexpr list)))us)base`
    ASSUME_TAC THENL
   [MP_TAC(SPECL[`find:kname->constant_info option`;`FST(q:constant_val#source_target_major#kexpr list)`;
      `rp:num`;`FST(SND(q:constant_val#source_target_major#kexpr list))`;`SND(SND(q:constant_val#source_target_major#kexpr list))`;
      `rl:rec_rule`;`\rhs. !base. GradedDenoted S cval env rhs(Level_substFn phi(cv_lparams(FST(q:constant_val#source_target_major#kexpr list)))us)base`]
      SOURCE_STORED_RHS_PROPERTY) THEN BETA_TAC THEN ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ASM_MESON_TAC[ALL_MEM]];
      DISCH_THEN MATCH_ACCEPT_TAC];ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt 0(rr_rhs rl)=rr_rhs rl` ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[SOURCE_CLOSED_WITH_PARAMS](ASSUME
      `source_closedWithParams(cv_lparams(FST(q:constant_val#source_target_major#kexpr list)))(rr_rhs rl)`)) THEN
    STRIP_TAC THEN ASM_SIMP_TAC[SOURCE_READ_AT;SOURCE_CLOSE_NO_FVARS];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_CLOSED_RULE_GRADED_APPLICATION THEN
  ASM_REWRITE_TAC[]);;
let source_stored_rule_result_grading_theorems=["SOURCE_STORED_RHS_PROPERTY",SOURCE_STORED_RHS_PROPERTY;
 "SOURCE_STORED_RULE_RESULT_GRADED",SOURCE_STORED_RULE_RESULT_GRADED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED RULE RESULT GRADING VERIFIED] %s\n%!" name)source_stored_rule_result_grading_theorems;;
