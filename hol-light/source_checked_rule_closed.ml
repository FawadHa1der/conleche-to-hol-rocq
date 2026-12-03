(* The executed rule checks retain declared universe coverage as well as
   free/bound-variable closure for every final stored RHS. *)
open Con_leche;;
open Source_checked_rule_position;;
open Source_stored_rule_origins;;
let SOURCE_CHECKED_RULE_CLOSED = prove
 (`!r envT envR cv n gen out. source_classRuleOk r envT envR cv n gen=INR out ==>
   source_closedWithParams(cv_lparams cv)out`,
  REWRITE_TAC[SOURCE_CLASS_RULE_RUN;SOURCE_CLOSED_WITH_PARAMS;SOURCE_HAS_FVAR] THEN MESON_TAC[]);;
let SOURCE_CHECKED_RULES_CLOSED = prove
 (`!xs r envT envR g recOf cv c out. source_classRulesOk r envT envR g recOf cv c xs=INR out ==>
   ALL(source_closedWithParams(cv_lparams cv))out`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASS_RULES_OK;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN
  ASM_REWRITE_TAC[ALL] THEN ASM_MESON_TAC[SOURCE_CHECKED_RULE_CLOSED]);;
let SOURCE_STORED_RULE_CLOSED = prove
 (`!r envT envR g recOf gens classes rows i q find rp rl.
   source_classRecsRulesOk r envT envR g recOf gens classes=INR rows /\ source_nthOption rows i=SOME q /\
   MEM rl(source_tgtStoredRules find(FST q)rp(FST(SND q))(SND(SND q))) ==>
   source_closedWithParams(cv_lparams(FST q))(rr_rhs rl)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`gens:constant_val list`;`classes:num list`;`r:source_calls`;`envT:kenv`;`envR:kenv`;
    `g:source_class_gen`;`recOf:num->kname option`;`rows:(constant_val#source_target_major#kexpr list)list`;
    `i:num`;`q:constant_val#source_target_major#kexpr list`]SOURCE_CLASS_RECS_RULES_EXECUTION_INDEX) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ALL(source_closedWithParams(cv_lparams(FST(q:constant_val#source_target_major#kexpr list))))(SND(SND q))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CHECKED_RULES_CLOSED THEN
    MAP_EVERY EXISTS_TAC[`source_getDefault(source_genCtors g)c []`;`r:source_calls`;`envT:kenv`;`envR:kenv`;
      `g:source_class_gen`;`recOf:num->kname option`;`c:num`] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL[`find:kname->constant_info option`;`FST(q:constant_val#source_target_major#kexpr list)`;`rp:num`;
    `FST(SND(q:constant_val#source_target_major#kexpr list))`;`SND(SND(q:constant_val#source_target_major#kexpr list))`;`rl:rec_rule`]
    SOURCE_STORED_RULES_MEMBER) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `ca:constant_val#num`(X_CHOOSE_THEN `rhs:kexpr` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `rr_rhs rl=rhs` SUBST1_TAC THENL [ASM_REWRITE_TAC[rr_rhs];ALL_TAC] THEN
  MATCH_MP_TAC(SPEC `rhs:kexpr`(REWRITE_RULE[GSYM ALL_MEM](ASSUME
    `ALL(source_closedWithParams(cv_lparams(FST(q:constant_val#source_target_major#kexpr list))))(SND(SND q))`))) THEN
  UNDISCH_TAC `source_nthOption(SND(SND(q:constant_val#source_target_major#kexpr list)))j=SOME rhs` THEN
  REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN MESON_TAC[MEM_EL]);;
let source_checked_rule_closed_theorems=["SOURCE_CHECKED_RULE_CLOSED",SOURCE_CHECKED_RULE_CLOSED;
 "SOURCE_CHECKED_RULES_CLOSED",SOURCE_CHECKED_RULES_CLOSED;"SOURCE_STORED_RULE_CLOSED",SOURCE_STORED_RULE_CLOSED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CHECKED RULE CLOSED VERIFIED] %s\n%!" name)source_checked_rule_closed_theorems;;
