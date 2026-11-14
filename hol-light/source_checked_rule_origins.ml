(* Each accepted RHS is exactly the generated source term, retained in the
   same constructor order through the two source rule-checking loops. *)
open Con_leche;;
open Source_rec_rulecheck;;
open Source_minor_selection;;
let SOURCE_CHECKED_RULES_RELATION = prove
 (`!xs r envT envR g recOf cv c out.
   source_classRulesOk r envT envR g recOf cv c xs=INR out ==>
   ALL(\q. source_classGenRule g recOf(MAP LParam(cv_lparams cv))c(FST q)=SOME(SND q) /\
    source_classRuleOk r envT envR cv(source_genNumParams g+LENGTH(source_genSlots g)+source_ctorNumFields(FST q))(SND q)=INR(SND q))
    (source_zip xs out)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CLASS_RULES_OK;injectivity "sum"] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_ZIP;ALL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLASS_RULES_OK;SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;injectivity "sum"] THEN
  DISCH_THEN(X_CHOOSE_THEN `gen:kexpr`(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `rule:kexpr`(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `rs:kexpr list` STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN `(rule:kexpr)=gen` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[SOURCE_CLASS_RULE_RUN];ALL_TAC] THEN
  SUBST_ALL_TAC(SYM(ASSUME `CONS(gen:kexpr)rs=out`)) THEN
  ASM_REWRITE_TAC[SOURCE_ZIP;ALL;FST;SND] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;
let SOURCE_CHECKED_RULES_AT = prove
 (`!xs r envT envR g recOf cv c out j x rhs.
   source_classRulesOk r envT envR g recOf cv c xs=INR out /\
   source_nthOption xs j=SOME x /\ source_nthOption out j=SOME rhs ==>
   source_classGenRule g recOf(MAP LParam(cv_lparams cv))c x=SOME rhs /\
   source_classRuleOk r envT envR cv(source_genNumParams g+LENGTH(source_genSlots g)+source_ctorNumFields x)rhs=INR rhs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`xs:source_class_ctor list`;`r:source_calls`;`envT:kenv`;`envR:kenv`;`g:source_class_gen`;
    `recOf:num->kname option`;`cv:constant_val`;`c:num`;`out:kexpr list`]SOURCE_CHECKED_RULES_RELATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `MEM(x:source_class_ctor,rhs:kexpr)(source_zip xs out)` ASSUME_TAC THENL
   [SUBGOAL_THEN `source_nthOption(source_zip xs out)j=SOME(x:source_class_ctor,rhs:kexpr)` MP_TAC THENL
     [ASM_REWRITE_TAC[SOURCE_NTH_ZIP_IFF];REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN MESON_TAC[MEM_EL]];ALL_TAC] THEN
  MP_TAC(SPEC `(x:source_class_ctor,rhs:kexpr)`(REWRITE_RULE[GSYM ALL_MEM](ASSUME
   `ALL(\q. source_classGenRule g recOf(MAP LParam(cv_lparams cv))c(FST q)=SOME(SND q) /\
    source_classRuleOk r envT envR cv(source_genNumParams g+LENGTH(source_genSlots g)+source_ctorNumFields(FST q))(SND q)=INR(SND q))
    (source_zip xs out)`))) THEN ASM_REWRITE_TAC[FST;SND]);;
let SOURCE_CHECKED_REC_RULE_ROW = prove
 (`!cvs cs r envT envR g recOf out cv m rhss.
   source_classRecsRulesOk r envT envR g recOf cvs cs=INR out /\ MEM(cv,m,rhss)out ==>
   ?c. MEM c cs /\ m=source_getDefault(source_genClasses g)c source_defaultMajor /\
    source_classRulesOk r envT envR g recOf cv c(source_getDefault(source_genCtors g)c [])=INR rhss`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CLASS_RECS_RULES_OK;injectivity "sum"] THEN MESON_TAC[MEM];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `cs:num list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_CLASS_RECS_RULES_OK;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[MEM];ALL_TAC] THEN
  SUBST_ALL_TAC(SYM(ASSUME `CONS(h:constant_val,source_getDefault(source_genClasses g)a0 source_defaultMajor,x:kexpr list)x'=out`)) THEN
  UNDISCH_TAC `MEM(cv:constant_val,m:source_target_major,rhss:kexpr list)
    (CONS(h,source_getDefault(source_genClasses g)a0 source_defaultMajor,x)x')` THEN
  REWRITE_TAC[MEM;PAIR_EQ] THEN DISCH_THEN DISJ_CASES_TAC THENL
   [EXISTS_TAC `a0:num` THEN ASM_MESON_TAC[MEM];
    FIRST_X_ASSUM(MP_TAC o SPECL[`a1:num list`;`r:source_calls`;`envT:kenv`;`envR:kenv`;`g:source_class_gen`;
      `recOf:num->kname option`;`x':(constant_val#source_target_major#kexpr list)list`;`cv:constant_val`;`m:source_target_major`;`rhss:kexpr list`]) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[MEM]]);;
let source_checked_rule_origins_theorems=[
 "SOURCE_CHECKED_RULES_RELATION",SOURCE_CHECKED_RULES_RELATION;
 "SOURCE_CHECKED_RULES_AT",SOURCE_CHECKED_RULES_AT;
 "SOURCE_CHECKED_REC_RULE_ROW",SOURCE_CHECKED_REC_RULE_ROW];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Open theorem in "^name);
 Printf.printf "[SOURCE CHECKED RULE ORIGINS VERIFIED] %s\n%!" name)source_checked_rule_origins_theorems;;
