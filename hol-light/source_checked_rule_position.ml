(* Retain the actual rule-list execution at the same stored row position. *)
open Con_leche;;
open Source_rec_indices;;
let SOURCE_CLASS_RECS_RULES_EXECUTION_INDEX = prove
 (`!cvs cs r envT envR g recOf out j q. source_classRecsRulesOk r envT envR g recOf cvs cs=INR out /\
   source_nthOption out j=SOME q ==> ?c.
   source_nthOption cvs j=SOME(FST q) /\ source_nthOption cs j=SOME c /\
   FST(SND q)=source_getDefault(source_genClasses g)c source_defaultMajor /\
   source_classRulesOk r envT envR g recOf(FST q)c(source_getDefault(source_genCtors g)c [])=INR(SND(SND q))`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CLASS_RECS_RULES_OK;injectivity "sum"] THEN REPEAT STRIP_TAC THEN
    ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;LENGTH;LT];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `cs:num list`(cases "list")) THENL
   [REWRITE_TAC[SOURCE_CLASS_RECS_RULES_OK;injectivity "sum"] THEN REPEAT STRIP_TAC THEN
    ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;LENGTH;LT];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CLASS_RECS_RULES_OK;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th->let a,b=dest_eq(concl th) in if b=`out:(constant_val#source_target_major#kexpr list)list`
   then SUBST_ALL_TAC(SYM th) else failwith "output list") THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC)(SPEC `j:num` num_CASES) THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_NTH_OPTION_CONS;injectivity "option"]) THEN
    UNDISCH_TAC `(h:constant_val,source_getDefault(source_genClasses g)a0 source_defaultMajor,x:kexpr list)=q` THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN EXISTS_TAC `a0:num` THEN
    ASM_REWRITE_TAC[SOURCE_NTH_OPTION_CONS;FST;SND];
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_NTH_OPTION_CONS]) THEN REWRITE_TAC[SOURCE_NTH_OPTION_CONS] THEN
    FIRST_X_ASSUM(fun th->MATCH_MP_TAC(SPECL[`a1:num list`;`r:source_calls`;`envT:kenv`;`envR:kenv`;
      `g:source_class_gen`;`recOf:num->kname option`;`x':(constant_val#source_target_major#kexpr list)list`;
      `n:num`;`q:constant_val#source_target_major#kexpr list`]th)) THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;
let source_checked_rule_position_theorems=["SOURCE_CLASS_RECS_RULES_EXECUTION_INDEX",SOURCE_CLASS_RECS_RULES_EXECUTION_INDEX];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CHECKED RULE POSITION VERIFIED] %s\n%!" name)source_checked_rule_position_theorems;;
