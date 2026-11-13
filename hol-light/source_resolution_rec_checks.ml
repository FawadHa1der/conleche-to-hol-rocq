(* Generated recursor types are supported by their actual source checks;
   stored RHS support comes from the real rule guard in the bare overlay. *)
open Con_leche;;
open Source_resolution_constructor_store;;
let SOURCE_CLASS_REC_TYPE_RESOLVED = prove
 (`!r env g k rc cvi c cvg. source_classRecTyOk r env g k rc cvi c=INR cvg ==>
   source_constsResolve env(cv_type cvg)`,
  MESON_TAC[SOURCE_CLASS_REC_TY_GENERATED;SOURCE_CLASS_CONST_ACCEPTANCE;SOURCE_CHECK_CONSTANT_RUN]);;
let SOURCE_CLASS_REC_TYPES_RESOLVED = prove
 (`!rcs r env g k cvs cs gens. source_classRecTysOk r env g k rcs cvs cs=INR gens ==>
   ALL(\cv. source_constsResolve env(cv_type cv))gens`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CLASS_REC_TYS_OK;injectivity "sum"] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[ALL];
    STRUCT_CASES_TAC(ISPEC `cvs:constant_val list`(cases "list")) THEN STRUCT_CASES_TAC(ISPEC `cs:num list`(cases "list")) THEN
    REWRITE_TAC[SOURCE_CLASS_REC_TYS_OK;SOURCE_FAIL;distinctness "sum";SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
    REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[ALL] THEN
    ASM_MESON_TAC[SOURCE_CLASS_REC_TYPE_RESOLVED]]);;
let SOURCE_CLASS_RECS_RULES_TYPES_RESOLVED = prove
 (`!cvs cs r envT envR g recOf out env. ALL(\cv. source_constsResolve env(cv_type cv))cvs /\
   source_classRecsRulesOk r envT envR g recOf cvs cs=INR out ==>
   ALL(\q. source_constsResolve env(cv_type(FST q)))out`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CLASS_RECS_RULES_OK;injectivity "sum";ALL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[ALL];
    STRUCT_CASES_TAC(ISPEC `cs:num list`(cases "list")) THEN
    REWRITE_TAC[SOURCE_CLASS_RECS_RULES_OK;ALL;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
    REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[ALL;FST] THEN ASM_MESON_TAC[]]);;
let SOURCE_GEN_REC_TYPES_RESOLVED = prove
 (`!r env p nested params tbl rd ms cvs block out.
   source_genRecCheck r env p nested params tbl rd ms cvs block=INR out ==>
   ALL(\q. source_constsResolve env(cv_type(FST q)))out`,
  REWRITE_TAC[SOURCE_GEN_REC_CHECK;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS] THEN
  MESON_TAC[SOURCE_CLASS_REC_TYPES_RESOLVED;SOURCE_CLASS_RECS_RULES_TYPES_RESOLVED]);;
let SOURCE_CLASS_RULE_RESOLVED = prove
 (`!r envT envR cv n gen out. source_classRuleOk r envT envR cv n gen=INR out ==> source_constsResolve envR out`,
  REWRITE_TAC[SOURCE_CLASS_RULE_RUN] THEN MESON_TAC[]);;
let SOURCE_CLASS_RULES_RESOLVED = prove
 (`!xs r envT envR g recOf cv c out. source_classRulesOk r envT envR g recOf cv c xs=INR out ==>
   ALL(source_constsResolve envR)out`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASS_RULES_OK;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[ALL] THEN ASM_MESON_TAC[SOURCE_CLASS_RULE_RESOLVED]);;
let SOURCE_CLASS_RECS_RULES_RESOLVED = prove
 (`!cvs cs r envT envR g recOf out. source_classRecsRulesOk r envT envR g recOf cvs cs=INR out ==>
   ALL(\q. ALL(source_constsResolve envR)(SND(SND q)))out`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CLASS_RECS_RULES_OK;injectivity "sum"] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[ALL];
    STRUCT_CASES_TAC(ISPEC `cs:num list`(cases "list")) THEN
    REWRITE_TAC[SOURCE_CLASS_RECS_RULES_OK;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
    REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[ALL;SND] THEN ASM_MESON_TAC[SOURCE_CLASS_RULES_RESOLVED]]);;
let source_resolution_rec_checks_theorems=[
 "SOURCE_CLASS_REC_TYPE_RESOLVED",SOURCE_CLASS_REC_TYPE_RESOLVED;
 "SOURCE_CLASS_REC_TYPES_RESOLVED",SOURCE_CLASS_REC_TYPES_RESOLVED;
 "SOURCE_CLASS_RECS_RULES_TYPES_RESOLVED",SOURCE_CLASS_RECS_RULES_TYPES_RESOLVED;
 "SOURCE_GEN_REC_TYPES_RESOLVED",SOURCE_GEN_REC_TYPES_RESOLVED;
 "SOURCE_CLASS_RULE_RESOLVED",SOURCE_CLASS_RULE_RESOLVED;
 "SOURCE_CLASS_RULES_RESOLVED",SOURCE_CLASS_RULES_RESOLVED;
 "SOURCE_CLASS_RECS_RULES_RESOLVED",SOURCE_CLASS_RECS_RULES_RESOLVED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESOLUTION REC CHECKS VERIFIED] %s\n%!" name)source_resolution_rec_checks_theorems;;
