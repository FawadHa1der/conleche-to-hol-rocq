(* Executed generated rule loops retain grading for every stored RHS. *)
open Con_leche;;
open Source_checked_rule_grading;;
let SOURCE_CLASS_RULES_GRADED = prove
 (`!xs S cval envT envR phi r g recOf cv c out.
   source_callsSound S cval envR phi r /\ source_classRulesOk r envT envR g recOf cv c xs=INR out ==>
   ALL(\rhs. !rho. GradedDenoted S cval envR rhs phi rho)out`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CLASS_RULES_OK;injectivity "sum"] THEN STRIP_TAC THEN ASM_MESON_TAC[ALL];
    REWRITE_TAC[SOURCE_CLASS_RULES_OK;SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;injectivity "sum"] THEN
    REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[ALL] THEN
    CONJ_TAC THENL [GEN_TAC THEN ASM_MESON_TAC[SOURCE_CHECKED_RULE_GRADED];ASM_MESON_TAC[]]]);;
let SOURCE_CLASS_RECS_RULES_GRADED = prove
 (`!cvs cs S cval envT envR phi r g recOf rows.
   source_callsSound S cval envR phi r /\ source_classRecsRulesOk r envT envR g recOf cvs cs=INR rows ==>
   ALL(\row. ALL(\rhs. !rho. GradedDenoted S cval envR rhs phi rho)(SND(SND row)))rows`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CLASS_RECS_RULES_OK;injectivity "sum"] THEN STRIP_TAC THEN ASM_MESON_TAC[ALL];
    STRUCT_CASES_TAC(ISPEC `cs:num list`(cases "list")) THEN
    REWRITE_TAC[SOURCE_CLASS_RECS_RULES_OK;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
    REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[ALL;SND] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_CLASS_RULES_GRADED];ASM_MESON_TAC[]]]);;
let source_checked_rules_grading_theorems=[
 "SOURCE_CLASS_RULES_GRADED",SOURCE_CLASS_RULES_GRADED;
 "SOURCE_CLASS_RECS_RULES_GRADED",SOURCE_CLASS_RECS_RULES_GRADED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CHECKED RULES GRADING VERIFIED] %s\n%!" name)source_checked_rules_grading_theorems;;
