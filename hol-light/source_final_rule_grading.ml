(* Grading checked in the actual temporary store survives installing its rules. *)
open Con_leche;;
open Source_rec_store_view;;
open Source_checked_rules_grading;;
let SOURCE_RULE_ROWS_VIEW_GRADED = prove
 (`!S cval env env' phi rows. source_readingView env env' /\
   ALL(\row. ALL(\rhs. !rho. GradedDenoted S cval env rhs phi rho)(SND(SND row)))
     (rows:(constant_val#source_target_major#kexpr list)list) ==>
   ALL(\row. ALL(\rhs. !rho. GradedDenoted S cval env' rhs phi rho)(SND(SND row)))rows`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `row:constant_val#source_target_major#kexpr list` THEN
  DISCH_TAC THEN X_GEN_TAC `rhs:kexpr` THEN DISCH_TAC THEN X_GEN_TAC `rho:num->V` THEN
  SUBGOAL_THEN `GradedDenoted S cval env rhs phi rho` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
  MP_TAC(SPECL[`rhs:kexpr`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`env':kenv`;
    `phi:kname->num`;`rho:num->V`]SOURCE_READING_VIEW_GRADED) THEN ASM_REWRITE_TAC[]);;
let SOURCE_RECS_RULES_FINAL_GRADED = prove
 (`!S cval envT envR phi r g recOf gens classes rows ms p find.
   source_callsSound S cval envR phi r /\ envR=source_classFeR p ms gens classes envT /\
   LENGTH(gens:constant_val list)=LENGTH(classes:num list) /\
   source_classRecsRulesOk r envT envR g recOf gens classes=INR rows ==>
   ALL(\row. ALL(\rhs. !rho. GradedDenoted S cval(source_consBlockRecsT find p 0 rows envT)rhs phi rho)
     (SND(SND row)))rows`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_RULE_ROWS_VIEW_GRADED THEN
  EXISTS_TAC `envR:kenv` THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_CLASS_FER_FINAL_VIEW THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_RECS_RULES_FULL_DECLARATIONS THEN
    MAP_EVERY EXISTS_TAC[`classes:num list`;`r:source_calls`;`envT:kenv`;`envR:kenv`;`g:source_class_gen`;`recOf:num->kname option`] THEN
    ASM_REWRITE_TAC[];
    MP_TAC(SPECL[`gens:constant_val list`;`classes:num list`;`S:st_ops`;`cval:kname->(kname->num)->V`;
      `envT:kenv`;`envR:kenv`;`phi:kname->num`;`r:source_calls`;`g:source_class_gen`;`recOf:num->kname option`;
      `rows:(constant_val#source_target_major#kexpr list)list`]SOURCE_CLASS_RECS_RULES_GRADED) THEN ASM_REWRITE_TAC[]]);;
let source_final_rule_grading_theorems=[
 "SOURCE_RULE_ROWS_VIEW_GRADED",SOURCE_RULE_ROWS_VIEW_GRADED;
 "SOURCE_RECS_RULES_FINAL_GRADED",SOURCE_RECS_RULES_FINAL_GRADED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FINAL RULE GRADING VERIFIED] %s\n%!" name)source_final_rule_grading_theorems;;
