(* Actual temporary-environment checking types every stored rule body.
   Installing its rules changes only the recursor view; later graded
   extension preserves each body and its value for arbitrary arguments. *)
open Con_leche;;

open Source_final_rule_grading;;
open Recursor_transfer;;
let SOURCE_RETAINED_CHECKED_RULE_GRADING = prove
 (`!S cval envT envR phi r g recOf gens classes rows ms p find next out.
   source_callsSound S cval envR phi r /\ envR=source_classFeR p ms gens classes envT /\
   LENGTH(gens:constant_val list)=LENGTH(classes:num list) /\
   source_classRecsRulesOk r envT envR g recOf gens classes=INR rows /\
   GradedTransfer S cval(source_consBlockRecsT find p 0 rows envT)next out ==>
   ALL(\row. ALL(\rhs. !rho.
     GradedDenoted S cval(source_consBlockRecsT find p 0 rows envT)rhs phi rho /\
     GradedDenoted S next out rhs phi rho /\
     interp S next out rhs phi rho=interp S cval(source_consBlockRecsT find p 0 rows envT)rhs phi rho)
    (SND(SND row)))rows`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_RECS_RULES_FINAL_GRADED)))SOURCE_RECS_RULES_FINAL_GRADED) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN
  X_GEN_TAC `row:constant_val#source_target_major#kexpr list` THEN DISCH_TAC THEN
  X_GEN_TAC `rhs:kexpr` THEN DISCH_TAC THEN X_GEN_TAC `rho:num->V` THEN
  SUBGOAL_THEN `GradedDenoted S cval(source_consBlockRecsT find p 0 rows envT)rhs phi rho` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MATCH_MP_TAC(SPECL[`rhs:kexpr`;`phi:kname->num`;`rho:num->V`]
    (REWRITE_RULE[GradedTransfer](ASSUME
      `GradedTransfer S cval(source_consBlockRecsT find p 0 rows envT)next out`))) THEN
  FIRST_ASSUM ACCEPT_TAC);;
let SOURCE_GRADED_RULE_ROWS_TRANSFER = prove
 (`!S cval env next out rows phi.
   GradedTransfer S cval env next out /\
   ALL(\row. ALL(\rhs. !rho. GradedDenoted S cval env rhs phi rho)(SND(SND row)))
    (rows:(constant_val#source_target_major#kexpr list)list) ==>
   ALL(\row. ALL(\rhs. !rho. GradedDenoted S next out rhs phi rho)(SND(SND row)))rows`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GradedTransfer;GSYM ALL_MEM] THEN MESON_TAC[]);;
let source_retained_checked_rule_grading_theorems=[
 "SOURCE_RETAINED_CHECKED_RULE_GRADING",SOURCE_RETAINED_CHECKED_RULE_GRADING;
 "SOURCE_GRADED_RULE_ROWS_TRANSFER",SOURCE_GRADED_RULE_ROWS_TRANSFER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RETAINED CHECKED RULE GRADING VERIFIED] %s\n%!" name)source_retained_checked_rule_grading_theorems;;
