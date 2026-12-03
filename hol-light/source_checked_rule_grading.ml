(* The actual generated-rule inference supplies closed RHS grading. *)
open Con_leche;;
open Source_rec_rulecheck;;
open Source_declaration_semantics;;
open Source_builtin_state;;
let SOURCE_CHECKED_RULE_GRADED = prove
 (`!S cval envT envR phi r cv n gen out rho.
   source_callsSound S cval envR phi r /\ source_classRuleOk r envT envR cv n gen=INR out ==>
   GradedDenoted S cval envR out phi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`envT:kenv`;`envR:kenv`;`cv:constant_val`;`n:num`;`gen:kexpr`;`out:kexpr`]
    SOURCE_CLASS_RULE_RUN) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_closedWithParams(cv_lparams cv)gen` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_CLOSED_WITH_PARAMS] THEN ASM_MESON_TAC[SOURCE_HAS_FVAR];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`envR:kenv`;`phi:kname->num`;`rho:num->V`;
    `cv_lparams cv`;`gen:kexpr`]SOURCE_DECLARATION_CLOSED_GOOD) THEN
  ASM_REWRITE_TAC[SOURCE_IOTA_GOOD] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fullClaim S cval envR phi 0 gen ty` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SOUND];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`envR:kenv`;`phi:kname->num`;`0`;
    `gen:kexpr`;`ty:kexpr`;`[]:kexpr list`;`rho:num->V`]SOURCE_FULL_AT) THEN
  ASM_REWRITE_TAC[GSat] THEN MESON_TAC[]);;
let SOURCE_BUILTIN_RULE_GRADED = prove
 (`!S cval envT envR phi mode cv n gen out rho.
   SetTheory S /\ source_builtinState S cval envR /\ source_verifiedChecks mode /\
   source_classRuleOk(source_core mode)envT envR cv n gen=INR out ==>
   GradedDenoted S cval envR out phi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_CHECKED_RULE_GRADED THEN
  MAP_EVERY EXISTS_TAC[`envT:kenv`;`source_core mode`;`cv:constant_val`;`n:num`;`gen:kexpr`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_BUILTIN_STATE_CORE]);;
let source_checked_rule_grading_theorems=[
 "SOURCE_CHECKED_RULE_GRADED",SOURCE_CHECKED_RULE_GRADED;
 "SOURCE_BUILTIN_RULE_GRADED",SOURCE_BUILTIN_RULE_GRADED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CHECKED RULE GRADING VERIFIED] %s\n%!" name)source_checked_rule_grading_theorems;;
