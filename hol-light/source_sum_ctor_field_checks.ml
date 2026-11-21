(* The actual constructor check supplies the exact opened field-sort run.
   In a zero source universe, large elimination therefore yields the
   proof-or-result-index recovery condition on these same raw fields. *)
open Con_leche;;
open Source_ctor_parameter_fit;;
open Source_field_recovery_checks;;
let SOURCE_SUM_CTOR_FIELD_CHECKS = prove
 (`!r support env t lps np ni s prop large cv nf cvTa checked pvs tail fvs body.
   source_checkSumCtor r support env t lps np ni s prop large cv nf cvTa=INR checked /\
   source_openPisAtFvars np(cv_type cv)0=SOME(pvs,tail) /\
   source_openPisAtFvars nf tail np=SOME(fvs,body) ==>
   source_checkStructFieldSortsI r env prop large s np fvs
    (source_drop np(getAppArgs body))nf=INR(SND checked)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_checkSumCtor r support env t lps np ni s prop large cv nf cvTa=INR checked` THEN
  REWRITE_TAC[SOURCE_CHECK_SUM_CTOR;SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;SOURCE_GUARD_RUN;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x''':kexpr list#kexpr)=(pvs,tail)` SUBST_ALL_TAC THENL
   [MP_TAC(TRANS(SYM(ASSUME `source_openPisAtFvars np(cv_type cv)0=SOME(x''':kexpr list#kexpr)`))
      (ASSUME `source_openPisAtFvars np(cv_type cv)0=SOME(pvs,tail)`)) THEN REWRITE_TAC[injectivity "option"];ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FST;SND]) THEN
  SUBGOAL_THEN `(x'''''':kexpr list#kexpr)=(fvs,body)` SUBST_ALL_TAC THENL
   [MP_TAC(TRANS(SYM(ASSUME `source_openPisAtFvars nf tail np=SOME(x'''''':kexpr list#kexpr)`))
      (ASSUME `source_openPisAtFvars nf tail np=SOME(fvs,body)`)) THEN REWRITE_TAC[injectivity "option"];ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FST;SND]) THEN ASM_REWRITE_TAC[SND] THEN
  REWRITE_TAC[GSYM(ASSUME `(cv:constant_val,x'''''''''':klevel list)=checked`);SND]);;
let SOURCE_SUM_CTOR_FIELD_RECOVERY = prove
 (`!r support env t lps np ni s prop cv nf cvTa checked pvs tail fvs body phi.
   source_checkSumCtor r support env t lps np ni s prop T cv nf cvTa=INR checked /\
   source_openPisAtFvars np(cv_type cv)0=SOME(pvs,tail) /\
   source_openPisAtFvars nf tail np=SOME(fvs,body) /\ Level_eval phi s=0 ==>
   source_fieldRecoveryChecked r env phi np fvs(source_drop np(getAppArgs body))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(fvs:kexpr list)=nf` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_CHECKED_ZERO_FIELD_RECOVERY THEN
  MAP_EVERY EXISTS_TAC[`prop:bool`;`s:klevel`;`SND(checked:constant_val#klevel list)`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_SUM_CTOR_FIELD_CHECKS THEN
  MAP_EVERY EXISTS_TAC[`support:kenv`;`t:kname`;`lps:kname list`;`ni:num`;`cv:constant_val`;
    `cvTa:constant_val`;`pvs:kexpr list`;`tail:kexpr`] THEN ASM_REWRITE_TAC[]);;
let source_sum_ctor_field_checks_theorems=[
 "SOURCE_SUM_CTOR_FIELD_CHECKS",SOURCE_SUM_CTOR_FIELD_CHECKS;
 "SOURCE_SUM_CTOR_FIELD_RECOVERY",SOURCE_SUM_CTOR_FIELD_RECOVERY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SUM CTOR FIELD CHECKS VERIFIED] %s\n%!" name)source_sum_ctor_field_checks_theorems;;
