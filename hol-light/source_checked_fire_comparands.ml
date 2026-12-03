(* Actual declaration checking and runtime argument context construct the
   semantic comparands used by a stored nested rule. *)
open Con_leche;;
open Source_checked_major_level_support;;
open Source_scoped_fire_comparands;;
open Source_inst_spine_context;;
open Source_ready_result_bounds;;
let SOURCE_CHECKED_NESTED_COMPARANDS = prove
 (`!S cval env phi rho d Gamma name cv mI rp rules rl us ctorLps args cr cenv g k rc incoming c m rhss find.
   source_classRecTyOk cr cenv g k rc incoming c=INR cv /\ source_generationReady g /\
   m=source_getDefault(source_genClasses g)c source_defaultMajor /\ rp=LENGTH(source_genPrefix g) /\
   source_majorMember m=NONE /\ MEM rl(source_tgtStoredRules find cv rp m rhss) /\
   source_rulesScoped env /\ Env_find env name=SOME(CIRec cv mI rp rules) /\ MEM rl rules /\
   LENGTH args=mI+1 /\ rp<=LENGTH args /\ LENGTH us=LENGTH(cv_lparams cv) /\ LENGTH Gamma=d /\
   ALL(source_compareReady S cval env phi d Gamma rho)args /\
   ALL(\e. GradedDenoted S cval env(source_readAt rp e)(Level_substFn phi(cv_lparams cv)us)
      (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_take rp args))rho))(source_majorArgs m) ==>
   ALL(source_compareReady S cval env phi d Gamma rho)(SND(source_recFireComparands rl(cv_lparams cv)us ctorLps args rp)) /\
   MAP(\a. interp S cval env(source_readAt d a)phi rho)(SND(source_recFireComparands rl(cv_lparams cv)us ctorLps args rp))=
    MAP(\e. interp S cval env(source_readAt rp e)(Level_substFn phi(cv_lparams cv)us)
      (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_take rp args))rho))(source_majorArgs m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)args /\
    ALL(source_iotaGood S cval env phi d Gamma rho)args /\
    ALL(\a. GradedDenoted S cval env(source_readAt d a)phi rho)args` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ALL(source_compareReady S cval env phi d Gamma rho)args` THEN
    REWRITE_TAC[GSYM ALL_MEM;SOURCE_COMPARE_READY;SOURCE_IOTA_GOOD;SOURCE_FRAME] THEN
    BETA_TAC THEN MESON_TAC[SOURCE_WSCOPED_RANGE];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\e. source_fvarRange e<=rp /\ source_bvarBound e=0 /\
      source_exprParams(cv_lparams cv)(source_readAt 0 e))(source_majorArgs m)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`g:source_class_gen`;`c:num`]SOURCE_READY_CLASS_ARGUMENT_BOUNDS) THEN
    MP_TAC(SPECL[`cr:source_calls`;`cenv:kenv`;`g:source_class_gen`;`k:num`;`rc:source_rec_shape`;
      `incoming:constant_val`;`c:num`;`cv:constant_val`]SOURCE_CHECKED_MAJOR_LEVEL_PARAMS) THEN
    ASM_REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\a. GradedDenoted S cval env(source_readAt d a)phi rho)
    (SND(source_recFireComparands rl(cv_lparams cv)us ctorLps args rp))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_STORED_SCOPED_FIRE_GRADED THEN
    MAP_EVERY EXISTS_TAC[`find:kname->constant_info option`;`m:source_target_major`;`rhss:kexpr list`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_iotaGood S cval env phi d Gamma rho)
    (SND(source_recFireComparands rl(cv_lparams cv)us ctorLps args rp))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_STORED_COMPARANDS_GOOD THEN
    MAP_EVERY EXISTS_TAC[`name:kname`;`mI:num`;`rules:rec_rule list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `ALL(source_iotaGood S cval env phi d Gamma rho)
      (SND(source_recFireComparands rl(cv_lparams cv)us ctorLps args rp))` THEN
    UNDISCH_TAC `ALL(\a. GradedDenoted S cval env(source_readAt d a)phi rho)
      (SND(source_recFireComparands rl(cv_lparams cv)us ctorLps args rp))` THEN
    REWRITE_TAC[GSYM ALL_MEM;SOURCE_IOTA_GOOD;SOURCE_COMPARE_READY] THEN MESON_TAC[];
    MP_TAC(SPECL(fst(strip_forall(concl SOURCE_STORED_SCOPED_FIRE_READING)))SOURCE_STORED_SCOPED_FIRE_READING) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;MESON_TAC[]]]);;
let source_checked_fire_comparands_theorems=["SOURCE_CHECKED_NESTED_COMPARANDS",SOURCE_CHECKED_NESTED_COMPARANDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CHECKED FIRE COMPARANDS VERIFIED] %s\n%!" name)source_checked_fire_comparands_theorems;;
