(* The original checked application supplies the actual major's context;
   executed case-3 certificates grade the prepared argument spine even
   when the original major denotes the proof point. *)
open Con_leche;;
open Source_fired_argument_grading;;
open Source_runtime_major_value;;
let SOURCE_IOTA_CASE3_CONTEXT = prove
 (`!S cval env phi rho d Gamma r mode rcv mI rp rl cv rus us e prepared cn.
   source_callsSound S cval env phi r /\ GSat S cval env Gamma phi rho /\
   source_iotaGood S cval env phi d Gamma rho e /\ GradedDenoted S cval env(source_readAt d e)phi rho /\
   LENGTH(getAppArgs e)=mI+1 /\
   source_redClaim S cval env phi d(source_nth mI(getAppArgs e))prepared /\
   getAppFn prepared=EConst cn us /\ source_verifiedChecks mode /\
   source_iotaCase3 env rl cv(FST(source_recFireComparands rl(cv_lparams rcv)rus(cv_lparams cv)(getAppArgs e)rp)) /\
   source_fireCheck mode r env d rcv mI rp rl cv rus us(getAppArgs e)(getAppArgs prepared)=INR T ==>
   ALL(source_compareReady S cval env phi d Gamma rho)(getAppArgs e) /\
   source_compareReady S cval env phi d Gamma rho(source_nth mI(getAppArgs e)) /\
   ALL(source_compareReady S cval env phi d Gamma rho)(getAppArgs prepared) /\
   interp S cval env(source_readAt d prepared)phi rho=
    spine_apps S(interp S cval env(EConst cn us)phi rho)
      (MAP(\a. interp S cval env(source_readAt d a)phi rho)(getAppArgs prepared))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_compareReady S cval env phi d Gamma rho)(getAppArgs e)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_COMPARE_ARGS THEN ASM_REWRITE_TAC[SOURCE_COMPARE_READY] THEN
    ASM_MESON_TAC[SOURCE_IOTA_GOOD];ALL_TAC] THEN
  SUBGOAL_THEN `mI<LENGTH(getAppArgs e)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM ADD1;LT];ALL_TAC] THEN
  SUBGOAL_THEN `source_compareReady S cval env phi d Gamma rho(source_nth mI(getAppArgs e))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SOURCE_NTH_IN_RANGE_EL] THEN ASM_MESON_TAC[ALL_EL];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_compareReady S cval env phi d Gamma rho)(getAppArgs prepared)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_PREPARED_CASE3_ARGUMENT_READY THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`mode:source_mode`;`rcv:constant_val`;`mI:num`;`rp:num`;`rl:rec_rule`;
      `cv:constant_val`;`rus:klevel list`;`us:klevel list`;`getAppArgs e`;`source_nth mI(getAppArgs e)`] THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `source_compareReady S cval env phi d Gamma rho(source_nth mI(getAppArgs e))` THEN
    REWRITE_TAC[SOURCE_COMPARE_READY;SOURCE_IOTA_GOOD] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RATOR_CONV o RAND_CONV o RAND_CONV)[GSYM MKAPPN_GETAPP] THEN
  ASM_REWRITE_TAC[SOURCE_READ_MKAPPN;SOURCE_READ_AT;SOURCE_CLOSEN;SPINE_INTERP_APPS;GSYM MAP_o;o_DEF]);;
let source_iota_case3_context_theorems=["SOURCE_IOTA_CASE3_CONTEXT",SOURCE_IOTA_CASE3_CONTEXT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE IOTA CASE3 CONTEXT VERIFIED] %s\n%!" name)source_iota_case3_context_theorems;;
