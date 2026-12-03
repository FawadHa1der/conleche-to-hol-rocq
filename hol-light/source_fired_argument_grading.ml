(* Case-3 argument grading comes from its executed full certificates,
   including proposition-valued majors where reduction grading is weak. *)
open Con_leche;;
open Source_certified_spine;;
open Source_comparison_values;;
let SOURCE_FIRE_CASE3_ARGUMENT_READY = prove
 (`!S cval env phi rho d Gamma r mode rcv mI rp rl cv rus us args margs.
   source_callsSound S cval env phi r /\ GSat S cval env Gamma phi rho /\
   ALL(source_iotaGood S cval env phi d Gamma rho)margs /\ source_verifiedChecks mode /\
   source_iotaCase3 env rl cv(FST(source_recFireComparands rl(cv_lparams rcv)rus(cv_lparams cv)args rp)) /\
   source_fireCheck mode r env d rcv mI rp rl cv rus us args margs=INR T ==>
   ALL(source_compareReady S cval env phi d Gamma rho)margs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_iotaCertsFull margs r env d(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=INR T`
    ASSUME_TAC THENL
   [MP_TAC(SPECL[`mode:source_mode`;`r:source_calls`;`env:kenv`;`d:num`;`rcv:constant_val`;`mI:num`;`rp:num`;
      `rl:rec_rule`;`cv:constant_val`;`rus:klevel list`;`us:klevel list`;`args:kexpr list`;`margs:kexpr list`;
      `source_recFireComparands rl(cv_lparams rcv)rus(cv_lparams cv)args rp`]SOURCE_FIRE_CHECK_CASE3_SUCCESS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];MESON_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\a. GradedDenoted S cval env(source_readAt d a)phi rho)margs` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_IOTA_CERTS_GRADE THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`source_instantiateLevels(cv_lparams cv)us(cv_type cv)`;`Gamma:kexpr list`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_CALLS_SOUND];
      ASM_MESON_TAC[ALL_MEM;SOURCE_IOTA_GOOD];
      ASM_MESON_TAC[ALL_MEM;SOURCE_IOTA_GOOD];
      ASM_MESON_TAC[ALL_MEM;SOURCE_IOTA_GOOD]];ALL_TAC] THEN
  REWRITE_TAC[GSYM ALL_MEM;SOURCE_COMPARE_READY] THEN ASM_MESON_TAC[ALL_MEM;SOURCE_IOTA_GOOD]);;
let SOURCE_PREPARED_CASE3_ARGUMENT_READY = prove
 (`!S cval env phi rho d Gamma r mode rcv mI rp rl cv rus us args major prepared.
   source_callsSound S cval env phi r /\ GSat S cval env Gamma phi rho /\
   source_iotaGood S cval env phi d Gamma rho major /\ source_redClaim S cval env phi d major prepared /\
   source_verifiedChecks mode /\
   source_iotaCase3 env rl cv(FST(source_recFireComparands rl(cv_lparams rcv)rus(cv_lparams cv)args rp)) /\
   source_fireCheck mode r env d rcv mI rp rl cv rus us args(getAppArgs prepared)=INR T ==>
   ALL(source_compareReady S cval env phi d Gamma rho)(getAppArgs prepared)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_FIRE_CASE3_ARGUMENT_READY THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`mode:source_mode`;`rcv:constant_val`;`mI:num`;`rp:num`;`rl:rec_rule`;
    `cv:constant_val`;`rus:klevel list`;`us:klevel list`;`args:kexpr list`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `source_iotaGood S cval env phi d Gamma rho prepared` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_IOTA_GOOD_RED THEN EXISTS_TAC `major:kexpr` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`getAppArgs prepared`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `d:num`;`Gamma:kexpr list`;`rho:num->V`;`getAppFn prepared`]SOURCE_QUOT_GOOD_SPINE) THEN
  ASM_REWRITE_TAC[MKAPPN_GETAPP] THEN MESON_TAC[]);;
let source_fired_argument_grading_theorems=["SOURCE_FIRE_CASE3_ARGUMENT_READY",SOURCE_FIRE_CASE3_ARGUMENT_READY;
 "SOURCE_PREPARED_CASE3_ARGUMENT_READY",SOURCE_PREPARED_CASE3_ARGUMENT_READY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FIRED ARGUMENT GRADING VERIFIED] %s\n%!" name)source_fired_argument_grading_theorems;;
