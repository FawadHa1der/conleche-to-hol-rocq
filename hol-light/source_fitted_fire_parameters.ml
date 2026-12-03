(* The actual guarded nested-rule comparison identifies constructor
   parameters with the generated major parameters in their common telescope. *)
open Con_leche;;
open Source_nested_fire_grading;;
open Source_inst_spine_context;;
open Source_fitted_defeq_list;;
let SOURCE_STORED_NESTED_PARAMETER_EQUAL = prove
 (`!S cval env phi rho r d Gamma mode c cv mI rp rules find m rhss rl cvj us usj args margs cmp
     fcval fenv psi base fs params.
   SetTheory S /\ source_callsSound S cval env phi r /\ GSat S cval env Gamma phi rho /\
   LENGTH Gamma=d /\ source_rulesScoped env /\ Env_find env c=SOME(CIRec cv mI rp rules) /\
   MEM rl rules /\ LENGTH args=mI+1 /\ rp<=LENGTH args /\
   source_majorMember m=NONE /\ MEM rl(source_tgtStoredRules find cv rp m rhss) /\
   LENGTH us=LENGTH(cv_lparams cv) /\
   ALL(source_iotaGood S cval env phi d Gamma rho)args /\
   ALL(source_iotaGood S cval env phi d Gamma rho)margs /\
   ALL(\a. GradedDenoted S cval env(source_readAt d a)phi rho)args /\
   ALL(\a. GradedDenoted S cval env(source_readAt d a)phi rho)margs /\
   ALL(\e. source_fvarRange e<=rp /\ source_bvarBound e=0 /\ source_exprParams(cv_lparams cv)e)(source_majorArgs m) /\
   ALL(\e. GradedDenoted S cval env(source_readAt rp e)(Level_substFn phi(cv_lparams cv)us)
      (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_take rp args))rho))(source_majorArgs m) /\
   params=MAP(\e. interp S cval env(source_readAt rp e)(Level_substFn phi(cv_lparams cv)us)
      (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_take rp args))rho))(source_majorArgs m) /\
   cmp=source_recFireComparands rl(cv_lparams cv)us(cv_lparams cvj)args rp /\
   source_verifiedChecks mode /\ source_iotaCase3 env rl cvj(FST cmp) /\
   source_fireCheck mode r env d cv mI rp rl cvj us usj args margs=INR T /\
   source_goodFields S fcval fenv psi base fs /\
   source_spineFit S fcval fenv psi base fs
    (MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_take(rr_ctorParams rl)margs)) /\
   source_spineFit S fcval fenv psi base fs params ==>
   MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_take(rr_ctorParams rl)margs)=params`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)args` ASSUME_TAC THENL
   [UNDISCH_TAC `ALL(source_iotaGood S cval env phi d Gamma rho)args` THEN
    REWRITE_TAC[GSYM ALL_MEM;SOURCE_IOTA_GOOD;SOURCE_FRAME] THEN BETA_TAC THEN
    MESON_TAC[SOURCE_WSCOPED_RANGE];ALL_TAC] THEN
  SUBGOAL_THEN `MAP(\a. interp S cval env(source_readAt d a)phi rho)(SND(cmp:klevel list#kexpr list))=params` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
      `find:kname->constant_info option`;`cv:constant_val`;`rp:num`;`m:source_target_major`;`rhss:kexpr list`;
      `rl:rec_rule`;`us:klevel list`;`cv_lparams cvj`;`args:kexpr list`;`d:num`]SOURCE_STORED_NESTED_FIRE_READING) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\a. GradedDenoted S cval env(source_readAt d a)phi rho)(SND(cmp:klevel list#kexpr list))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_STORED_NESTED_FIRE_GRADED THEN
    MAP_EVERY EXISTS_TAC[`find:kname->constant_info option`;`m:source_target_major`;`rhss:kexpr list`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_iotaGood S cval env phi d Gamma rho)(SND(cmp:klevel list#kexpr list))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_STORED_COMPARANDS_GOOD THEN
    MAP_EVERY EXISTS_TAC[`c:kname`;`mI:num`;`rules:rec_rule list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_defEqList r env d(rule_take(rr_ctorParams rl)margs)(SND(cmp:klevel list#kexpr list))=INR T` ASSUME_TAC THENL
   [MP_TAC(SPECL(List.map(vsubst[`rp:num`,`rP:num`])
      (fst(strip_forall(concl SOURCE_FIRE_CHECK_CASE3_SUCCESS))))SOURCE_FIRE_CHECK_CASE3_SUCCESS) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;MESON_TAC[]];ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `MAP(\a. interp S cval env(source_readAt d a)phi rho)(SND(cmp:klevel list#kexpr list))` THEN
  CONJ_TAC THENL [ALL_TAC;FIRST_ASSUM ACCEPT_TAC] THEN
  MATCH_MP_TAC SOURCE_FITTED_DEFEQ_LIST THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`Gamma:kexpr list`;`fcval:kname->(kname->num)->V`;`fenv:kenv`;
    `psi:kname->num`;`base:num->V`;`fs:kexpr list`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[RULE_ALL_TAKE_DROP]);;
let SOURCE_STORED_PLAIN_PARAMETER_EQUAL = prove
 (`!S cval env phi rho r d Gamma mode cv mI rp rl cvj us usj args margs cmp fcval fenv psi base fs.
   SetTheory S /\ source_callsSound S cval env phi r /\ GSat S cval env Gamma phi rho /\
   ALL(source_iotaGood S cval env phi d Gamma rho)args /\
   ALL(source_iotaGood S cval env phi d Gamma rho)margs /\
   ALL(\a. GradedDenoted S cval env(source_readAt d a)phi rho)args /\
   ALL(\a. GradedDenoted S cval env(source_readAt d a)phi rho)margs /\
   rr_fire rl=FirePlain /\ cmp=source_recFireComparands rl(cv_lparams cv)us(cv_lparams cvj)args rp /\
   source_verifiedChecks mode /\ source_iotaCase3 env rl cvj(FST cmp) /\
   source_fireCheck mode r env d cv mI rp rl cvj us usj args margs=INR T /\
   source_goodFields S fcval fenv psi base fs /\
   source_spineFit S fcval fenv psi base fs
    (MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_take(rr_ctorParams rl)margs)) /\
   source_spineFit S fcval fenv psi base fs
    (MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_take(rr_ctorParams rl)args)) ==>
   MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_take(rr_ctorParams rl)margs)=
    MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_take(rr_ctorParams rl)args)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_defEqList r env d(rule_take(rr_ctorParams rl)margs)(rule_take(rr_ctorParams rl)args)=INR T`
   ASSUME_TAC THENL
   [MP_TAC(SPECL(List.map(vsubst[`rp:num`,`rP:num`])
      (fst(strip_forall(concl SOURCE_FIRE_CHECK_CASE3_SUCCESS))))SOURCE_FIRE_CHECK_CASE3_SUCCESS) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
    ASM_REWRITE_TAC[SOURCE_REC_FIRE_COMPARANDS;SND] THEN MESON_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_FITTED_DEFEQ_LIST THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`Gamma:kexpr list`;`fcval:kname->(kname->num)->V`;`fenv:kenv`;
    `psi:kname->num`;`base:num->V`;`fs:kexpr list`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[RULE_ALL_TAKE_DROP]);;
let source_fitted_fire_parameters_theorems=["SOURCE_STORED_NESTED_PARAMETER_EQUAL",SOURCE_STORED_NESTED_PARAMETER_EQUAL;
 "SOURCE_STORED_PLAIN_PARAMETER_EQUAL",SOURCE_STORED_PLAIN_PARAMETER_EQUAL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FITTED FIRE PARAMETERS VERIFIED] %s\n%!" name)source_fitted_fire_parameters_theorems;;
