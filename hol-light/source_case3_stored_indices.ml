(* Actual guarded firing constructs the checked residual and identifies
   its stored indices with the fitted recursor input, including the empty
   index shortcut. Parameter/index input fits are the existing caller fits. *)
open Con_leche;;
open Source_certified_stored_index_fit;;
open Source_stored_iota_index_equal;;
let SOURCE_FIRE_CASE3_STORED_INDICES = prove
 (`!S D env cval m cv nf phi rho us margs d Gamma r base mode rcv mI rp rl rus args cmp values.
   SetTheory S /\ GradedEnvModel S env cval /\ source_callsSound S cval env phi r /\
   source_lfpFormerRecord S D env cval /\ source_lfpCtorReturnArity D m cv nf /\ source_lfpCtorRawSyntax cv /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_nameNodup(source_lfpLparams D) /\ LENGTH us=LENGTH(source_lfpLparams D) /\
   Env_find env(cv_name cv)=SOME(CICtor cv(LENGTH(source_lfpParams D))nf) /\
   LENGTH margs=LENGTH(source_lfpParams D)+nf /\ LENGTH Gamma=d /\ GSat S cval env Gamma phi rho /\
   ALL(source_iotaGood S cval env phi d Gamma rho)margs /\ ALL(source_compareReady S cval env phi d Gamma rho)args /\
   cmp=source_recFireComparands rl(cv_lparams rcv)rus(cv_lparams cv)args rp /\
   source_verifiedChecks mode /\ source_iotaCase3 env rl cv(FST cmp) /\
   source_fireCheck mode r env d rcv mI rp rl cv rus us args margs=INR T /\
   rr_ctorParams rl=LENGTH(source_lfpParams D) /\ LENGTH(source_lfpIndices D m)=mI-rp /\
   values=MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_take(LENGTH(source_lfpParams D))margs) /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)base
    (source_lfpParams D)values /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
    (source_consValues values base)(source_lfpIndices D m)
    (MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_drop rp(rule_take mI args))) ==>
   ?residual. source_piResidual margs(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME residual /\
    source_iotaGood S cval env phi d Gamma rho residual /\ source_gradedTy S cval env phi rho(source_readAt d residual) /\
    MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_drop(LENGTH(source_lfpParams D))(getAppArgs residual))=
     MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_drop rp(rule_take mI args))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`mode:source_mode`;`r:source_calls`;`env:kenv`;`d:num`;`rcv:constant_val`;`mI:num`;`rp:num`;
    `rl:rec_rule`;`cv:constant_val`;`rus:klevel list`;`us:klevel list`;`args:kexpr list`;`margs:kexpr list`;
    `cmp:klevel list#kexpr list`]SOURCE_FIRE_CHECK_CASE3_SUCCESS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`m:num`;`cv:constant_val`;
    `nf:num`;`phi:kname->num`;`rho:num->V`;`us:klevel list`;`margs:kexpr list`;`d:num`;`Gamma:kexpr list`;
    `r:source_calls`;`base:num->V`]SOURCE_CERTIFIED_STORED_INDEX_FIT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `residual:kexpr` STRIP_ASSUME_TAC) THEN
  MP_TAC(ASSUME `source_lfpCtorReturnArity D m cv nf`) THEN REWRITE_TAC[SOURCE_LFP_CTOR_RETURN_ARITY] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `support:kenv`(X_CHOOSE_THEN `name:kname` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `source_nthOption(source_lfpNames D)m=SOME name` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FIND_INDEX_NTH];ALL_TAC] THEN
  SUBGOAL_THEN `?former caps. source_lfpFormerEntry D env m name former caps`
    (X_CHOOSE_THEN `former:constant_val`(X_CHOOSE_THEN `caps:ind_caps` ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_FORMER_SYNTAX];ALL_TAC] THEN
  SUBGOAL_THEN `source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)base
    (source_lfpOwnParams D m)values` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_PARAMETER_COHERENCE];ALL_TAC] THEN
  EXISTS_TAC `residual:kexpr` THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`m:num`;`name:kname`;
    `former:constant_val`;`caps:ind_caps`;`Level_substFn phi(source_lfpLparams D)us`;`base:num->V`;`values:V list`;
    `phi:kname->num`;`rho:num->V`;`r:source_calls`;`d:num`;`Gamma:kexpr list`;`mI:num`;`rp:num`;
    `LENGTH(source_lfpParams D)`;`source_instantiateLevels(cv_lparams cv)us(cv_type cv)`;`margs:kexpr list`;
    `residual:kexpr`;`rule_drop rp(rule_take mI(args:kexpr list))`]SOURCE_LFP_IOTA_INDEX_EQUAL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [ASM_REWRITE_TAC[];
      ASM_MESON_TAC[SOURCE_COMPARE_TAKE_DROP];
      ASM_MESON_TAC[]];
    DISCH_THEN MATCH_ACCEPT_TAC]);;
let source_case3_stored_indices_theorems=["SOURCE_FIRE_CASE3_STORED_INDICES",SOURCE_FIRE_CASE3_STORED_INDICES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CASE3 STORED INDICES VERIFIED] %s\n%!" name)source_case3_stored_indices_theorems;;
