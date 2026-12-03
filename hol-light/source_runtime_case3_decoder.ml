(* Successful own and nested guarded firing derives argument readiness,
   universe arity and the original-major decoder from the exact constructor.
   Major preparation remains an explicit reduction obligation. *)
open Con_leche;;
open Source_fitted_case3_decoder;;
open Source_stored_case3_levels;;
open Source_iota_case3_context;;
open Source_prepared_constructor_decoding;;
open Source_comparison_values;;
open Source_iota_fit;;
let SOURCE_CASE3_PREPARED_DECODED = prove
 (`!S D m j cv nf us cval env phi fs mode r d Gamma rho rcv mI rp rl rus args margs cmp values xs count data levels params member k n target oldval oldenv g c major cr cenv depth rc incoming rhss find name rules slot fvs maj ty prefix indices base e prepared.
   SetTheory S /\ GradedEnvModel S env cval /\ source_callsSound S cval env phi r /\
   source_lfpFormerRecord S D env cval /\ source_lfpCtorValues S D cval env /\
   source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\ source_lfpCtorUniform D cv /\
   source_lfpCtorCanonicalSupport D cv /\ source_lfpCtorResult D m j cv nf /\ source_lfpCtorReturnArity D m cv nf /\
   source_lfpCtorParamLaw S D cv cval env /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_nameNodup(source_lfpLparams D) /\ LENGTH(source_majorLevels major)=LENGTH(source_lfpLparams D) /\
   m<source_lfpMembers D /\ source_nthOption(source_lfpFields D m)j=SOME fs /\
   source_nthOption(source_lfpCtorNames D m)j=SOME(cv_name cv) /\
   Env_find env(cv_name cv)=SOME(CICtor cv(LENGTH(source_lfpParams D))nf) /\
   LENGTH margs=LENGTH(source_lfpParams D)+nf /\ LENGTH Gamma=d /\ GSat S cval env Gamma phi rho /\
   source_nthOption(source_lfpNames D)m=SOME n /\
   cmp=source_recFireComparands rl(cv_lparams rcv)rus(cv_lparams cv)args rp /\
   source_verifiedChecks mode /\ source_iotaCase3 env rl cv(FST cmp) /\
   source_fireCheck mode r env d rcv mI rp rl cv rus us args margs=INR T /\
   values=MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_take(LENGTH(source_lfpParams D))margs) /\
   target=MAP(\a. interp S oldval oldenv(source_readAt rp a)(Level_substFn phi(cv_lparams rcv)rus)
     (source_consValues prefix base))(source_majorArgs major) /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn(Level_substFn phi(cv_lparams rcv)rus)(source_lfpLparams D)(source_majorLevels major))
    (\i. st_empty S)(source_lfpParams D)target /\
   rr_ctorParams rl=LENGTH(source_lfpParams D) /\ LENGTH(source_lfpIndices D m)=mI-rp /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn(Level_substFn phi(cv_lparams rcv)rus)(source_lfpLparams D)(source_majorLevels major))
    (source_consValues target(\i. st_empty S))(source_lfpIndices D m)
    (MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_drop rp(rule_take mI args))) /\
   xs=MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_drop(LENGTH(source_lfpParams D))margs) /\
   k<count /\ data k=D /\ levels k=Level_substFn(Level_substFn phi(cv_lparams rcv)rus)(source_lfpLparams D)(source_majorLevels major) /\
   params k=source_consValues target(\i. st_empty S) /\ member k=m /\
   cv_lparams cv=source_lfpLparams D /\ GradedTransfer S oldval oldenv cval env /\
   source_classRecTyOk cr cenv g depth rc incoming c=INR rcv /\ source_generationReady g /\
   major=source_getDefault(source_genClasses g)c source_defaultMajor /\ rp=LENGTH(source_genPrefix g) /\
   source_targetCtorLevels major cv=source_majorLevels major /\
   (~(source_majorMember major=NONE) ==> source_boundVariables(source_majorArgs major) /\
     LENGTH(source_majorArgs major)=rr_ctorParams rl /\ LENGTH(source_majorArgs major)<=rp) /\ MEM rl(source_tgtStoredRules find rcv rp major rhss) /\
   source_rulesScoped env /\ Env_find env name=SOME(CIRec rcv mI rp rules) /\ MEM rl rules /\
   LENGTH args=mI+1 /\ rp<=LENGTH args /\ LENGTH rus=LENGTH(cv_lparams rcv) /\
   prefix=MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_take rp args) /\
   source_motiveSlot(SourceClassRead(source_genSlots g)[])c=SOME slot /\
   source_genMajor g c rp=SOME(fvs,maj) /\ source_classGenRecTy g c=SOME ty /\
   GradedDenoted S oldval oldenv(source_readAt 0 ty)(Level_substFn phi(cv_lparams rcv)rus)base /\
   source_spineFit S oldval oldenv(Level_substFn phi(cv_lparams rcv)rus)base(source_readFields 0(source_genPrefix g))prefix /\
   source_spineFit S oldval oldenv(Level_substFn phi(cv_lparams rcv)rus)(source_consValues prefix base)
    (source_readFields rp(MAP source_fvarTypeD fvs))indices /\
   args=getAppArgs e /\ margs=getAppArgs prepared /\ getAppFn prepared=EConst(cv_name cv)us /\
   source_iotaGood S cval env phi d Gamma rho e /\ GradedDenoted S cval env(source_readAt d e)phi rho /\
   source_redClaim S cval env phi d(source_nth mI args)prepared /\
   source_lfpInjectionLaw S D /\ m<source_lfpWidth D /\
   st_mem S(interp S cval env(source_readAt d(source_nth mI args))phi rho)
    (st_app S(source_lfpCarrier S D(levels k)(params k)m)
      (source_classPoint S data levels member k(MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_drop rp(rule_take mI args))))) ==>
   source_classDecoded S count data levels params member
    (c_unionTagged(st_core S)k
      (source_classPoint S data levels member k(MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_drop rp(rule_take mI args))))
      (interp S cval env(source_readAt d(source_nth mI args))phi rho))(k,(j,xs))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL(List.map(vsubst[`cv_name cv`,`cn:kname`])
    (fst(strip_forall(concl SOURCE_IOTA_CASE3_CONTEXT))))SOURCE_IOTA_CASE3_CONTEXT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[GSYM(ASSUME `args=getAppArgs e`);GSYM(ASSUME `margs=getAppArgs prepared`);GSYM(ASSUME `cmp=source_recFireComparands rl(cv_lparams rcv)rus(cv_lparams cv)args rp`)] THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[GSYM(ASSUME `args=getAppArgs e`);GSYM(ASSUME `margs=getAppArgs prepared`)] THEN STRIP_TAC] THEN
  SUBGOAL_THEN `LENGTH(us:klevel list)=LENGTH(source_lfpLparams D)` ASSUME_TAC THENL
   [MP_TAC(SPECL(List.map(vsubst[`rcv:constant_val`,`cv:constant_val`;`cv:constant_val`,`ctor:constant_val`;
      `rus:klevel list`,`us:klevel list`;`us:klevel list`,`usj:klevel list`;`major:source_target_major`,`m:source_target_major`])
      (fst(strip_forall(concl SOURCE_STORED_CASE3_LEVEL_ARITY))))SOURCE_STORED_CASE3_LEVEL_ARITY) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      REWRITE_TAC[ASSUME `cv_lparams cv=source_lfpLparams D`] THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(fun th->MATCH_ACCEPT_TAC(REWRITE_RULE[ASSUME `cv_lparams cv=source_lfpLparams D`]th))];ALL_TAC] THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_FITTED_CASE3_DECODED)))SOURCE_FITTED_CASE3_DECODED) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  MP_TAC(SPECL(List.map(vsubst[`k:num`,`c:num`;`(levels:num->kname->num)k`,`psi:kname->num`;`(params:num->num->V)k`,`frame:num->V`;
    `MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_drop rp(rule_take mI args))`,`indices:V list`;
    `source_nth mI(args:kexpr list)`,`major:kexpr`])
    (fst(strip_forall(concl SOURCE_LFP_PREPARED_DECODING))))SOURCE_LFP_PREPARED_DECODING) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN TRY REFL_TAC THENL
     [UNDISCH_TAC `source_compareReady S cval env phi d Gamma rho(source_nth mI args)` THEN
      REWRITE_TAC[SOURCE_COMPARE_READY;SOURCE_IOTA_GOOD] THEN MESON_TAC[];
      UNDISCH_TAC `source_compareReady S cval env phi d Gamma rho(source_nth mI args)` THEN
      REWRITE_TAC[SOURCE_COMPARE_READY] THEN MESON_TAC[];
      REWRITE_TAC[ASSUME `interp S cval env(source_readAt d prepared)phi rho=
        spine_apps S(interp S cval env(EConst(cv_name cv)us)phi rho)
         (MAP(\a. interp S cval env(source_readAt d a)phi rho)margs)`] THEN FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN MATCH_ACCEPT_TAC]);;
let source_runtime_case3_decoder_theorems=["SOURCE_CASE3_PREPARED_DECODED",SOURCE_CASE3_PREPARED_DECODED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RUNTIME CASE3 DECODER VERIFIED] %s\n%!" name)source_runtime_case3_decoder_theorems;;
