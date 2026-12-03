(* Both executed own and nested guarded rules decode in the actual caller
   frame. Own parameters are read from their checked source variable slots. *)
open Con_leche;;
open Source_nested_fitted_decoder;;
open Source_case3_caller_decoder;;
open Source_plain_fitted_comparands;;
open Source_stored_case3_levels;;
open Source_checked_major_level_support;;
let SOURCE_FITTED_CASE3_DECODED = prove
 (`!S D m j cv nf us cval env phi fs mode r d Gamma rho rcv mI rp rl rus args margs cmp values xs count data levels params member k n target oldval oldenv g c major cr cenv depth rc incoming rhss find name rules slot fvs maj ty prefix indices base.
   SetTheory S /\ GradedEnvModel S env cval /\ source_callsSound S cval env phi r /\
   source_lfpFormerRecord S D env cval /\ source_lfpCtorValues S D cval env /\
   source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\ source_lfpCtorUniform D cv /\
   source_lfpCtorCanonicalSupport D cv /\ source_lfpCtorResult D m j cv nf /\ source_lfpCtorReturnArity D m cv nf /\
   source_lfpCtorParamLaw S D cv cval env /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_nameNodup(source_lfpLparams D) /\ LENGTH us=LENGTH(source_lfpLparams D) /\
   m<source_lfpMembers D /\ source_nthOption(source_lfpFields D m)j=SOME fs /\
   source_nthOption(source_lfpCtorNames D m)j=SOME(cv_name cv) /\
   Env_find env(cv_name cv)=SOME(CICtor cv(LENGTH(source_lfpParams D))nf) /\
   LENGTH margs=LENGTH(source_lfpParams D)+nf /\ LENGTH Gamma=d /\ GSat S cval env Gamma phi rho /\
   ALL(source_compareReady S cval env phi d Gamma rho)margs /\
   source_nthOption(source_lfpNames D)m=SOME n /\ ALL(source_compareReady S cval env phi d Gamma rho)args /\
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
    (source_readFields rp(MAP source_fvarTypeD fvs))indices ==>
   source_classDecoded S count data levels params member
    (c_unionTagged(st_core S)k
      (source_classPoint S data levels member k(MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_drop rp(rule_take mI args))))
      (spine_apps S(interp S cval env(EConst(cv_name cv)us)phi rho)
        (MAP(\a. interp S cval env(source_readAt d a)phi rho)margs)))(k,(j,xs))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `source_majorMember major=NONE` THENL
   [MP_TAC(SPECL(fst(strip_forall(concl SOURCE_NESTED_FITTED_CASE3_DECODED)))SOURCE_NESTED_FITTED_CASE3_DECODED) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]];ALL_TAC] THEN
  STRIP_ASSUME_TAC(MATCH_MP(ASSUME `~(source_majorMember major=NONE) ==>
    source_boundVariables(source_majorArgs major) /\ LENGTH(source_majorArgs major)=rr_ctorParams rl /\ LENGTH(source_majorArgs major)<=rp`)
    (ASSUME `~(source_majorMember major=NONE)`)) THEN
  SUBGOAL_THEN `rr_fire rl=FirePlain` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_STORED_OWN_FIRE_PLAIN THEN
    MAP_EVERY EXISTS_TAC[`find:kname->constant_info option`;`rcv:constant_val`;`rp:num`;`major:source_target_major`;`rhss:kexpr list`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`oldval:kname->(kname->num)->V`;`oldenv:kenv`;
    `Level_substFn phi(cv_lparams rcv)rus`;`base:num->V`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `rho:num->V`;`d:num`;`Gamma:kexpr list`;`source_majorArgs major`;`rl:rec_rule`;`cv_lparams rcv`;`rus:klevel list`;
    `cv_lparams cv`;`args:kexpr list`;`rp:num`]SOURCE_PLAIN_FITTED_COMPARANDS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[GSYM(ASSUME `cmp=source_recFireComparands rl(cv_lparams rcv)rus(cv_lparams cv)args rp`);
    GSYM(ASSUME `prefix=MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_take rp args)`);
    GSYM(ASSUME `target=MAP(\a. interp S oldval oldenv(source_readAt rp a)(Level_substFn phi(cv_lparams rcv)rus)(source_consValues prefix base))(source_majorArgs major)`)] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`cr:source_calls`;`cenv:kenv`;`g:source_class_gen`;`depth:num`;`rc:source_rec_shape`;`incoming:constant_val`;
    `c:num`;`rcv:constant_val`]SOURCE_CHECKED_MAJOR_LEVEL_PARAMS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  REWRITE_TAC[GSYM(ASSUME `major=source_getDefault(source_genClasses g)c source_defaultMajor`)] THEN STRIP_TAC THEN
  MP_TAC(SPECL(List.map(vsubst[`rcv:constant_val`,`cv:constant_val`;`cv:constant_val`,`ctor:constant_val`;
    `rus:klevel list`,`us:klevel list`;`us:klevel list`,`usj:klevel list`])
    (fst(strip_forall(concl SOURCE_STORED_CASE3_LEVELS))))SOURCE_STORED_CASE3_LEVELS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  SUBGOAL_THEN `Level_substFn phi(source_lfpLparams D)us=
    Level_substFn(Level_substFn phi(cv_lparams rcv)rus)(source_lfpLparams D)(source_majorLevels major)` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_FIRE_CASE3_CALLER_DECODED)))SOURCE_FIRE_CASE3_CALLER_DECODED) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[];DISCH_THEN MATCH_ACCEPT_TAC]);;
let source_fitted_case3_decoder_theorems=["SOURCE_FITTED_CASE3_DECODED",SOURCE_FITTED_CASE3_DECODED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FITTED CASE3 DECODER VERIFIED] %s\n%!" name)source_fitted_case3_decoder_theorems;;
