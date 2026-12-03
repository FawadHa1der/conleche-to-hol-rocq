(* An actual case3 firing computes the stored injection using only the
   persistent constructor companions; its original telescope is recovered. *)
open Con_leche;;
open Source_fire_constructor_computation;;
open Source_stored_literal_telescope;;
let SOURCE_FIRE_CASE3_STORED_COMPUTATION = prove
 (`!S D m j cv nf us cval env phi fs mode r d Gamma rho rcv mI rp rl rus args margs cmp values xs.
   SetTheory S /\ GradedEnvModel S env cval /\ source_callsSound S cval env phi r /\
   source_lfpFormerRecord S D env cval /\ source_lfpCtorValues S D cval env /\
   source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\ source_lfpCtorUniform D cv /\
   source_lfpCtorCanonicalSupport D cv /\ source_lfpCtorParamLaw S D cv cval env /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_nameNodup(source_lfpLparams D) /\ LENGTH us=LENGTH(source_lfpLparams D) /\
   m<source_lfpMembers D /\ source_nthOption(source_lfpFields D m)j=SOME fs /\
   source_nthOption(source_lfpCtorNames D m)j=SOME(cv_name cv) /\
   Env_find env(cv_name cv)=SOME(CICtor cv(LENGTH(source_lfpParams D))nf) /\
   LENGTH margs=LENGTH(source_lfpParams D)+nf /\ LENGTH Gamma=d /\ GSat S cval env Gamma phi rho /\
   ALL(source_iotaGood S cval env phi d Gamma rho)margs /\
   cmp=source_recFireComparands rl(cv_lparams rcv)rus(cv_lparams cv)args rp /\
   source_verifiedChecks mode /\ source_iotaCase3 env rl cv(FST cmp) /\
   source_fireCheck mode r env d rcv mI rp rl cv rus us args margs=INR T /\
   values=MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_take(LENGTH(source_lfpParams D))margs) /\
   xs=MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_drop(LENGTH(source_lfpParams D))margs) ==>
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
    (\i. st_empty S)(source_lfpParams D)values /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
    (source_lfpFrame S D(Level_substFn phi(source_lfpLparams D)us)(source_consValues values(\i. st_empty S))
      (source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)us)(source_consValues values(\i. st_empty S))))fs xs /\
   spine_apps S(interp S cval env(EConst(cv_name cv)us)phi rho)
    (MAP(\a. interp S cval env(source_readAt d a)phi rho)margs)=
    source_lfpInjection D(Level_substFn phi(source_lfpLparams D)us)m j xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `cv_lparams cv=source_lfpLparams D` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_CTOR_PARAM_LAW];ALL_TAC] THEN
  SUBGOAL_THEN `?ps rawfs body. cv_type cv=source_mkPis(APPEND ps rawfs)body /\
    LENGTH ps=LENGTH(source_lfpParams D) /\ LENGTH rawfs=nf`
   (X_CHOOSE_THEN `ps:kexpr list`(X_CHOOSE_THEN `rawfs:kexpr list`
     (X_CHOOSE_THEN `body:kexpr` STRIP_ASSUME_TAC))) THENL
   [MATCH_MP_TAC SOURCE_LFP_CTOR_LITERAL_TELESCOPE THEN
    MAP_EVERY EXISTS_TAC[`S:st_ops`;`m:num`;`j:num`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_FIRE_CASE3_CTOR_COMPUTATION)))SOURCE_FIRE_CASE3_CTOR_COMPUTATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LENGTH_APPEND];DISCH_THEN MATCH_ACCEPT_TAC]);;
let source_fire_stored_computation_theorems=["SOURCE_FIRE_CASE3_STORED_COMPUTATION",SOURCE_FIRE_CASE3_STORED_COMPUTATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FIRE STORED COMPUTATION VERIFIED] %s\n%!" name)source_fire_stored_computation_theorems;;
