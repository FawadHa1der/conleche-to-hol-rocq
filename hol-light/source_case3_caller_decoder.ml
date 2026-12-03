(* The caller's fitted parameter/index frame suffices for the actual
   case3 graph decoder. Parameter equality is derived from firing. *)
open Con_leche;;
open Source_fire_parameter_frame;;
open Source_case3_graph_decoder;;
let SOURCE_FIRE_CASE3_CALLER_DECODED = prove
 (`!S D m j cv nf us cval env phi fs mode r d Gamma rho rcv mI rp rl rus args margs cmp values xs count data levels params member k n target.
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
   ALL(source_compareReady S cval env phi d Gamma rho)(SND cmp) /\
   source_nthOption(source_lfpNames D)m=SOME n /\ ALL(source_compareReady S cval env phi d Gamma rho)args /\
   cmp=source_recFireComparands rl(cv_lparams rcv)rus(cv_lparams cv)args rp /\
   source_verifiedChecks mode /\ source_iotaCase3 env rl cv(FST cmp) /\
   source_fireCheck mode r env d rcv mI rp rl cv rus us args margs=INR T /\
   values=MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_take(LENGTH(source_lfpParams D))margs) /\
   target=MAP(\a. interp S cval env(source_readAt d a)phi rho)(SND cmp) /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
    (\i. st_empty S)(source_lfpParams D)target /\
   rr_ctorParams rl=LENGTH(source_lfpParams D) /\ LENGTH(source_lfpIndices D m)=mI-rp /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
    (source_consValues target(\i. st_empty S))(source_lfpIndices D m)
    (MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_drop rp(rule_take mI args))) /\
   xs=MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_drop(LENGTH(source_lfpParams D))margs) /\
   k<count /\ data k=D /\ levels k=Level_substFn phi(source_lfpLparams D)us /\
   params k=source_consValues target(\i. st_empty S) /\ member k=m ==>
   source_classDecoded S count data levels params member
    (c_unionTagged(st_core S)k
      (source_classPoint S data levels member k(MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_drop rp(rule_take mI args))))
      (spine_apps S(interp S cval env(EConst(cv_name cv)us)phi rho)
        (MAP(\a. interp S cval env(source_readAt d a)phi rho)margs)))(k,(j,xs))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_iotaGood S cval env phi d Gamma rho)margs` ASSUME_TAC THENL
   [UNDISCH_TAC `ALL(source_compareReady S cval env phi d Gamma rho)margs` THEN
    REWRITE_TAC[GSYM ALL_MEM;SOURCE_COMPARE_READY;SOURCE_IOTA_GOOD] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_FIRE_CASE3_PARAMETER_FRAME)))SOURCE_FIRE_CASE3_PARAMETER_FRAME) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_FIRE_CASE3_GRAPH_DECODED)))SOURCE_FIRE_CASE3_GRAPH_DECODED) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ASSUME `values:V list=target`] THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[];
    DISCH_THEN MATCH_ACCEPT_TAC]);;
let source_case3_caller_decoder_theorems=["SOURCE_FIRE_CASE3_CALLER_DECODED",SOURCE_FIRE_CASE3_CALLER_DECODED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CASE3 CALLER DECODER VERIFIED] %s\n%!" name)source_case3_caller_decoder_theorems;;
