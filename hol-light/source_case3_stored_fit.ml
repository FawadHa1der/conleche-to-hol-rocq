(* Actual guarded constructor firing yields the full frozen constructor
   fit at the caller's index and computes its exact installed injection. *)
open Con_leche;;
open Source_fire_stored_computation;;
open Source_case3_stored_indices;;
open Source_fired_stored_results;;
let SOURCE_FIRE_CASE3_STORED_FIT = prove
 (`!S D m j cv nf us cval env phi fs mode r d Gamma rho rcv mI rp rl rus args margs cmp values xs.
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
   ALL(source_iotaGood S cval env phi d Gamma rho)margs /\ ALL(source_compareReady S cval env phi d Gamma rho)args /\
   cmp=source_recFireComparands rl(cv_lparams rcv)rus(cv_lparams cv)args rp /\
   source_verifiedChecks mode /\ source_iotaCase3 env rl cv(FST cmp) /\
   source_fireCheck mode r env d rcv mI rp rl cv rus us args margs=INR T /\
   values=MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_take(LENGTH(source_lfpParams D))margs) /\
   rr_ctorParams rl=LENGTH(source_lfpParams D) /\ LENGTH(source_lfpIndices D m)=mI-rp /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
    (source_consValues values(\i. st_empty S))(source_lfpIndices D m)
    (MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_drop rp(rule_take mI args))) /\
   xs=MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_drop(LENGTH(source_lfpParams D))margs) ==>
   source_lfpFit S D(Level_substFn phi(source_lfpLparams D)us)(source_consValues values(\i. st_empty S))
    (source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)us)(source_consValues values(\i. st_empty S)))m
    (source_tupW S(source_lfpIndexLevel D(Level_substFn phi(source_lfpLparams D)us)m)
      (MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_drop rp(rule_take mI args))))j xs /\
   spine_apps S(interp S cval env(EConst(cv_name cv)us)phi rho)
    (MAP(\a. interp S cval env(source_readAt d a)phi rho)margs)=
    source_lfpInjection D(Level_substFn phi(source_lfpLparams D)us)m j xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_FIRE_CASE3_STORED_COMPUTATION)))SOURCE_FIRE_CASE3_STORED_COMPUTATION) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(SPECL(List.map(vsubst[`\i:num. st_empty S`,`base:num->V`])
    (fst(strip_forall(concl SOURCE_FIRE_CASE3_STORED_INDICES))))SOURCE_FIRE_CASE3_STORED_INDICES) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[SOURCE_RULE_TAKE];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `residual:kexpr` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)margs` ASSUME_TAC THENL
   [UNDISCH_TAC `ALL(source_iotaGood S cval env phi d Gamma rho)margs` THEN
    REWRITE_TAC[GSYM ALL_MEM;SOURCE_IOTA_GOOD;SOURCE_FRAME] THEN BETA_TAC THEN MESON_TAC[SOURCE_WSCOPED_RANGE];ALL_TAC] THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_LFP_FIRED_RESULT_VALUES)))SOURCE_LFP_FIRED_RESULT_VALUES) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[SOURCE_LFP_CTOR_RETURN_ARITY_GUARD];DISCH_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_LFP_FIT;SOURCE_CTOR_FITS_AT] THEN EXISTS_TAC `fs:kexpr list` THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[SOURCE_INDEX_VALUE] THEN AP_TERM_TAC THEN ASM_MESON_TAC[];
    FIRST_ASSUM ACCEPT_TAC]);;

let source_case3_stored_fit_theorems=["SOURCE_FIRE_CASE3_STORED_FIT",SOURCE_FIRE_CASE3_STORED_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CASE3 STORED FIT VERIFIED] %s\n%!" name)source_case3_stored_fit_theorems;;
