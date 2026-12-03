(* Successful actual firing compares two fitted common parameter vectors.
   The declared former type resolves proof-point ambiguity internally. *)
open Con_leche;;
open Source_fire_stored_computation;;
open Source_stored_common_comparison;;
let SOURCE_FIRE_CASE3_PARAMETER_FRAME = prove
 (`!S D m j cv nf us cval env phi fs mode r d Gamma rho rcv mI rp rl rus args margs cmp values xs n target.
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
   ALL(source_compareReady S cval env phi d Gamma rho)margs /\
   ALL(source_compareReady S cval env phi d Gamma rho)(SND cmp) /\
   source_nthOption(source_lfpNames D)m=SOME n /\ rr_ctorParams rl=LENGTH(source_lfpParams D) /\
   cmp=source_recFireComparands rl(cv_lparams rcv)rus(cv_lparams cv)args rp /\
   source_verifiedChecks mode /\ source_iotaCase3 env rl cv(FST cmp) /\
   source_fireCheck mode r env d rcv mI rp rl cv rus us args margs=INR T /\
   values=MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_take(LENGTH(source_lfpParams D))margs) /\
   xs=MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_drop(LENGTH(source_lfpParams D))margs) /\
   target=MAP(\a. interp S cval env(source_readAt d a)phi rho)(SND cmp) /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
    (\i. st_empty S)(source_lfpParams D)target ==>
   values=target`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_iotaGood S cval env phi d Gamma rho)margs` ASSUME_TAC THENL
   [UNDISCH_TAC `ALL(source_compareReady S cval env phi d Gamma rho)margs` THEN
    REWRITE_TAC[GSYM ALL_MEM;SOURCE_COMPARE_READY;SOURCE_IOTA_GOOD] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_FIRE_CASE3_STORED_COMPUTATION)))SOURCE_FIRE_CASE3_STORED_COMPUTATION) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  SUBGOAL_THEN `source_defEqList r env d(rule_take(rr_ctorParams rl)margs)(SND(cmp:klevel list#kexpr list))=INR T`
    ASSUME_TAC THENL
   [MP_TAC(SPECL(List.map(vsubst[`rcv:constant_val`,`cv:constant_val`;`cv:constant_val`,`cvj:constant_val`;
      `rp:num`,`rP:num`;`rus:klevel list`,`us:klevel list`;`us:klevel list`,`usj:klevel list`])
      (fst(strip_forall(concl SOURCE_FIRE_CHECK_CASE3_SUCCESS))))SOURCE_FIRE_CHECK_CASE3_SUCCESS) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;MESON_TAC[]];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`m:num`;`n:kname`;
    `Level_substFn phi(source_lfpLparams D)us`;`\i:num. st_empty S`;`phi:kname->num`;`rho:num->V`;`r:source_calls`;
    `d:num`;`Gamma:kexpr list`;`rule_take(LENGTH(source_lfpParams D))(margs:kexpr list)`;`SND(cmp:klevel list#kexpr list)`]
    SOURCE_LFP_COMMON_PARAMETER_COMPARE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_COMPARE_TAKE_DROP];ASM_REWRITE_TAC[]]);;
let source_fire_parameter_frame_theorems=["SOURCE_FIRE_CASE3_PARAMETER_FRAME",SOURCE_FIRE_CASE3_PARAMETER_FRAME];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FIRE PARAMETER FRAME VERIFIED] %s\n%!" name)source_fire_parameter_frame_theorems;;
