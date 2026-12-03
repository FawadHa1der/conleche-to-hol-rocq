(* Executed guarded firing certificates determine the concrete installed
   constructor injection, with both fitted stored parameter and field rows.
   Proposition-valued constructor applications need no nonpoint assumption. *)
open Con_leche;;
open Source_literal_ctor_computation;;
open Source_fire_case3_fit;;
open Source_rule_split;;
let SOURCE_FIRE_CASE3_CTOR_COMPUTATION = prove
 (`!S D m j cv nf us cval env phi ps rawfs body fs mode r d Gamma rho rcv mI rp rl rus args margs cmp values xs.
   SetTheory S /\ GradedEnvModel S env cval /\ source_callsSound S cval env phi r /\
   source_lfpFormerRecord S D env cval /\ source_lfpCtorValues S D cval env /\
   source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\ source_lfpCtorUniform D cv /\
   source_lfpCtorCanonicalSupport D cv /\ source_lfpCtorParamLaw S D cv cval env /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_nameNodup(source_lfpLparams D) /\ LENGTH us=LENGTH(source_lfpLparams D) /\
   cv_type cv=source_mkPis(APPEND ps rawfs)body /\ LENGTH ps=LENGTH(source_lfpParams D) /\ LENGTH rawfs=nf /\
   m<source_lfpMembers D /\ source_nthOption(source_lfpFields D m)j=SOME fs /\
   source_nthOption(source_lfpCtorNames D m)j=SOME(cv_name cv) /\
   Env_find env(cv_name cv)=SOME(CICtor cv(LENGTH(source_lfpParams D))nf) /\
   LENGTH margs=LENGTH(APPEND ps rawfs) /\ LENGTH Gamma=d /\ GSat S cval env Gamma phi rho /\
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
  SUBGOAL_THEN `cv_lparams cv=source_lfpLparams D /\ source_closedWithParams(cv_lparams cv)(cv_type cv)`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_LFP_CTOR_PARAM_LAW;SOURCE_LFP_CTOR_RAW_SYNTAX];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(values:V list)=LENGTH(ps:kexpr list) /\
   MAP(\a. interp S cval env(source_readAt d a)phi rho)margs=APPEND values xs` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL[`margs:kexpr list`;`LENGTH(source_lfpParams D)`;`nf:num`]SOURCE_RULE_SPLIT_COUNTS) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[LENGTH_APPEND];STRIP_TAC] THEN
    ASM_REWRITE_TAC[LENGTH_MAP;GSYM MAP_APPEND];ALL_TAC] THEN
  SUBGOAL_THEN `source_spineFit S cval env(Level_substFn phi(source_lfpLparams D)us)
    (\i. st_empty S)(APPEND ps rawfs)(APPEND values xs)` ASSUME_TAC THENL
   [MP_TAC(SPECL(List.map(vsubst[`rp:num`,`rP:num`;`rcv:constant_val`,`cv:constant_val`;
      `cv:constant_val`,`cvj:constant_val`;`rus:klevel list`,`us:klevel list`;`us:klevel list`,`usj:klevel list`;
      `APPEND(ps:kexpr list)rawfs`,`fs:kexpr list`;`\i:num. st_empty S`,`base:num->V`;
      `cv_name cv`,`cj:kname`;`LENGTH(source_lfpParams D)`,`np:num`])
      (fst(strip_forall(concl SOURCE_FIRE_CASE3_DECLARED_FIT))))SOURCE_FIRE_CASE3_DECLARED_FIT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];ASM_REWRITE_TAC[] THEN MESON_TAC[]];ALL_TAC] THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_LFP_LITERAL_CTOR_FITS)))SOURCE_LFP_LITERAL_CTOR_FITS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_LFP_LITERAL_CTOR_VALUE)))SOURCE_LFP_LITERAL_CTOR_VALUE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(MP_TAC o SPEC `rho:num->V`)] THEN
  ASM_REWRITE_TAC[]);;
let source_fire_constructor_computation_theorems=["SOURCE_FIRE_CASE3_CTOR_COMPUTATION",SOURCE_FIRE_CASE3_CTOR_COMPUTATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FIRE CONSTRUCTOR COMPUTATION VERIFIED] %s\n%!" name)source_fire_constructor_computation_theorems;;
