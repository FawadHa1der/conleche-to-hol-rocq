(* The actually executed guarded firing certificates now supply the
   stored common-parameter fit, including point-valued constructor majors. *)
open Con_leche;;
open Source_fire_case3_fit;;
open Source_stored_raw_parameter_fit;;
open Source_rule_split;;
let SOURCE_FIRE_CASE3_STORED_PARAMETERS = prove
 (`!S D cval env phi rho d Gamma mode r cv mI rp rl cvj cj np nf us usj args margs cmp ps fs body.
   GradedEnvModel S env cval /\ source_callsSound S cval env phi r /\
   Env_find env cj=SOME(CICtor cvj np nf) /\ source_closedWithParams(cv_lparams cvj)(cv_type cvj) /\
   source_lfpCtorParamLaw S D cvj cval env /\ LENGTH ps=LENGTH(source_lfpParams D) /\
   LENGTH usj=LENGTH(cv_lparams cvj) /\ cv_type cvj=source_mkPis(APPEND ps fs)body /\
   LENGTH margs=LENGTH(APPEND ps fs) /\
   LENGTH Gamma=d /\ GSat S cval env Gamma phi rho /\ ALL(source_iotaGood S cval env phi d Gamma rho)margs /\
   cmp=source_recFireComparands rl(cv_lparams cv)us(cv_lparams cvj)args rp /\
   source_verifiedChecks mode /\ source_iotaCase3 env rl cvj(FST cmp) /\
   source_fireCheck mode r env d cv mI rp rl cvj us usj args margs=INR T ==>
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(cv_lparams cvj)usj)
    (\i. st_empty S)(source_lfpParams D)
    (MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_take(LENGTH(source_lfpParams D))margs))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_spineFit S cval env(Level_substFn phi(cv_lparams cvj)usj)(\i. st_empty S)(APPEND ps fs)
    (MAP(\a. interp S cval env(source_readAt d a)phi rho)margs)` ASSUME_TAC THENL
   [MP_TAC(SPECL(List.map(vsubst[`rp:num`,`rP:num`;`APPEND(ps:kexpr list)fs`,`fs:kexpr list`;`\i:num. st_empty S`,`base:num->V`])
      (fst(strip_forall(concl SOURCE_FIRE_CASE3_DECLARED_FIT))))SOURCE_FIRE_CASE3_DECLARED_FIT) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;MESON_TAC[]];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`cvj:constant_val`;`cval:kname->(kname->num)->V`;
    `env:kenv`;`Level_substFn phi(cv_lparams cvj)usj`;`ps:kexpr list`;`fs:kexpr list`;`body:kexpr`;
    `MAP(\a. interp S cval env(source_readAt d a)phi rho)(margs:kexpr list)`]SOURCE_LFP_RAW_COMMON_PARAMETERS) THEN
  ASM_REWRITE_TAC[GSYM SOURCE_RULE_TAKE;GSYM RULE_MAP_TAKE]);;
let source_fire_stored_parameters_theorems=["SOURCE_FIRE_CASE3_STORED_PARAMETERS",SOURCE_FIRE_CASE3_STORED_PARAMETERS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FIRE STORED PARAMETERS VERIFIED] %s\n%!" name)source_fire_stored_parameters_theorems;;
