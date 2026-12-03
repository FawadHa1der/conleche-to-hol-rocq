(* The guarded proposition case supplies all argument fits through the
   actually executed inference/definitional-equality checks, even at point
   constructor values. It also retains the exact level/parameter/index guards. *)
open Con_leche;;
open Source_declared_certified_fit;;
let SOURCE_FIRE_CASE3_DECLARED_FIT = prove
 (`!S cval env phi rho base d Gamma mode r cv mI rP rl cvj cj np nf us usj args margs cmp fs body.
   GradedEnvModel S env cval /\ source_callsSound S cval env phi r /\
   Env_find env cj=SOME(CICtor cvj np nf) /\ source_closedWithParams(cv_lparams cvj)(cv_type cvj) /\
   LENGTH usj=LENGTH(cv_lparams cvj) /\ cv_type cvj=source_mkPis fs body /\ LENGTH margs=LENGTH fs /\
   LENGTH Gamma=d /\ GSat S cval env Gamma phi rho /\ ALL(source_iotaGood S cval env phi d Gamma rho)margs /\
   cmp=source_recFireComparands rl(cv_lparams cv)us(cv_lparams cvj)args rP /\
   source_verifiedChecks mode /\ source_iotaCase3 env rl cvj(FST cmp) /\
   source_fireCheck mode r env d cv mI rP rl cvj us usj args margs=INR T ==>
   Level_substFn phi(cv_lparams cvj)usj=Level_substFn phi(cv_lparams cvj)(FST cmp) /\
   source_defEqList r env d(rule_take(rr_ctorParams rl)margs)(SND cmp)=INR T /\
   source_iotaIndexOk r env d mI rP(rr_ctorParams rl)(source_instantiateLevels(cv_lparams cvj)usj(cv_type cvj))
     margs(rule_drop rP(rule_take mI args))=INR T /\
   source_spineFit S cval env(Level_substFn phi(cv_lparams cvj)usj)base fs
     (MAP(\a. interp S cval env(source_readAt d a)phi rho)margs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_FIRE_CHECK_CASE3_SUCCESS)))SOURCE_FIRE_CHECK_CASE3_SUCCESS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC SOURCE_EQUIV_SUBST_FUNCTION THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_spineFit S cval env(Level_substFn phi(cv_lparams cvj)usj)rho fs
     (MAP(\a. interp S cval env(source_readAt d a)phi rho)margs)` ASSUME_TAC THENL
   [MP_TAC(SPECL(List.map(vsubst[`cj:kname`,`n:kname`;`CICtor cvj np nf`,`ci:constant_info`;
       `usj:klevel list`,`us:klevel list`;`margs:kexpr list`,`args:kexpr list`])
      (fst(strip_forall(concl SOURCE_DECLARED_CERTIFIED_SPINE_FIT))))SOURCE_DECLARED_CERTIFIED_SPINE_FIT) THEN
    REWRITE_TAC[toConstantVal] THEN ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN MATCH_ACCEPT_TAC];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_CLOSED_LITERAL_SPINE_BASE THEN MAP_EVERY EXISTS_TAC[`body:kexpr`;`rho:num->V`] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `source_closedWithParams(cv_lparams cvj)(cv_type cvj)` THEN
  ASM_REWRITE_TAC[SOURCE_CLOSED_WITH_PARAMS] THEN MESON_TAC[]);;
let source_fire_case3_fit_theorems=["SOURCE_FIRE_CASE3_DECLARED_FIT",SOURCE_FIRE_CASE3_DECLARED_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FIRE CASE3 FIT VERIFIED] %s\n%!" name)source_fire_case3_fit_theorems;;
