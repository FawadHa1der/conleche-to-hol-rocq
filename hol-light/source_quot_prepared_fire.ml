(* The actual Quot.lift fire check does not inspect the original major.
   Constructor certificates are retained after major preparation. *)
open Con_leche;;
open Source_iota;;
open Source_quot_fire;;
let SOURCE_QUOT_LIFT_FIRE_MAJOR = prove
 (`!mode r env d u v us A R D f h major other margs.
   source_fireCheck mode r env d(toConstantVal q_liftRaw)5 5 source_quotLiftRule(toConstantVal q_mkRaw)
     [u;v]us[A;R;D;f;h;major]margs =
   source_fireCheck mode r env d(toConstantVal q_liftRaw)5 5 source_quotLiftRule(toConstantVal q_mkRaw)
     [u;v]us[A;R;D;f;h;other]margs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FIRE_CHECK;SOURCE_QUOT_LIFT_COMPARANDS;LET_DEF;LET_END_DEF;
    SOURCE_IOTA_INDEX_OK]);;
let SOURCE_QUOT_LIFT_PREPARED_CERTIFICATES = prove
 (`!mode r env d u v us A R D f h major A' R' a.
   source_verifiedChecks mode /\ source_iotaCase3 env source_quotLiftRule(toConstantVal q_mkRaw)[u] /\
   source_fireCheck mode r env d(toConstantVal q_liftRaw)5 5 source_quotLiftRule(toConstantVal q_mkRaw)
     [u;v]us[A;R;D;f;h;major][A';R';a]=INR T ==>
   uc_equivList us[u]=SOME T /\
   source_iotaCertsFull[A';R';a]r env d(source_instantiateLevels[uParamName]us q_mkType)=INR T`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`mode:source_mode`;`r:source_calls`;`env:kenv`;`d:num`;`toConstantVal q_liftRaw`;`5`;`5`;
    `source_quotLiftRule`;`toConstantVal q_mkRaw`;`[u:klevel;v]`;`us:klevel list`;
    `[A:kexpr;R;D;f;h;major]`;`[A':kexpr;R';a]`;`([u:klevel],[A:kexpr;R])`]SOURCE_FIRE_CHECK_CASE3_SUCCESS) THEN
  ASM_REWRITE_TAC[SOURCE_QUOT_LIFT_COMPARANDS;FST;SND] THEN
  REWRITE_TAC[q_mkRaw;toConstantVal;cv_lparams;cv_type] THEN MESON_TAC[]);;
let SOURCE_QUOT_LIFT_PREPARED_FIRE_GUARD = prove
 (`!S cval mode r env phi d Gamma rho u v u' A R D f h major A' R' a.
   SetTheory S /\ GradedEnvModel S env cval /\ Env_find env quotName=SOME q_raw /\ Env_find env quotMkName=SOME q_mkRaw /\
   source_verifiedChecks mode /\
   (!e ty. source_call_infer r env d e=INR ty ==> source_fullClaim S cval env phi d e ty) /\
   (!x y. source_call_defeq r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
   GSat S cval env Gamma phi rho /\ ALL(source_iotaGood S cval env phi d Gamma rho)[A';R';a] /\
   source_fireCheck mode r env d(toConstantVal q_liftRaw)5 5 source_quotLiftRule(toConstantVal q_mkRaw)
     [u;v][u'][A;R;D;f;h;major][A';R';a]=INR T ==>
   ~(Level_eval phi u=0) \/ (Level_eval phi u'=Level_eval phi u /\
    st_mem S(interp S cval env(source_readAt d A')phi rho)(st_typeU S(Level_eval phi u')) /\
    st_mem S(interp S cval env(source_readAt d R')phi rho)(c_relSpace(st_core S)(interp S cval env(source_readAt d A')phi rho)) /\
    st_mem S(interp S cval env(source_readAt d a)phi rho)(interp S cval env(source_readAt d A')phi rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_QUOT_LIFT_FIRE_GUARD THEN
  MAP_EVERY EXISTS_TAC[`mode:source_mode`;`r:source_calls`;`Gamma:kexpr list`;`v:klevel`;
    `A:kexpr`;`R:kexpr`;`D:kexpr`;`f:kexpr`;`h:kexpr`] THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_QUOT_LIFT_FIRE_MAJOR]);;
let source_quot_prepared_fire_theorems = [
 "SOURCE_QUOT_LIFT_FIRE_MAJOR",SOURCE_QUOT_LIFT_FIRE_MAJOR;
 "SOURCE_QUOT_LIFT_PREPARED_CERTIFICATES",SOURCE_QUOT_LIFT_PREPARED_CERTIFICATES;
 "SOURCE_QUOT_LIFT_PREPARED_FIRE_GUARD",SOURCE_QUOT_LIFT_PREPARED_FIRE_GUARD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE QUOT PREPARED FIRE VERIFIED] %s\n%!" name)source_quot_prepared_fire_theorems;;
