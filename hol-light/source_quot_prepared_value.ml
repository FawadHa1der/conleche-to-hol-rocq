(* A prepared quotient major agrees also at the proof point. The required
   grading in that case is derived from the source's actual full checks. *)
open Con_leche;;
open Set_model_quot;;
open Source_quot_prepared_fire;;
open Source_quot_certificate_spine;;
open Source_quot_lift;;
open Source_reduction;;
let SOURCE_QUOT_EQUIV_SINGLE_LEVEL = prove
 (`!us u phi. uc_equivList us[u]=SOME T ==>
   ?u'. us=[u'] /\ Level_eval phi u'=Level_eval phi u`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`us:klevel list`;`[u:klevel]`]UC_EQUIVLIST_SOUND) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th->let e=SPEC `phi:kname->num` th in ASSUME_TAC e THEN MP_TAC(AP_TERM `LENGTH:num list->num` e)) THEN
  REWRITE_TAC[LENGTH_MAP;LENGTH;LENGTH_EQ_CONS;LENGTH_EQ_NIL] THEN
  DISCH_THEN(X_CHOOSE_THEN `u':klevel`(X_CHOOSE_THEN `tail:klevel list` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `u':klevel` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[MAP;injectivity "list"]);;
let SOURCE_QUOT_PREPARED_VALUE = prove
 (`!S cval r env phi d Gamma rho mode u v us A R D f h major A' R' a.
   SetTheory S /\ GradedEnvModel S env cval /\ QuotInterpretation S env cval /\ source_verifiedChecks mode /\
   (!e ty. source_call_infer r env d e=INR ty ==> source_fullClaim S cval env phi d e ty) /\
   (!x y. source_call_defeq r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
   GSat S cval env Gamma phi rho /\ source_iotaGood S cval env phi d Gamma rho major /\
   source_iotaGood S cval env phi d Gamma rho(mkAppN(EConst quotMkName us)[A';R';a]) /\
   GradedDenoted S cval env(source_readAt d major)phi rho /\
   st_mem S(interp S cval env(source_readAt d major)phi rho)
     (c_quotSet(st_core S)(Level_eval phi u)(interp S cval env(source_readAt d A)phi rho)(interp S cval env(source_readAt d R)phi rho)) /\
   source_redClaim S cval env phi d major(mkAppN(EConst quotMkName us)[A';R';a]) /\
   source_fireCheck mode r env d(toConstantVal q_liftRaw)5 5 source_quotLiftRule(toConstantVal q_mkRaw)
     [u;v]us[A;R;D;f;h;major][A';R';a]=INR T ==>
   GradedDenoted S cval env(source_readAt d(mkAppN(EConst quotMkName us)[A';R';a]))phi rho /\
   interp S cval env(source_readAt d major)phi rho =
     interp S cval env(source_readAt d(mkAppN(EConst quotMkName us)[A';R';a]))phi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `interp S cval env(source_readAt d major)phi rho=st_pt S` THENL
   [ALL_TAC;
    MATCH_MP_TAC SOURCE_RED_AT THEN EXISTS_TAC `Gamma:kexpr list` THEN ASM_MESON_TAC[SOURCE_IOTA_GOOD]] THEN
  SUBGOAL_THEN `Env_find env quotName=SOME q_raw /\ Env_find env quotMkName=SOME q_mkRaw` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[QUOT_INTERPRETATION];ALL_TAC] THEN
  SUBGOAL_THEN `Level_eval phi u=0` ASSUME_TAC THENL
   [ASM_MESON_TAC[QUOT_POSITIVE_MEMBER_NOT_POINT];ALL_TAC] THEN
  SUBGOAL_THEN `source_iotaCase3 env source_quotLiftRule(toConstantVal q_mkRaw)[u]` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_QUOT_CASE3_FALSE_NONZERO];ALL_TAC] THEN
  SUBGOAL_THEN `uc_equivList us[u]=SOME T /\
   source_iotaCertsFull[A';R';a]r env d(source_instantiateLevels[uParamName]us q_mkType)=INR T`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_QUOT_LIFT_PREPARED_CERTIFICATES];ALL_TAC] THEN
  MP_TAC(SPECL[`us:klevel list`;`u:klevel`;`phi:kname->num`]SOURCE_QUOT_EQUIV_SINGLE_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `u':klevel` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `us:klevel list=[u']` THEN DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `ALL(source_iotaGood S cval env phi d Gamma rho)[A';R';a]` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_QUOT_GOOD_SPINE];ALL_TAC] THEN
  SUBGOAL_THEN `source_iotaCertsFull[A';R';a]r env d(source_quotMkTy u')=INR T` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_QUOT_MK_TY];ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_QUOT_MK_CERTIFICATE_GRADED THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`Gamma:kexpr list`] THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC SOURCE_QUOT_MK_CERTIFICATE_POINT THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`Gamma:kexpr list`] THEN ASM_REWRITE_TAC[]]);;
let source_quot_prepared_value_theorems = [
 "SOURCE_QUOT_EQUIV_SINGLE_LEVEL",SOURCE_QUOT_EQUIV_SINGLE_LEVEL;
 "SOURCE_QUOT_PREPARED_VALUE",SOURCE_QUOT_PREPARED_VALUE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE QUOT PREPARED VALUE VERIFIED] %s\n%!" name)source_quot_prepared_value_theorems;;
