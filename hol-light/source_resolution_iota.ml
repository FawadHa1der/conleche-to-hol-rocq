(* Actual major preparation and selected stored RHS application preserve
   raw support, retaining all source guards and branch order. *)
open Con_leche;;
open Source_resolution_major;;
let SOURCE_RESOLUTION_RULES = new_definition
 `source_resolutionRules support env <=> !c cv mI rP rules. Env_find env c=SOME(CIRec cv mI rP rules) ==>
   ALL(\rl. source_constsResolve support(rr_rhs rl))rules`;;
let SOURCE_RESOLUTION_INSTALLED_HEADS = new_definition
 `source_resolutionInstalledHeads support env <=> !c cv mI rP rules. Env_find env c=SOME(CIRec cv mI rP rules) ==>
   source_resolutionHeads support env rules`;;
let SOURCE_MAJOR_RAW_RESOLVES = prove
 (`!support mode r env d c rules major v. source_resolutionCalls support env r /\
   source_resolutionHeads support env rules /\ source_constsResolve support major /\
   source_majorRaw mode r env d c rules major=INR v ==> source_constsResolve support v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_MAJOR_RAW] THEN COND_CASES_TAC THEN
  ASM_MESON_TAC[SOURCE_MAJOR_CONVERSION_RESOLVES;injectivity "sum"]);;
let SOURCE_MAJOR_FALLBACK_RESOLVES = prove
 (`!support mode r env d c rules major v. source_resolutionCalls support env r /\
   source_resolutionHeads support env rules /\ source_constsResolve support major /\
   source_majorFallback mode r env d c rules major=INR v ==> source_constsResolve support v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_MAJOR_FALLBACK;SOURCE_BIND_SUCCESS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_constsResolve support x` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_RESOLUTION_CALLS];ALL_TAC] THEN
  SUBGOAL_THEN `source_constsResolve support x'` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_MAJOR_LITERAL_RESOLVES];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_MAJOR_CONVERSION_RESOLVES]);;
let SOURCE_PREPARE_MAJOR_RESOLVES = prove
 (`!support mode r env d c rules major v. source_resolutionCalls support env r /\
   source_resolutionHeads support env rules /\ source_constsResolve support major /\
   source_prepareMajor mode r env d c rules major=INR v ==> source_constsResolve support v`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  REWRITE_TAC[SOURCE_PREPARE_MAJOR_FACTORED] THEN COND_CASES_TAC THEN REWRITE_TAC[SOURCE_BIND_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `mid:kexpr`(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SUBGOAL_THEN `source_constsResolve support mid` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_MAJOR_CONVERSION_RESOLVES];ALL_TAC;
    ASM_MESON_TAC[SOURCE_MAJOR_RAW_RESOLVES];ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "sum"] THEN
  ASM_MESON_TAC[SOURCE_MAJOR_LITERAL_RESOLVES;SOURCE_MAJOR_FALLBACK_RESOLVES]);;
let SOURCE_IOTA_PREPARED_RESOLVES = prove
 (`!support env r mode c cv mI rP rules us xs major d v.
   source_resolutionRules support env /\ Env_find env c=SOME(CIRec cv mI rP rules) /\
   ALL(source_constsResolve support)xs /\ source_constsResolve support major /\
   source_iotaPrepared mode r env d cv mI rP rules us xs major=INR(SOME v) ==> source_constsResolve support v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_IOTA_PREPARED_SUCCESS] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_RESOLVE_APPS THEN REWRITE_TAC[SOURCE_RESOLVE_LEVELS;ALL_APPEND] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_RESOLUTION_RULES;SOURCE_SELECTED_RULE_STORED;ALL_MEM];
    ASM_MESON_TAC[RULE_ALL_TAKE_DROP;SOURCE_RESOLVE_ARGS]]);;
let SOURCE_RUN_IOTA_RESOLVES = prove
 (`!support env r mode d e v. source_resolutionCalls support env r /\
   source_resolutionRules support env /\ source_resolutionInstalledHeads support env /\ source_constsResolve support e /\
   source_runIota mode r env d e=INR(SOME v) ==> source_constsResolve support v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_RUN_IOTA;SOURCE_IOTA_REC_SUCCESS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_constsResolve support)(getAppArgs e)` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_RESOLVE_ARGS];ALL_TAC] THEN
  SUBGOAL_THEN `source_constsResolve support(source_nth mI(getAppArgs e))` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_RESOLVE_NTH];ALL_TAC] THEN
  SUBGOAL_THEN `source_resolutionHeads support env rules` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_RESOLUTION_INSTALLED_HEADS];ALL_TAC] THEN
  SUBGOAL_THEN `source_constsResolve support major` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_PREPARE_MAJOR_RESOLVES];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_IOTA_PREPARED_RESOLVES]);;
let source_resolution_iota_theorems=[
 "SOURCE_MAJOR_RAW_RESOLVES",SOURCE_MAJOR_RAW_RESOLVES;
 "SOURCE_MAJOR_FALLBACK_RESOLVES",SOURCE_MAJOR_FALLBACK_RESOLVES;
 "SOURCE_PREPARE_MAJOR_RESOLVES",SOURCE_PREPARE_MAJOR_RESOLVES;
 "SOURCE_IOTA_PREPARED_RESOLVES",SOURCE_IOTA_PREPARED_RESOLVES;
 "SOURCE_RUN_IOTA_RESOLVES",SOURCE_RUN_IOTA_RESOLVES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESOLUTION IOTA VERIFIED] %s\n%!" name)source_resolution_iota_theorems;;
