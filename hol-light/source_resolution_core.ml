(* The actual weak-head core preserves support through beta, iota, let and
   projection. Stored RHS/head obligations are explicit until installation. *)
open Con_leche;;
open Source_resolution_projection;;
let SOURCE_CORE_IOTA_TAIL_RESOLVES = prove
 (`!support env r mode cheap d f a v. source_resolutionCalls support env r /\
   source_resolutionRules support env /\ source_resolutionInstalledHeads support env /\
   source_constsResolve support f /\ source_constsResolve support a /\
   source_coreIotaTail mode r env cheap d f a=INR v ==> source_constsResolve support v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CORE_IOTA_TAIL;SOURCE_BIND_SUCCESS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))) THEN
  SUBGOAL_THEN `source_constsResolve support(EApp f a)` ASSUME_TAC THENL [ASM_REWRITE_TAC[SOURCE_CONSTS_RESOLVE];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `step:kexpr option`(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `out:kexpr` SUBST_ALL_TAC)(ISPEC `step:kexpr option`(cases "option")) THEN
  REWRITE_TAC[injectivity "sum"] THEN ASM_MESON_TAC[SOURCE_RESOLUTION_CALLS;SOURCE_RUN_IOTA_RESOLVES]);;
let SOURCE_CORE_APP_RESOLVES = prove
 (`!support env r mode cheap d f a v. source_resolutionCalls support env r /\
   source_resolutionRules support env /\ source_resolutionInstalledHeads support env /\
   source_constsResolve support f /\ source_constsResolve support a /\
   source_whnfCoreApp mode r env cheap d f a=INR v ==> source_constsResolve support v`,
  REPEAT GEN_TAC THEN STRUCT_CASES_THEN SUBST_ALL_TAC(ISPEC `f:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_CORE_APP_TAIL_REFERENCE] THEN
  TRY(MESON_TAC[SOURCE_CORE_IOTA_TAIL_RESOLVES] THEN NO_TAC) THEN
  REWRITE_TAC[SOURCE_CONSTS_RESOLVE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_constsResolve support(source_inst1 a 0 a1)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_RESOLVE_INSTANTIATE THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_RESOLUTION_CALLS]);;
let SOURCE_CORE_APPLICATION_RESOLVES = prove
 (`!support env r mode cheap d f a v. source_resolutionCalls support env r /\
   source_resolutionRules support env /\ source_resolutionInstalledHeads support env /\
   source_constsResolve support(EApp f a) /\ source_whnfCoreBody mode r env cheap d(EApp f a)=INR v ==>
   source_constsResolve support v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CONSTS_RESOLVE;SOURCE_WHNF_CORE_BODY;SOURCE_BIND_SUCCESS] THEN
  STRIP_TAC THEN ASM_MESON_TAC[SOURCE_RESOLUTION_CALLS;SOURCE_CORE_APP_RESOLVES]);;
let SOURCE_CORE_LET_RESOLVES = prove
 (`!support env r mode cheap d A v body out. source_resolutionCalls support env r /\
   source_constsResolve support(ELet A v body) /\ source_whnfCoreBody mode r env cheap d(ELet A v body)=INR out ==>
   source_constsResolve support out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CONSTS_RESOLVE;SOURCE_WHNF_CORE_BODY] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_constsResolve support(source_inst1 v 0 body)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_RESOLVE_INSTANTIATE THEN ASM_REWRITE_TAC[];ASM_MESON_TAC[SOURCE_RESOLUTION_CALLS]]);;
let SOURCE_CORE_BODY_RESOLVES = prove
 (`!support env r mode cheap d e v. source_resolutionCalls support env r /\
   source_resolutionRules support env /\ source_resolutionInstalledHeads support env /\ source_constsResolve support e /\
   source_whnfCoreBody mode r env cheap d e=INR v ==> source_constsResolve support v`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THENL
   [REWRITE_TAC[SOURCE_WHNF_CORE_BODY;SOURCE_FAIL;distinctness "sum"];
    REWRITE_TAC[SOURCE_WHNF_CORE_BODY;injectivity "sum"] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_WHNF_CORE_BODY;injectivity "sum"] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_WHNF_CORE_BODY;injectivity "sum"] THEN MESON_TAC[];
    MESON_TAC[SOURCE_CORE_APPLICATION_RESOLVES];
    REWRITE_TAC[SOURCE_WHNF_CORE_BODY;injectivity "sum"] THEN MESON_TAC[];
    REWRITE_TAC[SOURCE_WHNF_CORE_BODY;injectivity "sum"] THEN MESON_TAC[];
    MESON_TAC[SOURCE_CORE_LET_RESOLVES];
    REWRITE_TAC[SOURCE_WHNF_CORE_BODY;injectivity "sum"] THEN MESON_TAC[];
    MESON_TAC[SOURCE_CORE_PROJECTION_RESOLVES]]);;
let source_resolution_core_theorems=[
 "SOURCE_CORE_IOTA_TAIL_RESOLVES",SOURCE_CORE_IOTA_TAIL_RESOLVES;
 "SOURCE_CORE_APP_RESOLVES",SOURCE_CORE_APP_RESOLVES;
 "SOURCE_CORE_APPLICATION_RESOLVES",SOURCE_CORE_APPLICATION_RESOLVES;
 "SOURCE_CORE_LET_RESOLVES",SOURCE_CORE_LET_RESOLVES;
 "SOURCE_CORE_BODY_RESOLVES",SOURCE_CORE_BODY_RESOLVES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESOLUTION CORE VERIFIED] %s\n%!" name)source_resolution_core_theorems;;
