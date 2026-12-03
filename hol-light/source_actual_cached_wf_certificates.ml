(* The literal div/mod certificate loop uses the original four-slot
   application, then equality, then the remaining certificates. False
   retains the returned state; errors propagate through the same binds. *)
open Con_leche;;
open Source_actual_cached_knot;;
open Source_actual_cached_wf_types;;
open Source_cached_calls;;
open Source_cached_control;;
open Source_cached_call_composition;;
open Source_cached_comparison_lists;;
open Source_cached_bulk_step_joins;;
open Source_cached_memo_lanes;;
open Source_cached_invariant;;
open Source_fuel_run_composition;;
open Source_nat_wf_checks;;
open Source_nat_wf_statements;;
open Source_nat_wf_fragment;;
open Source_nat_wf_context;;
open Source_nat_wf_applied;;
open Source_nat_substitution;;
open Source_constants;;
open Source_syntax;;
open Source_io;;
open Source_defeq_body;;
open Source_inference;;
open Source_lambda;;
let SOURCE_ACTUAL_WF_APPLIED_FRAME = prove
 (`!proof hyps.source_fvarRange proof=0 /\ source_bvarBound proof=0 /\
   ALL(source_frame 2)hyps ==> source_frame 4(source_divModCertApplied proof hyps)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame 4(EApp(EApp proof(EFVar 0(EConst natName [])))(EFVar 1(EConst natName [])))`
   ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_WF_APPLIED_BASE];ALL_TAC] THEN
  MP_TAC(ISPEC `hyps:kexpr list`(cases "list")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
   (X_CHOOSE_THEN `h1:kexpr`(X_CHOOSE_THEN `tail1:kexpr list` SUBST_ALL_TAC))) THENL
   [ASM_REWRITE_TAC[SOURCE_WF_APPLIED;LET_DEF;LET_END_DEF];ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ALL]) THEN
  SUBGOAL_THEN `source_frame 4(EFVar 2 h1)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_WF_FVAR_FRAME THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;ALL_TAC] THEN
  MP_TAC(ISPEC `tail1:kexpr list`(cases "list")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
   (X_CHOOSE_THEN `h2:kexpr`(X_CHOOSE_THEN `tail2:kexpr list` SUBST_ALL_TAC))) THENL
   [ASM_REWRITE_TAC[SOURCE_WF_APPLIED_ONE;SOURCE_FRAME_APP];ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ALL]) THEN
  SUBGOAL_THEN `source_frame 4(EFVar 3 h2)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_WF_FVAR_FRAME THEN CONJ_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV;
      MATCH_MP_TAC SOURCE_WF_FRAME_MONO THEN EXISTS_TAC `2` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV];ALL_TAC] THEN
  MP_TAC(ISPEC `tail2:kexpr list`(cases "list")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
   (X_CHOOSE_THEN `h3:kexpr`(X_CHOOSE_THEN `tail3:kexpr list` SUBST_ALL_TAC))) THEN
  ASM_REWRITE_TAC[SOURCE_WF_APPLIED;LET_DEF;LET_END_DEF;SOURCE_FRAME_APP]);;
let SOURCE_ACTUAL_WF_CERTIFICATE_FRAMES = prove
 (`!fe c value stmt proof.MEM c source_natWfNames /\
   MEM stmt(source_divModCertStmts c) /\ source_frame 0 value /\
   source_indexedDivModCertGuard fe c value(FST stmt)(SND stmt)proof ==>
   source_frame 4(source_divModCertApplied(source_substConstAll c value proof)
    (MAP(source_substConst0 c value)(FST stmt))) /\
   source_frame 4(source_substConst0 c value(SND stmt))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`c:kname`;`stmt:kexpr list#kexpr`]SOURCE_WF_STATEMENT_SHAPES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame 2 value` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_WF_FRAME_MONO;ARITH_RULE `0<=2`];ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_ACTUAL_WF_APPLIED_FRAME THEN
    ASM_MESON_TAC[SOURCE_INDEXED_WF_CERT_GUARD;LET_DEF;LET_END_DEF;SOURCE_HAS_FVAR;
     ALL_MAP;o_DEF;GSYM ALL_MEM;SOURCE_SUBST_CONST0_FRAME];
    ASM_MESON_TAC[SOURCE_SUBST_CONST0_FRAME;SOURCE_WF_FRAME_MONO;ARITH_RULE `2<=4`]]);;
let SOURCE_ACTUAL_CACHED_WF_CERTIFICATES = new_recursive_definition list_RECURSION
 `(!fuel mode fe c value proofs.source_actualCachedWfCertificates [] fuel mode fe c value proofs=
    source_cachedPure(proofs=[])) /\
  (!stmt rest fuel mode fe c value proofs.
   source_actualCachedWfCertificates(CONS stmt rest)fuel mode fe c value proofs=
   match proofs with [] -> source_cachedPure F | CONS proof prest ->
    if source_indexedDivModCertGuard fe c value(FST stmt)(SND stmt)proof then
     source_cachedBind(source_cachedCallInfer(source_actualCachedKnot fuel mode fe)4
      (source_divModCertApplied(source_substConstAll c value proof)
       (MAP(source_substConst0 c value)(FST stmt))))(\ty.
     source_cachedBind(source_cachedCallDefeq(source_actualCachedKnot fuel mode fe)4 ty
      (source_substConst0 c value(SND stmt)))(\ok.
      if ok then source_actualCachedWfCertificates rest fuel mode fe c value prest
      else source_cachedPure F)) else source_cachedPure F)`;;
let SOURCE_ORIGINAL_WF_CERTIFICATES_MONOTONE = prove
 (`!statements mode env c value proofs.source_fuelMonotone
   (\fuel.source_checkDivModCerts(source_pureKnot mode fuel)env c value statements proofs)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_WF_CHECK_CERTS;SOURCE_FUEL_MONOTONE_PURE];ALL_TAC] THEN
  MP_TAC(ISPEC `proofs:kexpr list`(cases "list")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
   (X_CHOOSE_THEN `proof:kexpr`(X_CHOOSE_THEN `prest:kexpr list` SUBST1_TAC))) THENL
   [REWRITE_TAC[SOURCE_WF_CHECK_CERTS;SOURCE_FUEL_MONOTONE_PURE];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_WF_CHECK_CERTS] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[SOURCE_FUEL_MONOTONE_PURE] THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN CONJ_TAC THENL
   [MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE];ALL_TAC] THEN
  X_GEN_TAC `ty:kexpr` THEN MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN CONJ_TAC THENL
   [MESON_TAC[SOURCE_KNOT_BINARY_FAMILY_MONOTONE];ALL_TAC] THEN
  X_GEN_TAC `ok:bool` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_FUEL_MONOTONE_PURE]);;
let SOURCE_ACTUAL_CACHED_WF_CERTIFICATES_SIMULATION = prove
 (`!statements fuel mode env fe c value proofs st answer next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   MEM c source_natWfNames /\ source_frame 0 value /\
   ALL(\stmt.MEM stmt(source_divModCertStmts c))statements /\ source_cachedOK mode env st /\
   source_actualCachedWfCertificates statements fuel mode fe c value proofs st=INR(answer,next) ==>
   source_cachedOK mode env next /\ source_fuelRuns
    (\originalFuel.source_checkDivModCerts(source_pureKnot mode originalFuel)env c value statements proofs)answer`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_WF_CERTIFICATES;SOURCE_CACHED_PURE_RUN;
      SOURCE_WF_CHECK_CERTS;SOURCE_FUEL_RUNS_PURE] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `proofs:kexpr list`(cases "list")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
   (X_CHOOSE_THEN `proof:kexpr`(X_CHOOSE_THEN `prest:kexpr list` SUBST_ALL_TAC))) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_WF_CERTIFICATES;SOURCE_CACHED_PURE_RUN;
     SOURCE_WF_CHECK_CERTS;SOURCE_FUEL_RUNS_PURE];ALL_TAC] THEN
  SUBGOAL_THEN `source_indexedDivModCertGuard fe c value(FST h)(SND h)proof=
   source_divModCertGuard env c value(FST h)(SND h)proof` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_INDEXED_WF_GUARDS];ALL_TAC] THEN
  ASM_CASES_TAC `source_indexedDivModCertGuard fe c value(FST h)(SND h)proof` THENL
   [ALL_TAC;
    SUBGOAL_THEN `answer=F /\ next=st` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_WF_CERTIFICATES;SOURCE_CACHED_PURE_RUN];
      ASM_REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_WF_CHECK_CERTS] THEN MESON_TAC[]]] THEN
  SUBGOAL_THEN `?ty ok s1 s2.
   source_cachedCallInfer(source_actualCachedKnot fuel mode fe)4
    (source_divModCertApplied(source_substConstAll c value proof)(MAP(source_substConst0 c value)(FST h)))st=INR(ty,s1) /\
   source_cachedCallDefeq(source_actualCachedKnot fuel mode fe)4 ty(source_substConst0 c value(SND h))s1=INR(ok,s2) /\
   (if ok then source_actualCachedWfCertificates t fuel mode fe c value prest
    else source_cachedPure F)s2=INR(answer,next)`
   (X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `ok:bool`
    (X_CHOOSE_THEN `s1:source_cached_state`(X_CHOOSE_THEN `s2:source_cached_state` STRIP_ASSUME_TAC)))) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_WF_CERTIFICATES;SOURCE_CACHED_BIND_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame 4(source_divModCertApplied(source_substConstAll c value proof)
    (MAP(source_substConst0 c value)(FST h))) /\
   source_frame 4(source_substConst0 c value(SND h))` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_WF_CERTIFICATE_FRAMES];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s1 /\ source_frame 4 ty /\
   source_fuelRuns(\f.source_call_infer(source_pureKnot mode f)env 4
    (source_divModCertApplied(source_substConstAll c value proof)
     (MAP(source_substConst0 c value)(FST h))))ty` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_KNOT_SIMULATION;SOURCE_CACHED_INFER_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s2 /\
   source_fuelRuns(\f.source_call_defeq(source_pureKnot mode f)env 4 ty
    (source_substConst0 c value(SND h)))ok` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_KNOT_SIMULATION;SOURCE_CACHED_DEFEQ_RUN_LOCAL];ALL_TAC] THEN
  ASM_CASES_TAC `ok:bool` THENL
   [SUBGOAL_THEN `source_cachedOK mode env next /\ source_fuelRuns
     (\f.source_checkDivModCerts(source_pureKnot mode f)env c value t prest)answer`
     STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `?f.
     source_call_infer(source_pureKnot mode f)env 4
      (source_divModCertApplied(source_substConstAll c value proof)
       (MAP(source_substConst0 c value)(FST h)))=INR ty /\
     source_call_defeq(source_pureKnot mode f)env 4 ty(source_substConst0 c value(SND h))=INR T /\
     source_checkDivModCerts(source_pureKnot mode f)env c value t prest=INR answer` MP_TAC THENL
     [MATCH_MP_TAC SOURCE_FUEL_RUNS_THREE THEN
      ASM_MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE;
       SOURCE_KNOT_BINARY_FAMILY_MONOTONE;SOURCE_ORIGINAL_WF_CERTIFICATES_MONOTONE];
      ASM_REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_WF_CHECK_CERTS;SOURCE_BIND_SUCCESS] THEN MESON_TAC[]];
    SUBGOAL_THEN `answer=F /\ next=s2` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_CACHED_PURE_RUN];ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `?f.
     source_call_infer(source_pureKnot mode f)env 4
      (source_divModCertApplied(source_substConstAll c value proof)
       (MAP(source_substConst0 c value)(FST h)))=INR ty /\
     source_call_defeq(source_pureKnot mode f)env 4 ty(source_substConst0 c value(SND h))=INR F` MP_TAC THENL
     [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
      ASM_MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE;
       SOURCE_KNOT_BINARY_FAMILY_MONOTONE];
      ASM_REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_WF_CHECK_CERTS;SOURCE_BIND_SUCCESS] THEN MESON_TAC[]]]);;
let SOURCE_ACTUAL_CACHED_WF_SELECTED_CERTIFICATES = prove
 (`!ps fuel mode env fe c value st answer next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   MEM c source_natWfNames /\ source_frame 0 value /\ source_cachedOK mode env st /\
   source_actualCachedWfCertificates(source_divModCertStmts c)fuel mode fe c value
    (source_divModCertProofs ps c)st=INR(answer,next) ==>
   source_cachedOK mode env next /\ source_fuelRuns
    (\f.source_checkDivModCerts(source_pureKnot mode f)env c value
      (source_divModCertStmts c)(source_divModCertProofs ps c))answer`,
  MESON_TAC[SOURCE_ACTUAL_CACHED_WF_CERTIFICATES_SIMULATION;GSYM ALL_MEM]);;
let source_actual_cached_wf_certificates_theorems=[
 "SOURCE_ACTUAL_WF_APPLIED_FRAME",SOURCE_ACTUAL_WF_APPLIED_FRAME;
 "SOURCE_ACTUAL_WF_CERTIFICATE_FRAMES",SOURCE_ACTUAL_WF_CERTIFICATE_FRAMES;
 "SOURCE_ORIGINAL_WF_CERTIFICATES_MONOTONE",SOURCE_ORIGINAL_WF_CERTIFICATES_MONOTONE;
 "SOURCE_ACTUAL_CACHED_WF_CERTIFICATES_SIMULATION",SOURCE_ACTUAL_CACHED_WF_CERTIFICATES_SIMULATION;
 "SOURCE_ACTUAL_CACHED_WF_SELECTED_CERTIFICATES",SOURCE_ACTUAL_CACHED_WF_SELECTED_CERTIFICATES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED WF CERTIFICATES VERIFIED] %s\n%!" name)source_actual_cached_wf_certificates_theorems;;
