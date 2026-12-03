(* CoreC.etaCertI preserves the neutral guard, inference-only function
   type, reversed domain comparison and verified full-grade body check. *)
open Con_leche;;
open Source_inference;;
open Source_lambda;;
open Source_eta;;
open Source_syntax;;
open Source_frame;;
open Source_binder;;
open Source_io;;
open Source_io_app;;
open Source_cached_calls;;
open Source_cached_effect_simulation;;
open Source_cached_inference_operations;;
open Source_cached_call_composition;;
open Source_cached_comparison_lists;;
open Source_cached_proof_irrelevance;;
open Source_cached_bulk_leaf_simulation;;
open Source_cached_lambda_equality;;
open Source_fuel_run_composition;;
open Source_success_refinement;;
open Source_knot_fuel_monotone;;
open Source_refinement_certificates;;
let SOURCE_CACHED_ETA_CERT = new_definition
 `source_cachedEtaCert mode r d A body b=if source_neutral b then
   source_cachedBind(source_cachedCallIO r d b)(\tb.
    source_cachedBind(source_cachedCallWhnf r d tb)(\wtb.match wtb with
     EForall D B->source_cachedBind(source_cachedCallDefeq r d D A)(\ok.
      if ok then source_cachedBind(source_cachedInstOne body(EFVar d A)0)(\opened.
       source_cachedBind(source_cachedCallDefeq r(SUC d)opened(EApp b(EFVar d A)))(\eb.
        if eb then if source_verifiedChecks mode then
         source_cachedBind(source_cachedCallInfer r(SUC d)opened)(\ty.
          source_cachedBind(source_cachedInstOne B(EFVar d A)0)
           (source_cachedCallDefeq r(SUC d)ty))
        else source_cachedPure T else source_cachedPure F)) else source_cachedPure F)
     | _->source_cachedPure F)) else source_cachedPure F`;;
let SOURCE_KNOT_ETA_CERT_MONOTONE = prove
 (`!mode env d A body b.source_fuelMonotone
   (\fuel.source_etaCert mode(source_pureKnot mode fuel)env d A body b)`,
  REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN
  MESON_TAC[SOURCE_ETA_CERT_REFINES;SOURCE_KNOT_FUEL_REFINES;SOURCE_RESULT_REFINES]);;
let SOURCE_ETA_COMPARAND_FRAMES = prove
 (`!d A body b D B.source_frame d(ELam A body) /\ source_frame d b /\
   source_frame d(EForall D B) ==>
   source_frame d A /\ source_frame d D /\
   source_frame(SUC d)(source_inst1(EFVar d A)0 body) /\
   source_frame(SUC d)(EApp b(EFVar d A)) /\
   source_frame(SUC d)(source_inst1(EFVar d A)0 B)`,
  MESON_TAC[SOURCE_FRAME_LAM;SOURCE_FRAME_PI_PARTS;SOURCE_FRAME_OPEN;
   SOURCE_FRAME_APP;SOURCE_FRAME_NEW;SOURCE_FRAME_WEAKEN]);;
let SOURCE_CACHED_ETA_SIMULATION = prove
 (`!mode env r d A body b st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d(ELam A body) /\ source_frame d b /\
   source_cachedEtaCert mode r d A body b st=INR(value,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_etaCert mode(source_pureKnot mode fuel)env d A body b)value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `source_neutral b` THENL
   [ALL_TAC;RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_ETA_CERT;SOURCE_CACHED_PURE_RUN]) THEN
    ASM_REWRITE_TAC[SOURCE_ETA_CERT;SOURCE_FUEL_RUNS_PURE] THEN ASM_MESON_TAC[]] THEN
  SUBGOAL_THEN `?tb first wtb second.source_cachedCallIO r d b st=INR(tb,first) /\
   source_cachedCallWhnf r d tb first=INR(wtb,second) /\
   (match wtb with EForall D B->source_cachedBind(source_cachedCallDefeq r d D A)(\ok.
     if ok then source_cachedBind(source_cachedInstOne body(EFVar d A)0)(\opened.
      source_cachedBind(source_cachedCallDefeq r(SUC d)opened(EApp b(EFVar d A)))(\eb.
       if eb then if source_verifiedChecks mode then
        source_cachedBind(source_cachedCallInfer r(SUC d)opened)(\ty.
         source_cachedBind(source_cachedInstOne B(EFVar d A)0)
          (source_cachedCallDefeq r(SUC d)ty))
       else source_cachedPure T else source_cachedPure F)) else source_cachedPure F)second
    | _->source_cachedPure F second)=INR(value,next)`
   (X_CHOOSE_THEN `tb:kexpr`(X_CHOOSE_THEN `first:source_cached_state`
    (X_CHOOSE_THEN `wtb:kexpr`(X_CHOOSE_THEN `second:source_cached_state` STRIP_ASSUME_TAC)))) THENL
   [ASM_MESON_TAC[SOURCE_CACHED_ETA_CERT;SOURCE_CACHED_BIND_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env first /\ source_frame d tb /\
   source_fuelRuns(\fuel.source_call_inferio(source_pureKnot mode fuel)env d b)tb`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_IO_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env second /\ source_frame d wtb /\
   source_fuelRuns(\fuel.source_call_whnf(source_pureKnot mode fuel)env d tb)wtb`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_WHNF_RUN_LOCAL];ALL_TAC] THEN
  ASM_CASES_TAC `?D B.wtb=EForall D B` THENL
   [UNDISCH_TAC `?D B.wtb=EForall D B` THEN
    DISCH_THEN(X_CHOOSE_THEN `D:kexpr`(X_CHOOSE_THEN `B:kexpr` SUBST_ALL_TAC));
    SUBGOAL_THEN `value=F /\ next=second` STRIP_ASSUME_TAC THENL
     [STRUCT_CASES_TAC(ISPEC `wtb:kexpr`(cases "kexpr")) THEN
      RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_PURE_RUN]) THEN ASM_MESON_TAC[];ALL_TAC] THEN
    MP_TAC(ISPECL[`\fuel.source_call_inferio(source_pureKnot mode fuel)env d b`;
     `\fuel.source_call_whnf(source_pureKnot mode fuel)env d tb`;
     `tb:kexpr`;`wtb:kexpr`]SOURCE_FUEL_RUNS_COMMON) THEN
    ASM_REWRITE_TAC[SOURCE_KNOT_PROOF_CALLS_MONOTONE] THEN
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `fuel:num` THEN
    ASM_REWRITE_TAC[SOURCE_ETA_CERT;SOURCE_BIND_INR] THEN
    STRUCT_CASES_TAC(ISPEC `wtb:kexpr`(cases "kexpr")) THEN ASM_MESON_TAC[]] THEN
  SUBGOAL_THEN `source_frame d A /\ source_frame d D /\
   source_frame(SUC d)(source_inst1(EFVar d A)0 body) /\
   source_frame(SUC d)(EApp b(EFVar d A)) /\
   source_frame(SUC d)(source_inst1(EFVar d A)0 B)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ETA_COMPARAND_FRAMES];ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_INST_ONE;SOURCE_CACHED_BIND_RUN;
   SOURCE_CACHED_PURE_RUN]) THEN
  REWRITE_TAC[SOURCE_ETA_CERT] THEN ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(CHOOSE_THEN STRIP_ASSUME_TAC)) THEN
  ASM_SIMP_TAC[SOURCE_FUEL_RUNS_BIND;SOURCE_KNOT_PROOF_CALLS_MONOTONE;
   SOURCE_KNOT_BINARY_FAMILY_MONOTONE;SOURCE_KNOT_INFER_FAMILY_MONOTONE;
   SOURCE_FUEL_MONOTONE_BIND;SOURCE_FUEL_MONOTONE_PURE;SOURCE_FUEL_RUNS_PURE] THEN
  ASM_MESON_TAC[SOURCE_CACHED_DEFEQ_RUN_LOCAL;SOURCE_CACHED_INFER_RUN_LOCAL;
   SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_BIND;SOURCE_FUEL_RUNS_COMMON;
   SOURCE_KNOT_BINARY_FAMILY_MONOTONE;SOURCE_KNOT_INFER_FAMILY_MONOTONE]);;
let source_cached_eta_equality_theorems=[
 "SOURCE_KNOT_ETA_CERT_MONOTONE",SOURCE_KNOT_ETA_CERT_MONOTONE;
 "SOURCE_ETA_COMPARAND_FRAMES",SOURCE_ETA_COMPARAND_FRAMES;
 "SOURCE_CACHED_ETA_SIMULATION",SOURCE_CACHED_ETA_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED ETA EQUALITY VERIFIED] %s\n%!" name)source_cached_eta_equality_theorems;;
