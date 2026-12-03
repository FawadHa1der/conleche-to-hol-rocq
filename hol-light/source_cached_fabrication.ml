(* K/And fabrication executes its infer-only type check in both modes.
   Only proof irrelevance is mode-gated, and a rejected candidate retains
   every state effect preceding rejection. *)
open Con_leche;;
open Source_inference;;
open Source_major;;
open Source_proof_irrel;;
open Source_frame;;
open Source_cached_calls;;
open Source_cached_effect_simulation;;
open Source_cached_comparison_lists;;
open Source_cached_proof_irrelevance;;
open Source_fuel_run_composition;;
open Source_success_refinement;;
open Source_knot_fuel_monotone;;
open Source_refinement_primitives;;
open Source_refinement_major;;
let SOURCE_CACHED_CHECKED_FABRICATION = new_definition
 `source_cachedCheckedFabrication mode r d tmaj major fab=
   if source_scopeAllowed d fab major then
    source_cachedBind(source_cachedCallIO r d fab)(\tfab.
     source_cachedBind(source_cachedCallDefeq r d tmaj tfab)(\equal.
      if equal then source_cachedBind(source_cachedCertAt mode(source_cachedProofIrrel r d fab major))
       (\certified.source_cachedPure(if certified then fab else major))
      else source_cachedPure major))
   else source_cachedPure major`;;
let SOURCE_KNOT_PROOF_IRREL_MONOTONE = prove
 (`!mode env d a b.source_fuelMonotone
   (\fuel.source_proofIrrel(source_pureKnot mode fuel)env d a b)`,
  REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN
  MESON_TAC[SOURCE_PROOF_IRREL_REFINES;SOURCE_KNOT_FUEL_REFINES;SOURCE_RESULT_REFINES]);;
let SOURCE_KNOT_FABRICATION_MONOTONE = prove
 (`!mode env d tm major fab.source_fuelMonotone
   (\fuel.source_checkedFabrication mode(source_pureKnot mode fuel)env d tm major fab)`,
  REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN
  MESON_TAC[SOURCE_CHECKED_FABRICATION_REFINES;SOURCE_KNOT_FUEL_REFINES;SOURCE_RESULT_REFINES]);;
let SOURCE_KNOT_FABRICATION_WITNESSES = prove
 (`!mode env d tm major fab value.source_scopeAllowed d fab major ==>
   (source_fuelRuns(\fuel.source_checkedFabrication mode(source_pureKnot mode fuel)env d tm major fab)value <=>
    ?tfab equal.source_fuelRuns(\fuel.source_call_inferio(source_pureKnot mode fuel)env d fab)tfab /\
     source_fuelRuns(\fuel.source_call_defeq(source_pureKnot mode fuel)env d tm tfab)equal /\
     (if equal then ?certified.
       source_fuelRuns(\fuel.if source_verifiedChecks mode then
        source_proofIrrel(source_pureKnot mode fuel)env d fab major else INR T)certified /\
       value=(if certified then fab else major)
      else value=major))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CHECKED_FABRICATION] THEN
  ASM_SIMP_TAC[SOURCE_FUEL_RUNS_BIND;SOURCE_FUEL_MONOTONE_BIND;SOURCE_KNOT_PROOF_CALLS_MONOTONE;
    SOURCE_KNOT_BINARY_FAMILY_MONOTONE;SOURCE_KNOT_PROOF_IRREL_MONOTONE;SOURCE_FUEL_MONOTONE_PURE;
    SOURCE_FUEL_RUNS_PURE] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_FUEL_RUNS_PURE]) THEN MESON_TAC[]);;
let SOURCE_CACHED_CHECKED_FABRICATION_SIMULATION = prove
 (`!mode env r d tm major fab st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d major /\ source_frame d tm /\
   source_cachedCheckedFabrication mode r d tm major fab st=INR(value,next) ==>
   source_cachedOK mode env next /\ source_frame d value /\
   source_fuelRuns(\fuel.source_checkedFabrication mode(source_pureKnot mode fuel)env d tm major fab)value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `source_scopeAllowed d fab major` THENL
   [ALL_TAC;
    RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_CHECKED_FABRICATION;SOURCE_CACHED_PURE_RUN]) THEN
    ASM_REWRITE_TAC[SOURCE_CHECKED_FABRICATION;SOURCE_FUEL_RUNS_PURE] THEN ASM_MESON_TAC[]] THEN
  SUBGOAL_THEN `source_frame d fab` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_SCOPE_ALLOWED_FRAME];ALL_TAC] THEN
  SUBGOAL_THEN `?tfab afterInfer equal afterEq.
   source_cachedCallIO r d fab st=INR(tfab,afterInfer) /\
   source_cachedCallDefeq r d tm tfab afterInfer=INR(equal,afterEq) /\
   (if equal then source_cachedBind(source_cachedCertAt mode(source_cachedProofIrrel r d fab major))
      (\certified.source_cachedPure(if certified then fab else major))afterEq
    else source_cachedPure major afterEq)=INR(value,next)`
   (X_CHOOSE_THEN `tfab:kexpr`(X_CHOOSE_THEN `afterInfer:source_cached_state`
    (X_CHOOSE_THEN `equal:bool`(X_CHOOSE_THEN `afterEq:source_cached_state` STRIP_ASSUME_TAC)))) THENL
   [ASM_MESON_TAC[SOURCE_CACHED_CHECKED_FABRICATION;SOURCE_CACHED_BIND_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env afterInfer /\ source_frame d tfab /\
   source_fuelRuns(\fuel.source_call_inferio(source_pureKnot mode fuel)env d fab)tfab`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_IO_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env afterEq /\
   source_fuelRuns(\fuel.source_call_defeq(source_pureKnot mode fuel)env d tm tfab)equal`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_DEFEQ_RUN_LOCAL];ALL_TAC] THEN
  ASM_CASES_TAC `equal:bool` THENL
   [SUBGOAL_THEN `?certified.source_cachedCertAt mode(source_cachedProofIrrel r d fab major)afterEq=
     INR(certified,next) /\ value=(if certified then fab else major)`
     (X_CHOOSE_THEN `certified:bool` STRIP_ASSUME_TAC) THENL
     [ASM_MESON_TAC[SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN];ALL_TAC] THEN
    SUBGOAL_THEN `source_cachedOK mode env next /\
     source_fuelRuns(\fuel.if source_verifiedChecks mode then
      source_proofIrrel(source_pureKnot mode fuel)env d fab major else INR T)certified`
     STRIP_ASSUME_TAC THENL
     [ASM_CASES_TAC `source_verifiedChecks mode` THEN
      RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_CERT_AT;SOURCE_CACHED_PURE_RUN]) THEN
      ASM_REWRITE_TAC[SOURCE_FUEL_RUNS_PURE] THEN ASM_MESON_TAC[SOURCE_CACHED_PROOF_IRREL_SIMULATION];ALL_TAC] THEN
    ASM_MESON_TAC[SOURCE_KNOT_FABRICATION_WITNESSES];
    RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_PURE_RUN]) THEN
    ASM_MESON_TAC[SOURCE_KNOT_FABRICATION_WITNESSES]]);;
let source_cached_fabrication_theorems=[
 "SOURCE_KNOT_PROOF_IRREL_MONOTONE",SOURCE_KNOT_PROOF_IRREL_MONOTONE;
 "SOURCE_KNOT_FABRICATION_MONOTONE",SOURCE_KNOT_FABRICATION_MONOTONE;
 "SOURCE_KNOT_FABRICATION_WITNESSES",SOURCE_KNOT_FABRICATION_WITNESSES;
 "SOURCE_CACHED_CHECKED_FABRICATION_SIMULATION",SOURCE_CACHED_CHECKED_FABRICATION_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED FABRICATION VERIFIED] %s\n%!" name)source_cached_fabrication_theorems;;
