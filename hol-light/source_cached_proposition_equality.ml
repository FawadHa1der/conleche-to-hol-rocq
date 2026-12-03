(* CoreC.propIrrelI dispatches fast evidence before the existing slow
   proof comparison. The fast projection branch remains negative-only. *)
open Con_leche;;
open Source_inference;;
open Source_certificates;;
open Source_prop_read;;
open Source_indexed_fast_prop;;
open Source_cached_calls;;
open Source_cached_effect_simulation;;
open Source_cached_proof_irrelevance;;
open Source_fuel_run_composition;;
open Source_success_refinement;;
open Source_knot_fuel_monotone;;
open Source_refinement_certificates;;
let SOURCE_CACHED_PROP_IRREL = new_definition
 `source_cachedPropIrrel r fe d a b=
   if source_indexedNotProofFast fe a \/ source_indexedNotProofFast fe b then source_cachedPure F
   else if source_indexedIsProofFast fe a /\ source_indexedIsProofFast fe b then source_cachedPure T
   else source_cachedProofIrrel r d a b`;;
let SOURCE_KNOT_PROP_IRREL_MONOTONE = prove
 (`!mode env d a b.source_fuelMonotone
   (\fuel.source_propIrrel(source_pureKnot mode fuel)env d a b)`,
  REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN
  MESON_TAC[SOURCE_PROP_IRREL_REFINES;SOURCE_KNOT_FUEL_REFINES;SOURCE_RESULT_REFINES]);;
let SOURCE_CACHED_PROP_IRREL_SIMULATION = prove
 (`!mode env fe r d a b st value next.
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d a /\ source_frame d b /\ source_cachedPropIrrel r fe d a b st=INR(value,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_propIrrel(source_pureKnot mode fuel)env d a b)value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(!e.source_indexedNotProofFast fe e=source_notProofFast env e) /\
   (!e.source_indexedIsProofFast fe e=source_isProofFast env e)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_INDEXED_FAST_PROOF_EQ];ALL_TAC] THEN
  RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_PROP_IRREL]) THEN
  REWRITE_TAC[SOURCE_PROP_IRREL] THEN
  ASM_CASES_TAC `source_notProofFast env a \/ source_notProofFast env b` THEN
  ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_PURE_RUN]) THENL
   [ASM_MESON_TAC[SOURCE_FUEL_RUNS_PURE];ALL_TAC] THEN
  ASM_CASES_TAC `source_isProofFast env a /\ source_isProofFast env b` THEN
  ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_PURE_RUN]) THEN
  ASM_MESON_TAC[SOURCE_FUEL_RUNS_PURE;SOURCE_CACHED_PROOF_IRREL_SIMULATION]);;
let source_cached_proposition_equality_theorems=[
 "SOURCE_KNOT_PROP_IRREL_MONOTONE",SOURCE_KNOT_PROP_IRREL_MONOTONE;
 "SOURCE_CACHED_PROP_IRREL_SIMULATION",SOURCE_CACHED_PROP_IRREL_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED PROPOSITION EQUALITY VERIFIED] %s\n%!" name)source_cached_proposition_equality_theorems;;
