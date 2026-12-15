(* FueledM/Runs at the existing source monad. Common fuel is constructed
   from two successful witnesses after monotonicity is proved; no global
   bound, default fuel, or fixed-fuel acceptance premise is assumed. *)
open Con_leche;;
open Source_inference;;
open Source_lambda;;
open Source_success_refinement;;
open Source_knot_fuel_monotone;;
let SOURCE_FUEL_MONOTONE = new_definition
 `source_fuelMonotone(p:num->source_error+A) <=>
   !fuel larger value. fuel<=larger /\ p fuel=INR value ==> p larger=INR value`;;
let SOURCE_FUEL_RUNS = new_definition
 `source_fuelRuns(p:num->source_error+A)value <=> ?fuel. p fuel=INR value`;;
let SOURCE_FUEL_MONOTONE_PURE = prove
 (`!value:A. source_fuelMonotone(\fuel:num. INR value:source_error+A)`,
  REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN MESON_TAC[]);;
let SOURCE_FUEL_MONOTONE_THROW = prove
 (`!err:source_error. source_fuelMonotone(\fuel:num. INL err:source_error+A)`,
  REWRITE_TAC[SOURCE_FUEL_MONOTONE;distinctness "sum"]);;
let SOURCE_FUEL_MONOTONE_BIND = prove
 (`!p:num->source_error+A. !k:A->num->source_error+B.
   source_fuelMonotone p /\ (!a. source_fuelMonotone(k a)) ==>
   source_fuelMonotone(\fuel. source_bind(p fuel)(\a. k a fuel))`,
  REWRITE_TAC[SOURCE_FUEL_MONOTONE;SOURCE_BIND_SUCCESS] THEN MESON_TAC[]);;
let SOURCE_FUEL_RUNS_PURE = prove
 (`!a b:A. source_fuelRuns(\fuel:num. INR a:source_error+A)b <=> a=b`,
  REWRITE_TAC[SOURCE_FUEL_RUNS;injectivity "sum"]);;
let SOURCE_FUEL_RUNS_COMMON = prove
 (`!p:num->source_error+A. !q:num->source_error+B. !a b.
   source_fuelMonotone p /\ source_fuelMonotone q /\ source_fuelRuns p a /\ source_fuelRuns q b ==>
   ?fuel. p fuel=INR a /\ q fuel=INR b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FUEL_RUNS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?first. (p:num->source_error+A)first=INR a`
    (X_CHOOSE_TAC `first:num`) THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `?second. (q:num->source_error+B)second=INR b`
    (X_CHOOSE_TAC `second:num`) THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  EXISTS_TAC `first+second:num` THEN ASM_MESON_TAC[SOURCE_FUEL_MONOTONE;
    ARITH_RULE `first<=first+second`;ARITH_RULE `second<=first+second`]);;
let SOURCE_FUEL_RUNS_BIND = prove
 (`!p:num->source_error+A. !k:A->num->source_error+B. !value.
   source_fuelMonotone p /\ (!a. source_fuelMonotone(k a)) ==>
   (source_fuelRuns(\fuel. source_bind(p fuel)(\a. k a fuel))value <=>
    ?a. source_fuelRuns p a /\ source_fuelRuns(k a)value)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_BIND_SUCCESS] THEN MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `?fuel. (p:num->source_error+A)fuel=INR a /\
      (k:A->num->source_error+B)a fuel=INR value` MP_TAC THENL
     [ASM_MESON_TAC[SOURCE_FUEL_RUNS_COMMON];
      REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_BIND_SUCCESS] THEN MESON_TAC[]]]);;
let SOURCE_KNOT_UNARY_FAMILY_MONOTONE = prove
 (`!lane mode env d e.
   source_fuelMonotone(\fuel. source_cachedUnaryPure lane(source_pureKnot mode fuel)env d e)`,
  REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN MESON_TAC[SOURCE_KNOT_UNARY_FUEL_MONO]);;
let SOURCE_KNOT_BINARY_FAMILY_MONOTONE = prove
 (`!mode env d a b.
   source_fuelMonotone(\fuel. source_call_defeq(source_pureKnot mode fuel)env d a b) /\
   source_fuelMonotone(\fuel. source_call_defeqe(source_pureKnot mode fuel)env d a b)`,
  REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN
  MESON_TAC[SOURCE_KNOT_BINARY_FUEL_MONO;SOURCE_KNOT_EAGER_FUEL_MONO]);;
let SOURCE_KNOT_SORT_FAMILY_MONOTONE = prove
 (`!mode env d e.
   source_fuelMonotone(\fuel. source_ensureSort(source_pureKnot mode fuel)env d e)`,
  REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN MESON_TAC[SOURCE_KNOT_ENSURE_SORT_FUEL_MONO]);;
let source_fuel_run_composition_theorems=[
 "SOURCE_FUEL_MONOTONE_PURE",SOURCE_FUEL_MONOTONE_PURE;
 "SOURCE_FUEL_MONOTONE_THROW",SOURCE_FUEL_MONOTONE_THROW;
 "SOURCE_FUEL_MONOTONE_BIND",SOURCE_FUEL_MONOTONE_BIND;
 "SOURCE_FUEL_RUNS_PURE",SOURCE_FUEL_RUNS_PURE;
 "SOURCE_FUEL_RUNS_COMMON",SOURCE_FUEL_RUNS_COMMON;
 "SOURCE_FUEL_RUNS_BIND",SOURCE_FUEL_RUNS_BIND;
 "SOURCE_KNOT_UNARY_FAMILY_MONOTONE",SOURCE_KNOT_UNARY_FAMILY_MONOTONE;
 "SOURCE_KNOT_BINARY_FAMILY_MONOTONE",SOURCE_KNOT_BINARY_FAMILY_MONOTONE;
 "SOURCE_KNOT_SORT_FAMILY_MONOTONE",SOURCE_KNOT_SORT_FAMILY_MONOTONE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FUEL RUN COMPOSITION VERIFIED] %s\n%!" name)source_fuel_run_composition_theorems;;
