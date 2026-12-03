(* Genuine knot fuel monotonicity from the literal body refinements.
   The induction quantifies over every mode so the eager recursive tower
   uses the same induction hypothesis at source_toEager mode. *)
open Con_leche;;
open Source_inference;;
open Source_knot;;
open Source_lambda;;
open Source_success_refinement;;
open Source_refinement_inference;;
open Source_refinement_normalization;;
open Source_refinement_equality;;
open Source_cached_memo_lanes;;
let SOURCE_KNOT_FUEL_REFINES = prove
 (`!fuel larger. fuel<=larger ==> !mode env.
   source_callsRefines env(source_pureKnot mode fuel)(source_pureKnot mode larger)`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[LE_0;SOURCE_CALLS_REFINES;SOURCE_PURE_KNOT;
     SOURCE_CORE_KNOT;SOURCE_CALL_WHNFCORE;SOURCE_CALL_WHNF;SOURCE_CALL_INFER;
     SOURCE_CALL_DEFEQ;SOURCE_CALL_DEFEQE;SOURCE_CALL_INFERIO;SOURCE_RESULT_REFINES;
     SOURCE_FAIL;distinctness "sum"];ALL_TAC] THEN
  X_GEN_TAC `larger:num` THEN
  DISJ_CASES_THEN2 SUBST1_TAC(X_CHOOSE_THEN `next:num` SUBST1_TAC)(SPEC `larger:num` num_CASES) THEN
  REWRITE_TAC[ARITH_RULE `~(SUC fuel<=0)`;LE_SUC] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC[`mode:source_mode`;`env:kenv`] THEN
  SUBGOAL_THEN
   `source_callsRefines env(source_pureKnot mode fuel)(source_pureKnot mode next) /\
    source_callsRefines env(source_pureKnot(source_toEager mode)fuel)
      (source_pureKnot(source_toEager mode)next)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CALLS_REFINES;SOURCE_KNOT_CORE_SLOT;SOURCE_KNOT_WHNF_SLOT;
    SOURCE_KNOT_INFER_SLOT;SOURCE_KNOT_DEFEQ_SLOT;SOURCE_KNOT_EAGER_SLOT;SOURCE_KNOT_IO_SLOT] THEN
  ASM_MESON_TAC[SOURCE_WHNF_CORE_BODY_REFINES;SOURCE_WHNF_BODY_REFINES;
    SOURCE_INFER_FULL_REFINES;SOURCE_DEFEQ_BODY_REFINES;SOURCE_INFER_IO_BODY_REFINES]);;
let SOURCE_KNOT_UNARY_FUEL_MONO = prove
 (`!lane mode env fuel larger d e value. fuel<=larger /\
   source_cachedUnaryPure lane(source_pureKnot mode fuel)env d e=INR value ==>
   source_cachedUnaryPure lane(source_pureKnot mode larger)env d e=INR value`,
  MATCH_MP_TAC source_memo_lane_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CACHED_UNARY_PURE] THEN
  MESON_TAC[SOURCE_KNOT_FUEL_REFINES;SOURCE_CALLS_REFINES;SOURCE_RESULT_REFINES]);;
let SOURCE_KNOT_BINARY_FUEL_MONO = prove
 (`!mode env fuel larger d a b value. fuel<=larger /\
   source_call_defeq(source_pureKnot mode fuel)env d a b=INR value ==>
   source_call_defeq(source_pureKnot mode larger)env d a b=INR value`,
  MESON_TAC[SOURCE_KNOT_FUEL_REFINES;SOURCE_CALLS_REFINES;SOURCE_RESULT_REFINES]);;
let SOURCE_KNOT_EAGER_FUEL_MONO = prove
 (`!mode env fuel larger d a b value. fuel<=larger /\
   source_call_defeqe(source_pureKnot mode fuel)env d a b=INR value ==>
   source_call_defeqe(source_pureKnot mode larger)env d a b=INR value`,
  MESON_TAC[SOURCE_KNOT_FUEL_REFINES;SOURCE_CALLS_REFINES;SOURCE_RESULT_REFINES]);;
let SOURCE_KNOT_ENSURE_SORT_FUEL_MONO = prove
 (`!mode env fuel larger d e value. fuel<=larger /\
   source_ensureSort(source_pureKnot mode fuel)env d e=INR value ==>
   source_ensureSort(source_pureKnot mode larger)env d e=INR value`,
  MESON_TAC[SOURCE_KNOT_FUEL_REFINES;SOURCE_ENSURE_SORT_REFINES;SOURCE_RESULT_REFINES]);;
let source_knot_fuel_monotone_theorems=[
 "SOURCE_KNOT_FUEL_REFINES",SOURCE_KNOT_FUEL_REFINES;
 "SOURCE_KNOT_UNARY_FUEL_MONO",SOURCE_KNOT_UNARY_FUEL_MONO;
 "SOURCE_KNOT_BINARY_FUEL_MONO",SOURCE_KNOT_BINARY_FUEL_MONO;
 "SOURCE_KNOT_EAGER_FUEL_MONO",SOURCE_KNOT_EAGER_FUEL_MONO;
 "SOURCE_KNOT_ENSURE_SORT_FUEL_MONO",SOURCE_KNOT_ENSURE_SORT_FUEL_MONO];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE KNOT FUEL MONOTONE VERIFIED] %s\n%!" name)source_knot_fuel_monotone_theorems;;
