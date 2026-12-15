(* Local induction relations for the actual StateT bodies. These are
   proof predicates only; no cached operation branches on them. *)
open Con_leche;;
open Source_inference;;
open Source_lambda;;
open Source_syntax;;
open Source_cached_calls;;
open Source_cached_control;;
open Source_cached_invariant;;
open Source_cached_memo_lanes;;
open Source_fuel_run_composition;;
let SOURCE_CACHED_RESULT_SIM = new_definition
 `source_cachedResultSim mode env(P:A->bool)
   (actual:source_cached_state->source_error+(A#source_cached_state)) pure <=>
   !st value next. source_cachedOK mode env st /\ actual st=INR(value,next) ==>
    source_cachedOK mode env next /\ P value /\ source_fuelRuns pure value`;;
let SOURCE_CACHED_CALLS_SIM = new_definition
 `source_cachedCallsSim mode env actual family <=>
   (!lane d e. source_frame d e ==>
    source_cachedResultSim mode env(source_frame d)(source_cachedUnaryCall lane actual d e)
     (\fuel. source_cachedUnaryPure lane(family fuel)env d e)) /\
   (!d a b. source_frame d a /\ source_frame d b ==>
    source_cachedResultSim mode env(\value:bool. T)(source_cachedCallDefeq actual d a b)
     (\fuel. source_call_defeq(family fuel)env d a b)) /\
   (!d a b. source_frame d a /\ source_frame d b ==>
    source_cachedResultSim mode env(\value:bool. T)(source_cachedCallEager actual d a b)
     (\fuel. source_call_defeqe(family fuel)env d a b))`;;
let SOURCE_CACHED_RESULT_SIM_PURE = prove
 (`!mode env. !P:A->bool. !value. P value ==>
   source_cachedResultSim mode env P(source_cachedPure value)(\fuel:num. INR value)`,
  REWRITE_TAC[SOURCE_CACHED_RESULT_SIM;SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_PURE] THEN MESON_TAC[]);;
let SOURCE_CACHED_RESULT_SIM_THROW = prove
 (`!mode env. !P:A->bool. !err pure.
   source_cachedResultSim mode env P(source_cachedThrow err)pure`,
  REWRITE_TAC[SOURCE_CACHED_RESULT_SIM;SOURCE_CACHED_THROW;distinctness "sum"]);;
let SOURCE_CACHED_RESULT_SIM_BIND = prove
 (`!mode env. !P:A->bool. !Q:B->bool.
   !first:source_cached_state->source_error+(A#source_cached_state).
   !next:A->source_cached_state->source_error+(B#source_cached_state).
   !pure:num->source_error+A. !tail:A->num->source_error+B.
   source_cachedResultSim mode env P first pure /\
   (!a. P a ==> source_cachedResultSim mode env Q(next a)(tail a)) /\
   source_fuelMonotone pure /\ (!a. source_fuelMonotone(tail a)) ==>
   source_cachedResultSim mode env Q(source_cachedBind first next)
    (\fuel. source_bind(pure fuel)(\a. tail a fuel))`,
  REWRITE_TAC[SOURCE_CACHED_RESULT_SIM;SOURCE_CACHED_BIND_RUN] THEN
  MESON_TAC[SOURCE_FUEL_RUNS_BIND]);;
let SOURCE_CACHED_RESULT_SIM_WEAKEN = prove
 (`!mode env. !P Q:A->bool. !actual pure.
   source_cachedResultSim mode env P actual pure /\ (!v. P v ==> Q v) ==>
   source_cachedResultSim mode env Q actual pure`,
  REWRITE_TAC[SOURCE_CACHED_RESULT_SIM] THEN MESON_TAC[]);;
let SOURCE_CACHED_CALLS_SIM_IO = prove
 (`!mode env actual family. source_cachedCallsSim mode env actual family ==>
   source_cachedCallsSim mode env(source_cachedIOView actual)(\fuel. source_ioView(family fuel))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_CALLS_SIM] THEN
  DISCH_THEN(fun fields ->
    let calls = CONJUNCTS fields in
    let lane tag =
      REWRITE_TAC[SOURCE_CACHED_UNARY_CALL;SOURCE_CACHED_UNARY_PURE;SOURCE_CACHED_IO_VIEW_FIELDS;
        SOURCE_IO_VIEW;SOURCE_CALL_WHNFCORE;SOURCE_CALL_WHNF;SOURCE_CALL_INFER;SOURCE_CALL_INFERIO] THEN
      ACCEPT_TAC(REWRITE_RULE[SOURCE_CACHED_UNARY_CALL;SOURCE_CACHED_UNARY_PURE]
        (SPEC tag (List.nth calls 0))) in
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC source_memo_lane_INDUCT THEN REPEAT CONJ_TAC THENL
       [X_GEN_TAC `flag:bool` THEN lane `SourceMemoCore flag`;
        lane `SourceMemoWhnf`; lane `SourceMemoIO`; lane `SourceMemoIO`];
      REWRITE_TAC[SOURCE_CACHED_IO_VIEW_FIELDS;SOURCE_IO_VIEW;SOURCE_CALL_DEFEQ] THEN
      ACCEPT_TAC(List.nth calls 1);
      REWRITE_TAC[SOURCE_CACHED_IO_VIEW_FIELDS;SOURCE_IO_VIEW;SOURCE_CALL_DEFEQE] THEN
      ACCEPT_TAC(List.nth calls 2)]));;
let source_cached_effect_simulation_theorems=[
 "SOURCE_CACHED_RESULT_SIM_PURE",SOURCE_CACHED_RESULT_SIM_PURE;
 "SOURCE_CACHED_RESULT_SIM_THROW",SOURCE_CACHED_RESULT_SIM_THROW;
 "SOURCE_CACHED_RESULT_SIM_BIND",SOURCE_CACHED_RESULT_SIM_BIND;
 "SOURCE_CACHED_RESULT_SIM_WEAKEN",SOURCE_CACHED_RESULT_SIM_WEAKEN;
 "SOURCE_CACHED_CALLS_SIM_IO",SOURCE_CACHED_CALLS_SIM_IO];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED EFFECT SIMULATION VERIFIED] %s\n%!" name)source_cached_effect_simulation_theorems;;
