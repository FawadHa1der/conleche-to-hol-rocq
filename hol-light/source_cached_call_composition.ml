(* The induction rules used inside the concrete stateful bodies. Their
   premise is explicitly the smaller recursive record; no operation or
   completed InstallRun theorem assumes this predicate as a guard. *)
open Con_leche;;
open Source_inference;;
open Source_lambda;;
open Source_syntax;;
open Source_cached_calls;;
open Source_cached_inference_operations;;
open Source_cached_effect_simulation;;
open Source_cached_memo_lanes;;
open Source_cached_invariant;;
open Source_fuel_run_composition;;
let SOURCE_CACHED_INFER_CALL_SIM = prove
 (`!mode env r family d e. source_cachedCallsSim mode env r family /\ source_frame d e ==>
   source_cachedResultSim mode env(source_frame d)(source_cachedCallInfer r d e)
    (\fuel. source_call_infer(family fuel)env d e)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_CALLS_SIM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`SourceMemoInfer`;`d:num`;`e:kexpr`]) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_UNARY_CALL;SOURCE_CACHED_UNARY_PURE]);;
let SOURCE_CACHED_SORT_CALL_SIM = prove
 (`!mode env r family d e. source_cachedCallsSim mode env r family /\ source_frame d e ==>
   source_cachedResultSim mode env(\u:klevel.T)(source_cachedEnsureSort r d e)
    (\fuel. source_ensureSort(family fuel)env d e)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_CALLS_SIM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`SourceMemoWhnf`;`d:num`;`e:kexpr`]) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_UNARY_CALL;SOURCE_CACHED_UNARY_PURE;
    SOURCE_CACHED_RESULT_SIM;SOURCE_CACHED_ENSURE_SORT_RUN] THEN
  REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_ENSURE_SORT;SOURCE_BIND_SUCCESS] THEN
  MESON_TAC[SOURCE_BIND_INR]);;
let SOURCE_CACHED_DEFEQ_ARG_SIM = prove
 (`!mode env r family d a ta ty. source_cachedCallsSim mode env r family /\
   source_frame d ta /\ source_frame d ty ==>
   source_cachedResultSim mode env(\b:bool.T)(source_cachedDefeqArg r d a ta ty)
    (\fuel. source_defeqArg(family fuel)env d a ta ty)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_DEFEQ_ARG;SOURCE_DEFEQ_ARG] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_CACHED_CALLS_SIM] THEN MESON_TAC[]);;
let SOURCE_CACHED_INFER_RUN_LOCAL = prove
 (`!mode env r d e st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d e /\ source_cachedCallInfer r d e st=INR(value,next) ==>
   source_cachedOK mode env next /\ source_frame d value /\
   source_fuelRuns(\fuel.source_call_infer(source_pureKnot mode fuel)env d e)value`,
  MESON_TAC[SOURCE_CACHED_INFER_CALL_SIM;SOURCE_CACHED_RESULT_SIM]);;
let SOURCE_CACHED_SORT_RUN_LOCAL = prove
 (`!mode env r d e st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d e /\ source_cachedEnsureSort r d e st=INR(value,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_ensureSort(source_pureKnot mode fuel)env d e)value`,
  MESON_TAC[SOURCE_CACHED_SORT_CALL_SIM;SOURCE_CACHED_RESULT_SIM]);;
let source_cached_call_composition_theorems=[
 "SOURCE_CACHED_INFER_CALL_SIM",SOURCE_CACHED_INFER_CALL_SIM;
 "SOURCE_CACHED_SORT_CALL_SIM",SOURCE_CACHED_SORT_CALL_SIM;
 "SOURCE_CACHED_DEFEQ_ARG_SIM",SOURCE_CACHED_DEFEQ_ARG_SIM;
 "SOURCE_CACHED_INFER_RUN_LOCAL",SOURCE_CACHED_INFER_RUN_LOCAL;
 "SOURCE_CACHED_SORT_RUN_LOCAL",SOURCE_CACHED_SORT_RUN_LOCAL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED CALL COMPOSITION VERIFIED] %s\n%!" name)source_cached_call_composition_theorems;;
