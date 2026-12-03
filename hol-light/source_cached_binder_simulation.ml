(* Actual stateful telescope traversal composed with the original chained
   inference. The smaller recursive record is the mutual-knot induction
   hypothesis. Every intermediate state and opened frame comes from the
   executed body; no successful output or global fuel bound is assumed. *)
open Con_leche;;
open Source_inference;;
open Source_frame;;
open Source_io;;
open Source_io_app;;
open Source_lambda;;
open Source_list_inst;;
open Source_bulk_instantiation;;
open Source_cached_calls;;
open Source_cached_inference_body;;
open Source_cached_inference_operations;;
open Source_cached_call_composition;;
open Source_cached_bulk_step_joins;;
open Source_cached_bulk_leaf_simulation;;
open Source_cached_bulk_loop_simulation;;
open Source_binder_chained_inference;;
open Source_fuel_run_composition;;
open Source_knot;;
let SOURCE_CACHED_LAM_BODY_TRACE = prove
 (`!r fe d ty body st value next.
   source_cachedInferBody r fe d(ELam ty body)st=INR(value,next) <=>
   ?tty u afterTy afterSort.
    source_cachedCallInfer r d ty st=INR(tty,afterTy) /\
    source_cachedCallWhnf r d tty afterTy=INR(ESort u,afterSort) /\
    source_cachedInferLams source_cachedPeelFuel r d body 1[EFVar d ty][ty]afterSort=INR(value,next)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_INFER_BODY;SOURCE_CACHED_BIND_RUN] THEN
  EQ_TAC THENL
   [REPEAT STRIP_TAC THEN source_cached_bulk_step_match_tac THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_THROW;distinctness "sum"]) THEN ASM_MESON_TAC[];
    REPEAT STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`tty:kexpr`;`afterTy:source_cached_state`] THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`ESort u`;`afterSort:source_cached_state`] THEN ASM_REWRITE_TAC[]]);;
let SOURCE_CACHED_PI_BODY_TRACE = prove
 (`!r fe d ty body st value next.
   source_cachedInferBody r fe d(EForall ty body)st=INR(value,next) <=>
   ?tty u afterTy afterSort.
    source_cachedCallInfer r d ty st=INR(tty,afterTy) /\
    source_cachedCallWhnf r d tty afterTy=INR(ESort u,afterSort) /\
    source_cachedInferPis source_cachedPeelFuel r d body 1[EFVar d ty][u]afterSort=INR(value,next)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_INFER_BODY;SOURCE_CACHED_BIND_RUN] THEN
  EQ_TAC THENL
   [REPEAT STRIP_TAC THEN source_cached_bulk_step_match_tac THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_THROW;distinctness "sum"]) THEN ASM_MESON_TAC[];
    REPEAT STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`tty:kexpr`;`afterTy:source_cached_state`] THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`ESort u`;`afterSort:source_cached_state`] THEN ASM_REWRITE_TAC[]]);;
let SOURCE_CACHED_LAM_ORIGINAL_BODY_RUN = prove
 (`!mode env fe r d ty body st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d(ELam ty body) /\ source_cachedInferBody r fe d(ELam ty body)st=INR(value,next) ==>
   source_cachedOK mode env next /\
   ?fuel.source_inferFullBody(source_pureKnot mode fuel)env d(ELam ty body)=INR value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_LAM_BODY_TRACE;SOURCE_FRAME_LAM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `source_cachedOK mode env afterTy /\ source_frame d tty /\
    source_fuelRuns(\fuel.source_call_infer(source_pureKnot mode fuel)env d ty)tty`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_INFER_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env afterSort /\
    source_fuelRuns(\fuel.source_call_whnf(source_pureKnot mode fuel)env d tty)(ESort u)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_WHNF_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame(d+1)(source_instantiateList(REVERSE[EFVar d ty])body 0)`
    ASSUME_TAC THENL
   [REWRITE_TAC[REVERSE;APPEND;SOURCE_INSTANTIATE_LIST_SINGLE;ARITH_RULE `d+1=SUC d`] THEN
    ASM_MESON_TAC[SOURCE_FRAME_OPEN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
    source_fuelRuns(\fuel.source_bulkLamsLoop source_cachedPeelFuel(source_pureKnot mode fuel)
      env d body 1[EFVar d ty][ty])value` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`source_cachedPeelFuel`;`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;
     `d:num`;`body:kexpr`;`1`;`[EFVar d ty]`;`[ty:kexpr]`;`afterSort:source_cached_state`;
     `value:kexpr`;`next:source_cached_state`]SOURCE_CACHED_LAMS_LOOP_FROM_RECURSIVE_CALLS) THEN
    ASM_REWRITE_TAC[REVERSE;APPEND];ALL_TAC] THEN
  SUBGOAL_THEN `source_fuelRuns(\fuel.source_call_infer(source_pureKnot mode fuel)env d(ELam ty body))value`
    MP_TAC THENL
   [ASM_MESON_TAC[SOURCE_FUEL_RUNS;SOURCE_BULK_LAMS_INITIAL_CHAINED_BODY];
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `fuel:num`)] THEN
  ASM_REWRITE_TAC[] THEN MP_TAC(SPEC `fuel:num`num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_KNOT_ZERO_NEVER_INFERS];
    EXISTS_TAC `n:num` THEN ASM_MESON_TAC[SOURCE_KNOT_INFER_SLOT]]);;
let SOURCE_CACHED_PI_ORIGINAL_BODY_RUN = prove
 (`!mode env fe r d ty body st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d(EForall ty body) /\ source_cachedInferBody r fe d(EForall ty body)st=INR(value,next) ==>
   source_cachedOK mode env next /\
   ?fuel.source_inferFullBody(source_pureKnot mode fuel)env d(EForall ty body)=INR value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_PI_BODY_TRACE;SOURCE_FRAME_PI_PARTS] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `source_cachedOK mode env afterTy /\ source_frame d tty /\
    source_fuelRuns(\fuel.source_call_infer(source_pureKnot mode fuel)env d ty)tty`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_INFER_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env afterSort /\
    source_fuelRuns(\fuel.source_call_whnf(source_pureKnot mode fuel)env d tty)(ESort u)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_WHNF_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame(d+1)(source_instantiateList(REVERSE[EFVar d ty])body 0)`
    ASSUME_TAC THENL
   [REWRITE_TAC[REVERSE;APPEND;SOURCE_INSTANTIATE_LIST_SINGLE;ARITH_RULE `d+1=SUC d`] THEN
    ASM_MESON_TAC[SOURCE_FRAME_OPEN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
    source_fuelRuns(\fuel.source_bulkPisLoop source_cachedPeelFuel(source_pureKnot mode fuel)
      env d body 1[EFVar d ty][u])value` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`source_cachedPeelFuel`;`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;
     `d:num`;`body:kexpr`;`1`;`[EFVar d ty]`;`[u:klevel]`;`afterSort:source_cached_state`;
     `value:kexpr`;`next:source_cached_state`]SOURCE_CACHED_PIS_LOOP_FROM_RECURSIVE_CALLS) THEN
    ASM_REWRITE_TAC[REVERSE;APPEND];ALL_TAC] THEN
  SUBGOAL_THEN `source_fuelRuns(\fuel.source_call_infer(source_pureKnot mode fuel)env d(EForall ty body))value`
    MP_TAC THENL
   [ASM_MESON_TAC[SOURCE_FUEL_RUNS;SOURCE_BULK_PIS_INITIAL_CHAINED_BODY];
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `fuel:num`)] THEN
  ASM_REWRITE_TAC[] THEN MP_TAC(SPEC `fuel:num`num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_KNOT_ZERO_NEVER_INFERS];
    EXISTS_TAC `n:num` THEN ASM_MESON_TAC[SOURCE_KNOT_INFER_SLOT]]);;
let source_cached_binder_simulation_theorems=[
 "SOURCE_CACHED_LAM_BODY_TRACE",SOURCE_CACHED_LAM_BODY_TRACE;
 "SOURCE_CACHED_PI_BODY_TRACE",SOURCE_CACHED_PI_BODY_TRACE;
 "SOURCE_CACHED_LAM_ORIGINAL_BODY_RUN",SOURCE_CACHED_LAM_ORIGINAL_BODY_RUN;
 "SOURCE_CACHED_PI_ORIGINAL_BODY_RUN",SOURCE_CACHED_PI_ORIGINAL_BODY_RUN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED BINDER SIMULATION VERIFIED] %s\n%!" name)source_cached_binder_simulation_theorems;;
