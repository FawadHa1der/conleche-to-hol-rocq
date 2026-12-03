(* Semantic induction over the actual CoreC application spine. Full
   argument checks and the IO bypass remain distinct; recursive frames
   come from the concrete Pi body and actual argument list. *)
open Con_leche;;
open Source_inference;;
open Source_lambda;;
open Source_syntax;;
open Source_io_app;;
open Source_frame;;
open Source_nat_reduction;;
open Source_list_inst;;
open Source_bulk_instantiation;;
open Source_bulk_inference_frames;;
open Source_cached_calls;;
open Source_cached_inference_operations;;
open Source_cached_inference_loops;;
open Source_cached_inference_body;;
open Source_cached_effect_simulation;;
open Source_cached_call_composition;;
open Source_cached_invariant;;
open Source_cached_memo_lanes;;
open Source_cached_bulk_mirrors;;
open Source_cached_bulk_step_joins;;
open Source_fuel_run_composition;;
open Source_success_refinement;;
open Source_spine_chained_inference;;
open Source_knot;;
let SOURCE_CACHED_SPINE_ARGUMENT = new_definition
 `source_cachedSpineArgument full r d a dom=
   if full then source_cachedBind(source_cachedCallInfer r d a)(\ta.
    source_cachedBind(source_cachedDefeqArg r d a ta dom)(\ok.
     source_cachedRequire ok SourceInvalid SourceParameterMismatch)) else source_cachedPure T`;;
let SOURCE_CACHED_GRADE_INFER_RUN = prove
 (`!full mode env r d e st value next.
   source_cachedCallsSim mode env r(source_gradeCalls full mode) /\ source_cachedOK mode env st /\
   source_frame d e /\ source_cachedCallInfer r d e st=INR(value,next) ==>
   source_cachedOK mode env next /\ source_frame d value /\
   source_fuelRuns(\fuel.source_call_infer(source_gradeCalls full mode fuel)env d e)value`,
  MESON_TAC[SOURCE_CACHED_INFER_CALL_SIM;SOURCE_CACHED_RESULT_SIM]);;
let SOURCE_CACHED_GRADE_WHNF_RUN = prove
 (`!full mode env r d e st value next.
   source_cachedCallsSim mode env r(source_gradeCalls full mode) /\ source_cachedOK mode env st /\
   source_frame d e /\ source_cachedCallWhnf r d e st=INR(value,next) ==>
   source_cachedOK mode env next /\ source_frame d value /\
   source_fuelRuns(\fuel.source_call_whnf(source_gradeCalls full mode fuel)env d e)value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_CALLS_SIM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`SourceMemoWhnf`;`d:num`;`e:kexpr`]) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_UNARY_CALL;SOURCE_CACHED_UNARY_PURE;SOURCE_CACHED_RESULT_SIM] THEN
  ASM_MESON_TAC[]);;
let SOURCE_CACHED_SPINE_ARGUMENT_RUN = prove
 (`!full mode env r d a dom st unit next.
   source_cachedCallsSim mode env r(source_gradeCalls full mode) /\ source_cachedOK mode env st /\
   source_frame d a /\ source_frame d dom /\
   source_cachedSpineArgument full r d a dom st=INR(unit,next) ==>
   unit=T /\ source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_spineArgumentCheck full(source_gradeCalls full mode fuel)env d a dom)T`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_SPINE_ARGUMENT] THEN COND_CASES_TAC THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_SPINE_ARGUMENT_CHECK;SOURCE_FUEL_RUNS_PURE] THEN MESON_TAC[]] THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_REQUIRE_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?ta interim. source_cachedCallInfer r d a st=INR(ta,interim) /\
    source_cachedDefeqArg r d a ta dom interim=INR(T,next)`
    (X_CHOOSE_THEN `ta:kexpr`(X_CHOOSE_THEN `interim:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env interim /\ source_frame d ta /\
    source_fuelRuns(\fuel.source_call_infer(source_gradeCalls full mode fuel)env d a)ta`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_GRADE_INFER_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
    source_fuelRuns(\fuel.source_defeqArg(source_gradeCalls full mode fuel)env d a ta dom)T`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_DEFEQ_ARG_SIM;SOURCE_CACHED_RESULT_SIM];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`\fuel.source_call_infer(source_gradeCalls full mode fuel)env d a`;
    `\fuel.source_defeqArg(source_gradeCalls full mode fuel)env d a ta dom`;
    `ta:kexpr`;`T`]SOURCE_FUEL_RUNS_COMMON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_GRADE_INFER_FUEL_MONOTONE;SOURCE_FUEL_MONOTONE] THEN
    MESON_TAC[SOURCE_DEFEQ_ARG_REFINES;SOURCE_GRADE_CALLS_REFINES;SOURCE_RESULT_REFINES];
    REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_SPINE_ARGUMENT_CHECK;SOURCE_BIND_SUCCESS] THEN
    ASM_MESON_TAC[SOURCE_GUARD]]);;
let SOURCE_CACHED_SPINE_TRACE = prove
 (`!full args r d ty acc a st value next.
   source_cachedInferSpine full(CONS a args)r d ty acc st=INR(value,next) ==>
   (?dom body checked. ty=EForall dom body /\
    source_cachedSpineArgument full r d a(source_instantiateList(REVERSE acc)dom 0)st=INR(T,checked) /\
    source_cachedInferSpine full args r d body(APPEND acc[a])checked=INR(value,next)) \/
   ((~(?dom body.ty=EForall dom body)) /\ ?dom body normalized checked.
    source_cachedCallWhnf r d(source_instantiateList(REVERSE acc)ty 0)st=INR(EForall dom body,normalized) /\
    source_cachedSpineArgument full r d a dom normalized=INR(T,checked) /\
    source_cachedInferSpine full args r d body[a]checked=INR(value,next))`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ty:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_CACHED_INFER_SPINE;SOURCE_CACHED_INST_REV;SOURCE_CACHED_BIND;
    SOURCE_CACHED_PURE;SOURCE_BIND_INR;FST;SND;distinctness "kexpr";injectivity "kexpr"] THEN
  REWRITE_TAC[GSYM SOURCE_CACHED_BIND;GSYM SOURCE_CACHED_SPINE_ARGUMENT;SOURCE_CACHED_BIND_RUN] THEN
  REPEAT STRIP_TAC THEN
  TRY(ASM_MESON_TAC[SOURCE_CACHED_SPINE_ARGUMENT;SOURCE_CACHED_BIND_RUN;
    SOURCE_CACHED_REQUIRE_RUN;SOURCE_CACHED_PURE_RUN]) THEN
  source_cached_bulk_step_match_tac THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_THROW;distinctness "sum";SOURCE_CACHED_BIND_RUN]) THEN
  ASM_MESON_TAC[SOURCE_CACHED_SPINE_ARGUMENT;SOURCE_CACHED_BIND_RUN;
    SOURCE_CACHED_REQUIRE_RUN;SOURCE_CACHED_PURE_RUN]);;
let SOURCE_GRADE_SPINE_PI_JOIN = prove
 (`!full mode env args d dom body acc a value.
   source_fuelRuns(\fuel.source_spineArgumentCheck full(source_gradeCalls full mode fuel)env d a
    (source_instantiateList acc dom 0))T /\
   source_fuelRuns(\fuel.source_bulkSpine full args(source_gradeCalls full mode fuel)env d body(CONS a acc))value ==>
   source_fuelRuns(\fuel.source_bulkSpine full(CONS a args)(source_gradeCalls full mode fuel)env d
    (EForall dom body)acc)value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\fuel.source_spineArgumentCheck full(source_gradeCalls full mode fuel)env d a(source_instantiateList acc dom 0)`;
    `\fuel.source_bulkSpine full args(source_gradeCalls full mode fuel)env d body(CONS a acc)`;
    `T`;`value:kexpr`]SOURCE_FUEL_RUNS_COMMON) THEN
  ASM_REWRITE_TAC[SOURCE_SPINE_ARGUMENT_FUEL_MONOTONE;SOURCE_GRADE_SPINE_FUEL_MONOTONE] THEN
  REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_BULK_SPINE;GSYM SOURCE_SPINE_ARGUMENT_CHECK;SOURCE_BIND_SUCCESS] THEN MESON_TAC[]);;
let SOURCE_GRADE_SPINE_NORMALIZED_JOIN = prove
 (`!full mode env args d ty dom body acc a value.
   (~(?A B.ty=EForall A B)) /\
   source_fuelRuns(\fuel.source_call_whnf(source_gradeCalls full mode fuel)env d
    (source_instantiateList acc ty 0))(EForall dom body) /\
   source_fuelRuns(\fuel.source_spineArgumentCheck full(source_gradeCalls full mode fuel)env d a dom)T /\
   source_fuelRuns(\fuel.source_bulkSpine full args(source_gradeCalls full mode fuel)env d body[a])value ==>
   source_fuelRuns(\fuel.source_bulkSpine full(CONS a args)(source_gradeCalls full mode fuel)env d ty acc)value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\fuel.source_call_whnf(source_gradeCalls full mode fuel)env d(source_instantiateList acc ty 0)`;
    `\fuel.source_spineArgumentCheck full(source_gradeCalls full mode fuel)env d a dom`;
    `\fuel.source_bulkSpine full args(source_gradeCalls full mode fuel)env d body[a]`;
    `EForall dom body`;`T`;`value:kexpr`]SOURCE_FUEL_RUNS_THREE) THEN
  ASM_REWRITE_TAC[SOURCE_GRADE_WHNF_FUEL_MONOTONE;SOURCE_SPINE_ARGUMENT_FUEL_MONOTONE;
   SOURCE_GRADE_SPINE_FUEL_MONOTONE] THEN DISCH_THEN(X_CHOOSE_THEN `fuel:num` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `fuel:num` THEN
  STRUCT_CASES_TAC(ISPEC `ty:kexpr`(cases "kexpr")) THEN
  ASM_REWRITE_TAC[SOURCE_BULK_SPINE;SOURCE_BIND_INR;GSYM SOURCE_SPINE_ARGUMENT_CHECK] THEN
  ASM_MESON_TAC[]);;
let SOURCE_CACHED_SPINE_FROM_RECURSIVE_CALLS = prove
 (`!args full mode env r d ty acc st value next.
   source_cachedCallsSim mode env r(source_gradeCalls full mode) /\ source_cachedOK mode env st /\
   source_frame d(source_instantiateList(REVERSE acc)ty 0) /\ ALL(source_frame d)args /\
   source_cachedInferSpine full args r d ty acc st=INR(value,next) ==>
   source_cachedOK mode env next /\ source_frame d value /\
   source_fuelRuns(\fuel.source_bulkSpine full args(source_gradeCalls full mode fuel)env d ty(REVERSE acc))value`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CACHED_SPINE_EMPTY;injectivity "sum";PAIR_EQ;SOURCE_BULK_SPINE;
     SOURCE_FUEL_RUNS_PURE] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP SOURCE_CACHED_SPINE_TRACE) THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [ASM_MESON_TAC[SOURCE_CACHED_SPINE_ARGUMENT_RUN;SOURCE_BULK_PI_ARGUMENT_FRAME;
     SOURCE_GRADE_SPINE_PI_JOIN;REVERSE_APPEND;REVERSE;APPEND];
    ASM_MESON_TAC[SOURCE_CACHED_GRADE_WHNF_RUN;SOURCE_CACHED_SPINE_ARGUMENT_RUN;
     SOURCE_FRAME_PI_PARTS;SOURCE_FRAME_INSTANTIATE;SOURCE_INSTANTIATE_LIST_SINGLE;
     SOURCE_GRADE_SPINE_NORMALIZED_JOIN;REVERSE;APPEND]]);;
let SOURCE_CACHED_APPLICATION_ORIGINAL_RUN = prove
 (`!full mode env r d e st value next.
   source_cachedCallsSim mode env r(source_gradeCalls full mode) /\ source_cachedOK mode env st /\
   source_frame d e /\
   source_cachedBind(source_cachedCallInfer r d(getAppFn e))(\ty.
    source_cachedInferSpine full(getAppArgs e)r d ty [])st=INR(value,next) ==>
   source_cachedOK mode env next /\ source_frame d value /\
   source_fuelRuns(\fuel.source_call_infer(source_gradeCalls full mode fuel)env d e)value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_BIND_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame d(getAppFn e) /\ ALL(source_frame d)(getAppArgs e)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_MKAPPN;MKAPPN_GETAPP];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env interim /\ source_frame d middle /\
    source_fuelRuns(\fuel.source_call_infer(source_gradeCalls full mode fuel)env d(getAppFn e))middle`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_GRADE_INFER_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\ source_frame d value /\
    source_fuelRuns(\fuel.source_bulkSpine full(getAppArgs e)(source_gradeCalls full mode fuel)env d middle [])value`
    STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_SPINE_FROM_RECURSIVE_CALLS;REVERSE;SOURCE_INSTANTIATE_LIST_NIL];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_BULK_SPINE_ORIGINAL_CHAINED_RUN;SOURCE_INSTANTIATE_LIST_NIL;MKAPPN_GETAPP]);;
let SOURCE_CACHED_APPLICATION_FULL_BODY_RUN = prove
 (`!mode env fe r d f a st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d(EApp f a) /\ source_cachedInferBody r fe d(EApp f a)st=INR(value,next) ==>
   source_cachedOK mode env next /\ source_frame d value /\
   ?fuel.source_inferFullBody(source_pureKnot mode fuel)env d(EApp f a)=INR value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_INFER_BODY] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_gradeCalls T mode=source_pureKnot mode` ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM;SOURCE_GRADE_CALLS];ALL_TAC] THEN
  MP_TAC(ISPECL [`T`;`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d:num`;`EApp f a`;
    `st:source_cached_state`;`value:kexpr`;`next:source_cached_state`]
    SOURCE_CACHED_APPLICATION_ORIGINAL_RUN) THEN ASM_REWRITE_TAC[SOURCE_FUEL_RUNS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_TAC `fuel:num`))) THEN
  ASM_REWRITE_TAC[] THEN MP_TAC(SPEC `fuel:num`num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_KNOT_ZERO_NEVER_INFERS];
    EXISTS_TAC `n:num` THEN ASM_MESON_TAC[SOURCE_KNOT_INFER_SLOT]]);;
let SOURCE_CACHED_APPLICATION_IO_BODY_RUN = prove
 (`!mode env fe r d f a st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d(EApp f a) /\
   source_cachedInferIOBody(source_cachedIOView r)fe d(EApp f a)st=INR(value,next) ==>
   source_cachedOK mode env next /\ source_frame d value /\
   ?fuel.source_inferOnlyBody(source_ioView(source_pureKnot mode fuel))env d(EApp f a)=INR value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_INFER_IO_BODY] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_gradeCalls F mode=(\fuel.source_ioView(source_pureKnot mode fuel))` ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM;SOURCE_GRADE_CALLS];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedCallsSim mode env(source_cachedIOView r)(source_gradeCalls F mode)`
    ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_CALLS_SIM_IO];ALL_TAC] THEN
  MP_TAC(ISPECL [`F`;`mode:source_mode`;`env:kenv`;`source_cachedIOView r`;`d:num`;`EApp f a`;
    `st:source_cached_state`;`value:kexpr`;`next:source_cached_state`]
    SOURCE_CACHED_APPLICATION_ORIGINAL_RUN) THEN ASM_REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_IO_VIEW_INFER] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_TAC `fuel:num`))) THEN
  ASM_REWRITE_TAC[] THEN MP_TAC(SPEC `fuel:num`num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC)) THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_PURE_KNOT;SOURCE_CORE_KNOT;SOURCE_CALL_INFERIO;
     SOURCE_FAIL;distinctness "sum"]) THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `n:num` THEN ASM_MESON_TAC[SOURCE_KNOT_IO_SLOT]]);;
let source_cached_spine_simulation_theorems=[
 "SOURCE_CACHED_GRADE_INFER_RUN",SOURCE_CACHED_GRADE_INFER_RUN;
 "SOURCE_CACHED_GRADE_WHNF_RUN",SOURCE_CACHED_GRADE_WHNF_RUN;
 "SOURCE_CACHED_SPINE_ARGUMENT_RUN",SOURCE_CACHED_SPINE_ARGUMENT_RUN;
 "SOURCE_CACHED_SPINE_TRACE",SOURCE_CACHED_SPINE_TRACE;
 "SOURCE_GRADE_SPINE_PI_JOIN",SOURCE_GRADE_SPINE_PI_JOIN;
 "SOURCE_GRADE_SPINE_NORMALIZED_JOIN",SOURCE_GRADE_SPINE_NORMALIZED_JOIN;
 "SOURCE_CACHED_SPINE_FROM_RECURSIVE_CALLS",SOURCE_CACHED_SPINE_FROM_RECURSIVE_CALLS;
 "SOURCE_CACHED_APPLICATION_ORIGINAL_RUN",SOURCE_CACHED_APPLICATION_ORIGINAL_RUN;
 "SOURCE_CACHED_APPLICATION_FULL_BODY_RUN",SOURCE_CACHED_APPLICATION_FULL_BODY_RUN;
 "SOURCE_CACHED_APPLICATION_IO_BODY_RUN",SOURCE_CACHED_APPLICATION_IO_BODY_RUN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED SPINE SIMULATION VERIFIED] %s\n%!" name)source_cached_spine_simulation_theorems;;
