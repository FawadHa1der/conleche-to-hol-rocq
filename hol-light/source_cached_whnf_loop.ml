(* Actual outer weak-head StateT loop, including definition-cache writes.
   Its loop counter is independent of the recursive knot counter. The
   proof constructs pure knot fuel for each successful finite traversal. *)
open Con_leche;;
open Source_inference;;
open Source_whnf_loop;;
open Source_delta;;
open Source_normal_frames;;
open Source_cached_calls;;
open Source_cached_constant_reads;;
open Source_cached_leaf_refinement;;
open Source_cached_effect_simulation;;
open Source_cached_memo_lanes;;
open Source_cached_memo_wrappers;;
open Source_cached_native_reduction;;
open Source_cached_bulk_step_joins;;
open Source_fuel_run_composition;;
open Source_knot_fuel_monotone;;
open Source_success_refinement;;
open Source_refinement_normalization;;
open Source_refinement_primitives;;
let SOURCE_CACHED_WHNF_STEP = new_definition
 `source_cachedWhnfStep r fe d k e=
   source_cachedBind(source_cachedCallWhnfCore r F d e)(\e1.
    source_cachedBind(source_cachedReduceNat r fe d e1)(\native.
     match native with SOME e2->k e2 | NONE->
      source_cachedBind(source_cachedUnfoldDefinition fe e1)(\delta.
       match delta with SOME e2->k e2 | NONE->source_cachedPure e1)))`;;
let SOURCE_CACHED_WHNF_LOOP = new_recursive_definition num_RECURSION
 `(!r fe d e.source_cachedWhnfLoop 0 r fe d e=
    source_cachedThrow(MK_source_error SourceInternal SourceCoreWhnfLoopFuel)) /\
  (!n r fe d e.source_cachedWhnfLoop(SUC n)r fe d e=
    source_cachedWhnfStep r fe d(source_cachedWhnfLoop n r fe d)e)`;;
let SOURCE_CACHED_WHNF_BODY = new_definition
 `source_cachedWhnfBody r fe d e=source_cachedWhnfLoop source_whnfLoopFuel r fe d e`;;
let SOURCE_CACHED_CORE_RUN_LOCAL = prove
 (`!mode env r cheap d e st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d e /\ source_cachedCallWhnfCore r cheap d e st=INR(value,next) ==>
   source_cachedOK mode env next /\ source_frame d value /\
   source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d e)value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_CALLS_SIM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`SourceMemoCore cheap`;`d:num`;`e:kexpr`]) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_UNARY_CALL;SOURCE_CACHED_UNARY_PURE;SOURCE_CACHED_RESULT_SIM] THEN ASM_MESON_TAC[]);;
let SOURCE_KNOT_WHNF_LOOP_MONOTONE = prove
 (`!mode env d n e.source_fuelMonotone(\fuel.source_whnfLoop(source_pureKnot mode fuel)env d n e)`,
  REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN
  MESON_TAC[SOURCE_WHNF_LOOP_REFINES;SOURCE_KNOT_FUEL_REFINES;SOURCE_RESULT_REFINES]);;
let SOURCE_KNOT_NATIVE_MONOTONE = prove
 (`!mode env d e.source_fuelMonotone(\fuel.source_reduceNat(source_pureKnot mode fuel)env d e)`,
  REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN
  MESON_TAC[SOURCE_REDUCE_NAT_REFINES;SOURCE_KNOT_FUEL_REFINES;SOURCE_RESULT_REFINES]);;
let SOURCE_WHNF_FUELED_NATIVE_JOIN = prove
 (`!mode env d n e e1 e2 value.
   source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)F env d e)e1 /\
   source_fuelRuns(\fuel.source_reduceNat(source_pureKnot mode fuel)env d e1)(SOME e2) /\
   source_fuelRuns(\fuel.source_whnfLoop(source_pureKnot mode fuel)env d n e2)value ==>
   source_fuelRuns(\fuel.source_whnfLoop(source_pureKnot mode fuel)env d(SUC n)e)value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\fuel.source_call_whnfcore(source_pureKnot mode fuel)F env d e`;
    `\fuel.source_reduceNat(source_pureKnot mode fuel)env d e1`;
    `\fuel.source_whnfLoop(source_pureKnot mode fuel)env d n e2`;
    `e1:kexpr`;`SOME e2`;`value:kexpr`]SOURCE_FUEL_RUNS_THREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_KNOT_WHNF_LOOP_MONOTONE;SOURCE_KNOT_NATIVE_MONOTONE] THEN
    MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE];
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN EXISTS_TAC `fuel:num` THEN
    ASM_REWRITE_TAC[SOURCE_WHNF_LOOP;SOURCE_WHNF_STEP;SOURCE_BIND_INR]]);;
let SOURCE_WHNF_FUELED_DELTA_JOIN = prove
 (`!mode env d n e e1 e2 value.
   source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)F env d e)e1 /\
   source_fuelRuns(\fuel.source_reduceNat(source_pureKnot mode fuel)env d e1)NONE /\
   source_unfoldDefinition env e1=SOME e2 /\
   source_fuelRuns(\fuel.source_whnfLoop(source_pureKnot mode fuel)env d n e2)value ==>
   source_fuelRuns(\fuel.source_whnfLoop(source_pureKnot mode fuel)env d(SUC n)e)value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\fuel.source_call_whnfcore(source_pureKnot mode fuel)F env d e`;
    `\fuel.source_reduceNat(source_pureKnot mode fuel)env d e1`;
    `\fuel.source_whnfLoop(source_pureKnot mode fuel)env d n e2`;
    `e1:kexpr`;`NONE:kexpr option`;`value:kexpr`]SOURCE_FUEL_RUNS_THREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_KNOT_WHNF_LOOP_MONOTONE;SOURCE_KNOT_NATIVE_MONOTONE] THEN
    MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE];
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN EXISTS_TAC `fuel:num` THEN
    ASM_REWRITE_TAC[SOURCE_WHNF_LOOP;SOURCE_WHNF_STEP;SOURCE_BIND_INR]]);;
let SOURCE_WHNF_FUELED_STUCK_JOIN = prove
 (`!mode env d n e e1.
   source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)F env d e)e1 /\
   source_fuelRuns(\fuel.source_reduceNat(source_pureKnot mode fuel)env d e1)NONE /\
   source_unfoldDefinition env e1=NONE ==>
   source_fuelRuns(\fuel.source_whnfLoop(source_pureKnot mode fuel)env d(SUC n)e)e1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\fuel.source_call_whnfcore(source_pureKnot mode fuel)F env d e`;
    `\fuel.source_reduceNat(source_pureKnot mode fuel)env d e1`;`e1:kexpr`;`NONE:kexpr option`]SOURCE_FUEL_RUNS_COMMON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_KNOT_NATIVE_MONOTONE] THEN
    MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE];
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN EXISTS_TAC `fuel:num` THEN
    ASM_REWRITE_TAC[SOURCE_WHNF_LOOP;SOURCE_WHNF_STEP;SOURCE_BIND_INR]]);;
let SOURCE_CACHED_WHNF_LOOP_TRACE = prove
 (`!n r fe d e st value next.source_cachedWhnfLoop(SUC n)r fe d e st=INR(value,next) ==>
   ?e1 native s1 s2.source_cachedCallWhnfCore r F d e st=INR(e1,s1) /\
    source_cachedReduceNat r fe d e1 s1=INR(native,s2) /\
    ((?e2.native=SOME e2 /\ source_cachedWhnfLoop n r fe d e2 s2=INR(value,next)) \/
     (native=NONE /\ ?delta s3.source_cachedUnfoldDefinition fe e1 s2=INR(delta,s3) /\
       ((?e2.delta=SOME e2 /\ source_cachedWhnfLoop n r fe d e2 s3=INR(value,next)) \/
        (delta=NONE /\ value=e1 /\ next=s3))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_WHNF_LOOP;SOURCE_CACHED_WHNF_STEP;SOURCE_CACHED_BIND_RUN] THEN
  REPEAT STRIP_TAC THEN
  (fun (asl,w as g)->let th=find(fun th->can(find_term(fun tm->let h,args=strip_comb tm in
    is_const h && fst(dest_const h)="_MATCH" && length args=2))(concl th))(map snd asl) in
   let tm=find_term(fun tm->let h,args=strip_comb tm in
    is_const h && fst(dest_const h)="_MATCH" && length args=2)(concl th) in
   STRUCT_CASES_TAC(ISPEC(hd(snd(strip_comb tm)))(cases "option"))g) THEN
  RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_BIND_RUN]) THEN
  REPEAT(FIRST_X_ASSUM(CHOOSE_THEN STRIP_ASSUME_TAC)) THEN
  TRY((fun (asl,w as g)->let th=find(fun th->can(find_term(fun tm->let h,args=strip_comb tm in
    is_const h && fst(dest_const h)="_MATCH" && length args=2))(concl th))(map snd asl) in
   let tm=find_term(fun tm->let h,args=strip_comb tm in
    is_const h && fst(dest_const h)="_MATCH" && length args=2)(concl th) in
   STRUCT_CASES_TAC(ISPEC(hd(snd(strip_comb tm)))(cases "option"))g)) THEN
  RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_PURE_RUN]) THEN ASM_MESON_TAC[]);;
let SOURCE_CACHED_WHNF_LOOP_SIMULATION = prove
 (`!n mode env fe r d e st value next.
   source_envScoped env /\ source_cachedCallsSim mode env r(source_pureKnot mode) /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   source_cachedOK mode env st /\ source_frame d e /\
   source_cachedWhnfLoop n r fe d e st=INR(value,next) ==>
   source_cachedOK mode env next /\ source_frame d value /\
   source_fuelRuns(\fuel.source_whnfLoop(source_pureKnot mode fuel)env d n e)value`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CACHED_WHNF_LOOP;SOURCE_CACHED_THROW;distinctness "sum"];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`n:num`;`r:source_cached_calls`;`fe:source_indexed_env`;`d:num`;`e:kexpr`;
    `st:source_cached_state`;`value:kexpr`;`next:source_cached_state`]SOURCE_CACHED_WHNF_LOOP_TRACE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e1:kexpr`(X_CHOOSE_THEN `native:kexpr option`
    (X_CHOOSE_THEN `s1:source_cached_state`(X_CHOOSE_THEN `s2:source_cached_state`
     (CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))))) THEN
  SUBGOAL_THEN `source_cachedOK mode env s1 /\ source_frame d e1 /\
    source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)F env d e)e1`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_CORE_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s2 /\
    source_fuelRuns(\fuel.source_reduceNat(source_pureKnot mode fuel)env d e1)native`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_REDUCE_NAT_SIMULATION];ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN2
    (X_CHOOSE_THEN `e2:kexpr` STRIP_ASSUME_TAC)
    (CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `delta:kexpr option`
     (X_CHOOSE_THEN `s3:source_cached_state`(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))) THENL
   [SUBGOAL_THEN `source_frame d e2` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_CACHED_NATIVE_OUTPUT_FRAME];ALL_TAC] THEN
    ASM_MESON_TAC[SOURCE_WHNF_FUELED_NATIVE_JOIN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s3 /\ source_unfoldDefinition env e1=delta` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_UNFOLD_RUN];ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN2(X_CHOOSE_THEN `e2:kexpr` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) THENL
   [SUBGOAL_THEN `source_frame d e2` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_DELTA_OUTPUT_FRAME];ALL_TAC] THEN
    ASM_MESON_TAC[SOURCE_WHNF_FUELED_DELTA_JOIN];
    ASM_MESON_TAC[SOURCE_WHNF_FUELED_STUCK_JOIN]]);;
let SOURCE_CACHED_WHNF_BODY_SIMULATION = prove
 (`!mode env fe r d e st value next.
   source_envScoped env /\ source_cachedCallsSim mode env r(source_pureKnot mode) /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   source_cachedOK mode env st /\ source_frame d e /\
   source_cachedWhnfBody r fe d e st=INR(value,next) ==>
   source_cachedOK mode env next /\ source_frame d value /\
   ?fuel.source_whnfBody(source_pureKnot mode fuel)env d e=INR value`,
  REWRITE_TAC[SOURCE_CACHED_WHNF_BODY;SOURCE_WHNF_BODY] THEN
  MESON_TAC[SOURCE_CACHED_WHNF_LOOP_SIMULATION;SOURCE_FUEL_RUNS]);;
let SOURCE_CACHED_MEMO_WHNF = prove
 (`!mode env fe r d e st value next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   source_cachedCallsSim mode env r(source_pureKnot mode) /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   source_cachedOK mode env st /\ source_frame d e /\
   source_cachedMemoUnary SourceMemoWhnf(source_cachedWhnfBody r fe)d e st=INR(value,next) ==>
   source_cachedOK mode env next /\ source_frame d value /\
   ?fuel.source_call_whnf(source_pureKnot mode fuel)env d e=INR value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`SourceMemoWhnf`;`mode:source_mode`;`env:kenv`;
    `source_cachedWhnfBody r fe`;`d:num`;`e:kexpr`;`st:source_cached_state`;
    `value:kexpr`;`next:source_cached_state`]SOURCE_CACHED_MEMO_UNARY_FROM_BODY) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_UNARY_PURE;SOURCE_CACHED_UNARY_BODY] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_WHNF_BODY_SIMULATION];MESON_TAC[]]);;
let source_cached_whnf_loop_theorems=[
 "SOURCE_CACHED_CORE_RUN_LOCAL",SOURCE_CACHED_CORE_RUN_LOCAL;
 "SOURCE_KNOT_WHNF_LOOP_MONOTONE",SOURCE_KNOT_WHNF_LOOP_MONOTONE;
 "SOURCE_KNOT_NATIVE_MONOTONE",SOURCE_KNOT_NATIVE_MONOTONE;
 "SOURCE_WHNF_FUELED_NATIVE_JOIN",SOURCE_WHNF_FUELED_NATIVE_JOIN;
 "SOURCE_WHNF_FUELED_DELTA_JOIN",SOURCE_WHNF_FUELED_DELTA_JOIN;
 "SOURCE_WHNF_FUELED_STUCK_JOIN",SOURCE_WHNF_FUELED_STUCK_JOIN;
 "SOURCE_CACHED_WHNF_LOOP_TRACE",SOURCE_CACHED_WHNF_LOOP_TRACE;
 "SOURCE_CACHED_WHNF_LOOP_SIMULATION",SOURCE_CACHED_WHNF_LOOP_SIMULATION;
 "SOURCE_CACHED_WHNF_BODY_SIMULATION",SOURCE_CACHED_WHNF_BODY_SIMULATION;
 "SOURCE_CACHED_MEMO_WHNF",SOURCE_CACHED_MEMO_WHNF];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED WHNF LOOP VERIFIED] %s\n%!" name)source_cached_whnf_loop_theorems;;
