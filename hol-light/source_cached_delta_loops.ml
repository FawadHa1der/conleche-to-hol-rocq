(* Actual bounded equality loops. The loop count is unchanged; the proof
   composes finite witnesses for original recursive calls independently. *)
open Con_leche;;
open Source_inference;;
open Source_lambda;;
open Source_defeq_body;;
open Source_syntax;;
open Source_io;;
open Source_projection;;
open Source_cached_calls;;
open Source_cached_effect_simulation;;
open Source_cached_comparison_lists;;
open Source_cached_quick_equality;;
open Source_cached_delta_step;;
open Source_cached_native_reduction;;
open Source_cached_whnf_loop;;
open Source_cached_projection_reduction;;
open Source_fuel_run_composition;;
open Source_success_refinement;;
open Source_knot_fuel_monotone;;
open Source_refinement_inference;;
open Source_refinement_equality;;
open Source_refinement_normalization;;
let SOURCE_CACHED_LAZY_DELTA_REDUCTION = new_recursive_definition num_RECURSION
 `(!mode r fe d a b.source_cachedLazyDeltaReduction 0 mode r fe d a b=
    source_cachedThrow(MK_source_error SourceInternal SourceCoreWhnfLoopFuel)) /\
  (!n mode r fe d a b.source_cachedLazyDeltaReduction(SUC n)mode r fe d a b=
   source_cachedBind(source_cachedDefeqOffset r d a b)(\off.match off with
    SOME v->source_cachedPure(SourceLazyVerdict v) | NONE->
    source_cachedBind(if source_eagerMode mode \/ (source_fvarRange a=0 /\ source_fvarRange b=0)
     then source_cachedReduceNat r fe d a else source_cachedPure NONE)(\an.match an with
      SOME a2->source_cachedBind(source_cachedCallDefeq r d a2 b)(\v.source_cachedPure(SourceLazyVerdict v))
     | NONE->source_cachedBind(if source_eagerMode mode \/ (source_fvarRange a=0 /\ source_fvarRange b=0)
       then source_cachedReduceNat r fe d b else source_cachedPure NONE)(\bn.match bn with
        SOME b2->source_cachedBind(source_cachedCallDefeq r d a b2)(\v.source_cachedPure(SourceLazyVerdict v))
       | NONE->source_cachedBind(source_cachedLazyDeltaStep mode r fe d a b)(\q.match q with
          SourceDeltaCont a2 b2->source_cachedLazyDeltaReduction n mode r fe d a2 b2
         | SourceDeltaEq->source_cachedPure(SourceLazyVerdict T)
         | SourceDeltaDiff->source_cachedPure(SourceLazyVerdict F)
         | SourceDeltaUnknown->source_cachedPure(SourceLazyStuck a b))))))`;;
let SOURCE_CACHED_LAZY_DELTA_PROJ_REDUCTION = new_recursive_definition num_RECURSION
 `(!mode r fe d sn i a b.source_cachedLazyDeltaProjReduction 0 mode r fe d sn i a b=
    source_cachedThrow(MK_source_error SourceInternal SourceCoreWhnfLoopFuel)) /\
  (!n mode r fe d sn i a b.source_cachedLazyDeltaProjReduction(SUC n)mode r fe d sn i a b=
   source_cachedBind(source_cachedLazyDeltaStep mode r fe d a b)(\q.match q with
    SourceDeltaCont a2 b2->source_cachedLazyDeltaProjReduction n mode r fe d sn i a2 b2
   | SourceDeltaEq->source_cachedPure T
   | _->source_cachedBind(source_cachedReduceProjection mode r fe d sn i a)(\left.match left with
     SOME x->source_cachedBind(source_cachedReduceProjection mode r fe d sn i b)(\right.match right with
      SOME y->source_cachedCallDefeq r d x y | NONE->source_cachedCallDefeq r d a b)
    | NONE->source_cachedCallDefeq r d a b)))`;;
let SOURCE_CACHED_DEFEQ_PROJ_PAIR = new_definition
 `source_cachedDefeqProjPair mode r fe d a b=match a,b with EProj s1 i1 e1,EProj s2 i2 e2->
   if s1=s2 /\ i1=i2 then
    source_cachedLazyDeltaProjReduction source_defeqLoopFuel mode r fe d s1 i1 e1 e2
   else source_cachedPure F | _->source_cachedPure F`;;
let SOURCE_KNOT_LAZY_LOOPS_MONOTONE = prove
 (`(!n mode env d a b.source_fuelMonotone
    (\fuel.source_lazyDeltaReduction mode(source_pureKnot mode fuel)env d n a b)) /\
   (!n mode env d sn i a b.source_fuelMonotone
    (\fuel.source_lazyDeltaProjReduction mode(source_pureKnot mode fuel)env d sn i n a b)) /\
   (!mode env d a b.source_fuelMonotone
    (\fuel.source_defeqOffset(source_pureKnot mode fuel)env d a b)) /\
   (!mode env d sn i e.source_fuelMonotone
    (\fuel.source_reduceProjCore mode(source_pureKnot mode fuel)env d sn i e))`,
  REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN
  MESON_TAC[SOURCE_LAZY_DELTA_REFINES;SOURCE_LAZY_DELTA_PROJ_REFINES;
   SOURCE_DEFEQ_OFFSET_REFINES;SOURCE_REDUCE_PROJ_CORE_REFINES;
   SOURCE_KNOT_FUEL_REFINES;SOURCE_RESULT_REFINES]);;
let SOURCE_CACHED_LAZY_DELTA_TRACE = prove
 (`!n mode r fe d a b st value next.
   source_cachedLazyDeltaReduction(SUC n)mode r fe d a b st=INR(value,next) <=>
   ?off first.source_cachedDefeqOffset r d a b st=INR(off,first) /\
    ((?v.off=SOME v /\ value=SourceLazyVerdict v /\ next=first) \/
     (off=NONE /\ ?an second.
      (if source_eagerMode mode \/ (source_fvarRange a=0 /\ source_fvarRange b=0)
       then source_cachedReduceNat r fe d a else source_cachedPure NONE)first=INR(an,second) /\
      ((?a2 v.an=SOME a2 /\ source_cachedCallDefeq r d a2 b second=INR(v,next) /\ value=SourceLazyVerdict v) \/
       (an=NONE /\ ?bn third.
        (if source_eagerMode mode \/ (source_fvarRange a=0 /\ source_fvarRange b=0)
         then source_cachedReduceNat r fe d b else source_cachedPure NONE)second=INR(bn,third) /\
        ((?b2 v.bn=SOME b2 /\ source_cachedCallDefeq r d a b2 third=INR(v,next) /\ value=SourceLazyVerdict v) \/
         (bn=NONE /\ ?q fourth.source_cachedLazyDeltaStep mode r fe d a b third=INR(q,fourth) /\
          ((?a2 b2.q=SourceDeltaCont a2 b2 /\
            source_cachedLazyDeltaReduction n mode r fe d a2 b2 fourth=INR(value,next)) \/
           (q=SourceDeltaEq /\ value=SourceLazyVerdict T /\ next=fourth) \/
           (q=SourceDeltaDiff /\ value=SourceLazyVerdict F /\ next=fourth) \/
           (q=SourceDeltaUnknown /\ value=SourceLazyStuck a b /\ next=fourth))))))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_LAZY_DELTA_REDUCTION;
   SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN] THEN
  REPEAT(FIRST[source_refinement_match_case_tac;source_refinement_cond_tac] THEN ASM_REWRITE_TAC[]) THEN
  MESON_TAC[cases "option";cases "source_delta_step";
   injectivity "option";distinctness "option";injectivity "source_delta_step";
   distinctness "source_delta_step"]);;
let SOURCE_CACHED_LAZY_DELTA_SIMULATION = prove
 (`!n mode env fe r d a b st value next.source_envScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d a /\ source_frame d b /\
   source_cachedLazyDeltaReduction n mode r fe d a b st=INR(value,next) ==>
   source_cachedOK mode env next /\
   (!x y.value=SourceLazyStuck x y ==> source_frame d x /\ source_frame d y) /\
   source_fuelRuns(\fuel.source_lazyDeltaReduction mode(source_pureKnot mode fuel)env d n a b)value`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CACHED_LAZY_DELTA_REDUCTION;SOURCE_CACHED_THROW;distinctness "sum"];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`n:num`;`mode:source_mode`;`r:source_cached_calls`;`fe:source_indexed_env`;
   `d:num`;`a:kexpr`;`b:kexpr`;`st:source_cached_state`;`value:source_lazy_result`;`next:source_cached_state`]
   SOURCE_CACHED_LAZY_DELTA_TRACE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `off:bool option`(X_CHOOSE_THEN `first:source_cached_state` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_cachedOK mode env first /\
   source_fuelRuns(\fuel.source_defeqOffset(source_pureKnot mode fuel)env d a b)off`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_OFFSET_SIMULATION];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_LAZY_DELTA_REDUCTION] THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC) THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `v:bool` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[SOURCE_FUEL_RUNS] THEN
    ASM_MESON_TAC[SOURCE_BIND_INR;distinctness "source_lazy_result"];ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(CHOOSE_THEN STRIP_ASSUME_TAC)) THEN
  ASM_CASES_TAC `source_eagerMode mode \/ (source_fvarRange a=0 /\ source_fvarRange b=0)` THEN
  RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_PURE_RUN]) THEN ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM DISJ_CASES_TAC) THEN
  REPEAT(FIRST_X_ASSUM(CHOOSE_THEN STRIP_ASSUME_TAC)) THEN
  ASM_SIMP_TAC[SOURCE_FUEL_RUNS_BIND;SOURCE_KNOT_LAZY_LOOPS_MONOTONE;
   SOURCE_KNOT_NATIVE_MONOTONE;SOURCE_KNOT_BINARY_FAMILY_MONOTONE;
   SOURCE_KNOT_DELTA_FAMILIES_MONOTONE;SOURCE_FUEL_MONOTONE_BIND;
   SOURCE_FUEL_MONOTONE_PURE;SOURCE_FUEL_RUNS_PURE] THEN
  ASM_MESON_TAC[SOURCE_CACHED_REDUCE_NAT_SIMULATION;SOURCE_CACHED_NATIVE_OUTPUT_FRAME;
   SOURCE_CACHED_DEFEQ_RUN_LOCAL;SOURCE_CACHED_LAZY_DELTA_STEP_SIMULATION;
   SOURCE_FUEL_RUNS_BIND;SOURCE_FUEL_RUNS_COMMON;SOURCE_KNOT_LAZY_LOOPS_MONOTONE;
   SOURCE_KNOT_NATIVE_MONOTONE;SOURCE_KNOT_BINARY_FAMILY_MONOTONE;
   SOURCE_KNOT_DELTA_FAMILIES_MONOTONE;distinctness "source_lazy_result";
   injectivity "source_lazy_result"]);;
let SOURCE_CACHED_LAZY_PROJ_TRACE = prove
 (`!n mode r fe d sn i a b st value next.
   source_cachedLazyDeltaProjReduction(SUC n)mode r fe d sn i a b st=INR(value,next) <=>
   ?q first.source_cachedLazyDeltaStep mode r fe d a b st=INR(q,first) /\
    ((?a2 b2.q=SourceDeltaCont a2 b2 /\
      source_cachedLazyDeltaProjReduction n mode r fe d sn i a2 b2 first=INR(value,next)) \/
     (q=SourceDeltaEq /\ value=T /\ next=first) \/
     ((q=SourceDeltaDiff \/ q=SourceDeltaUnknown) /\ ?left second.
       source_cachedReduceProjection mode r fe d sn i a first=INR(left,second) /\
       ((left=NONE /\ source_cachedCallDefeq r d a b second=INR(value,next)) \/
        (?x right third.left=SOME x /\
         source_cachedReduceProjection mode r fe d sn i b second=INR(right,third) /\
         ((right=NONE /\ source_cachedCallDefeq r d a b third=INR(value,next)) \/
          (?y.right=SOME y /\ source_cachedCallDefeq r d x y third=INR(value,next)))))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_LAZY_DELTA_PROJ_REDUCTION;
   SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN] THEN
  REPEAT(FIRST[source_refinement_match_case_tac;source_refinement_cond_tac] THEN ASM_REWRITE_TAC[]) THEN
  MESON_TAC[cases "option";cases "source_delta_step";
   injectivity "option";distinctness "option";injectivity "source_delta_step";
   distinctness "source_delta_step"]);;
let SOURCE_CACHED_LAZY_PROJ_SIMULATION = prove
 (`!n mode env fe r d sn i a b st value next.source_envScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d a /\ source_frame d b /\
   source_cachedLazyDeltaProjReduction n mode r fe d sn i a b st=INR(value,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_lazyDeltaProjReduction mode(source_pureKnot mode fuel)env d sn i n a b)value`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CACHED_LAZY_DELTA_PROJ_REDUCTION;SOURCE_CACHED_THROW;distinctness "sum"];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`n:num`;`mode:source_mode`;`r:source_cached_calls`;`fe:source_indexed_env`;
   `d:num`;`sn:kname`;`i:num`;`a:kexpr`;`b:kexpr`;`st:source_cached_state`;`value:bool`;
   `next:source_cached_state`]SOURCE_CACHED_LAZY_PROJ_TRACE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:source_delta_step`(X_CHOOSE_THEN `first:source_cached_state` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_cachedOK mode env first /\
   (!x y.q=SourceDeltaCont x y ==> source_frame d x /\ source_frame d y) /\
   source_fuelRuns(\fuel.source_lazyDeltaStep mode(source_pureKnot mode fuel)env d a b)q`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_LAZY_DELTA_STEP_SIMULATION];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_LAZY_DELTA_PROJ_REDUCTION] THEN
  REPEAT(FIRST_X_ASSUM DISJ_CASES_TAC) THEN
  REPEAT(FIRST_X_ASSUM(CHOOSE_THEN STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[SOURCE_FUEL_RUNS_BIND;SOURCE_KNOT_LAZY_LOOPS_MONOTONE;
   SOURCE_KNOT_BINARY_FAMILY_MONOTONE;SOURCE_KNOT_DELTA_FAMILIES_MONOTONE;
   SOURCE_FUEL_MONOTONE_BIND;SOURCE_FUEL_MONOTONE_PURE;SOURCE_FUEL_RUNS_PURE] THEN
  ASM_MESON_TAC[SOURCE_CACHED_PROJECTION_SIMULATION;SOURCE_CACHED_PROJECTION_OUTPUT_FRAME;
   SOURCE_CACHED_DEFEQ_RUN_LOCAL;SOURCE_FUEL_RUNS_BIND;SOURCE_FUEL_RUNS_COMMON;
   SOURCE_KNOT_LAZY_LOOPS_MONOTONE;SOURCE_KNOT_BINARY_FAMILY_MONOTONE;
   SOURCE_KNOT_DELTA_FAMILIES_MONOTONE]);;
let SOURCE_CACHED_PROJ_PAIR_SIMULATION = prove
 (`!mode env fe r d a b st value next.source_envScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d a /\ source_frame d b /\ source_cachedDefeqProjPair mode r fe d a b st=INR(value,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_defeqProjPair mode(source_pureKnot mode fuel)env d a b)value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  STRUCT_CASES_TAC(ISPEC `a:kexpr`(cases "kexpr")) THEN
  STRUCT_CASES_TAC(ISPEC `b:kexpr`(cases "kexpr")) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_DEFEQ_PROJ_PAIR]) THEN
  REWRITE_TAC[SOURCE_DEFEQ_PROJ_PAIR] THEN
  REPEAT(source_refinement_cond_tac THEN ASM_REWRITE_TAC[] THEN
   RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_PURE_RUN])) THEN
  ASM_MESON_TAC[SOURCE_CACHED_LAZY_PROJ_SIMULATION;SOURCE_FRAME_PROJ;
   SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_PURE]);;
let source_cached_delta_loops_theorems=[
 "SOURCE_KNOT_LAZY_LOOPS_MONOTONE",SOURCE_KNOT_LAZY_LOOPS_MONOTONE;
 "SOURCE_CACHED_LAZY_DELTA_TRACE",SOURCE_CACHED_LAZY_DELTA_TRACE;
 "SOURCE_CACHED_LAZY_DELTA_SIMULATION",SOURCE_CACHED_LAZY_DELTA_SIMULATION;
 "SOURCE_CACHED_LAZY_PROJ_TRACE",SOURCE_CACHED_LAZY_PROJ_TRACE;
 "SOURCE_CACHED_LAZY_PROJ_SIMULATION",SOURCE_CACHED_LAZY_PROJ_SIMULATION;
 "SOURCE_CACHED_PROJ_PAIR_SIMULATION",SOURCE_CACHED_PROJ_PAIR_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED DELTA LOOPS VERIFIED] %s\n%!" name)source_cached_delta_loops_theorems;;
