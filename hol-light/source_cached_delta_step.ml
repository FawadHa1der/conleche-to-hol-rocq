(* The actual lazy-delta dispatcher. In the two-sided branch both stored
   value reads run, left then right, before their option results are
   inspected. A failed left unfold therefore does not erase right writes. *)
open Con_leche;;
open Source_inference;;
open Source_lambda;;
open Source_delta;;
open Source_defeq_body;;
open Source_normal_frames;;
open Source_indexed_env;;
open Source_cached_calls;;
open Source_cached_effect_simulation;;
open Source_cached_memo_lanes;;
open Source_cached_leaf_refinement;;
open Source_cached_whnf_loop;;
open Source_cached_comparison_lists;;
open Source_cached_quick_equality;;
open Source_cached_bulk_step_joins;;
open Source_fuel_run_composition;;
open Source_success_refinement;;
open Source_knot_fuel_monotone;;
open Source_refinement_inference;;
open Source_refinement_primitives;;
open Source_refinement_equality;;
let SOURCE_INDEXED_UNFOLDABLE_HEAD = new_definition
 `source_indexedUnfoldableHead fe e <=> match getAppFn e with
   EConst n us->source_unfoldableFound(source_indexedFind fe n)us | _->F`;;
let SOURCE_INDEXED_HEAD_HINT = new_definition
 `source_indexedHeadHint fe e=match getAppFn e with
   EConst n us->source_headHintFound(source_indexedFind fe n) | _->HintOpaque`;;
let SOURCE_CACHED_DELTA_QUICK = new_definition
 `source_cachedDeltaQuick mode r d a b=source_cachedBind(source_cachedQuickDefeq mode r d a b)
   (\q.source_cachedPure(match q with SOME T->SourceDeltaEq | SOME F->SourceDeltaDiff
    | NONE->SourceDeltaCont a b))`;;
let SOURCE_CACHED_DELTA_LEFT = new_definition
 `source_cachedDeltaLeft mode r fe d a b=
   source_cachedBind(source_cachedUnfoldDefinition fe a)(\out.match out with
    SOME a2->source_cachedBind(source_cachedCallWhnfCore r T d a2)
     (\a3.source_cachedDeltaQuick mode r d a3 b) | NONE->source_cachedPure SourceDeltaUnknown)`;;
let SOURCE_CACHED_DELTA_RIGHT = new_definition
 `source_cachedDeltaRight mode r fe d a b=
   source_cachedBind(source_cachedUnfoldDefinition fe b)(\out.match out with
    SOME b2->source_cachedBind(source_cachedCallWhnfCore r T d b2)
     (\b3.source_cachedDeltaQuick mode r d a b3) | NONE->source_cachedPure SourceDeltaUnknown)`;;
let SOURCE_CACHED_DELTA_BOTH = new_definition
 `source_cachedDeltaBoth mode r fe d a b=
   source_cachedBind(source_cachedUnfoldDefinition fe a)(\left.
    source_cachedBind(source_cachedUnfoldDefinition fe b)(\right.match left,right with
     SOME a2,SOME b2->source_cachedBind(source_cachedCallWhnfCore r T d a2)(\a3.
      source_cachedBind(source_cachedCallWhnfCore r T d b2)(\b3.
       source_cachedDeltaQuick mode r d a3 b3)) | _->source_cachedPure SourceDeltaUnknown))`;;
let SOURCE_CACHED_LAZY_DELTA_STEP = new_definition
 `source_cachedLazyDeltaStep mode r fe d a b=
   if source_indexedUnfoldableHead fe a then if source_indexedUnfoldableHead fe b then
    let ha=source_indexedHeadHint fe a in let hb=source_indexedHeadHint fe b in
    if source_hintLt hb ha then source_cachedDeltaLeft mode r fe d a b else
    if source_hintLt ha hb then source_cachedDeltaRight mode r fe d a b else
    source_cachedBind(if source_sameRegular ha hb /\ source_sameConstHeads a b
     then source_cachedDefeqSpine r d a b else source_cachedPure F)
     (\same.if same then source_cachedPure SourceDeltaEq else source_cachedDeltaBoth mode r fe d a b)
   else source_cachedBind(source_cachedTryUnfoldProjApp r d b)(\bp.match bp with
    SOME b2->source_cachedDeltaQuick mode r d a b2 | NONE->source_cachedDeltaLeft mode r fe d a b)
   else if source_indexedUnfoldableHead fe b then
    source_cachedBind(source_cachedTryUnfoldProjApp r d a)(\ap.match ap with
     SOME a2->source_cachedDeltaQuick mode r d a2 b | NONE->source_cachedDeltaRight mode r fe d a b)
   else source_cachedPure SourceDeltaUnknown`;;
let SOURCE_INDEXED_DELTA_GUARDS = prove
 (`!fe env. (!name.source_indexedFind fe name=Env_find env name) ==>
   (!e.source_indexedUnfoldableHead fe e <=> source_unfoldableHead env e) /\
   (!e.source_indexedHeadHint fe e=source_headHint env e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[SOURCE_INDEXED_UNFOLDABLE_HEAD;SOURCE_INDEXED_HEAD_HINT;
   SOURCE_UNFOLDABLE_HEAD;SOURCE_UNFOLDABLE_AT;SOURCE_HEAD_HINT]);;
let SOURCE_KNOT_DELTA_FAMILIES_MONOTONE = prove
 (`(!mode env d a b.source_fuelMonotone
    (\fuel.source_deltaQuick mode(source_pureKnot mode fuel)env d a b)) /\
   (!mode env d a b.source_fuelMonotone
    (\fuel.source_deltaLeft mode(source_pureKnot mode fuel)env d a b)) /\
   (!mode env d a b.source_fuelMonotone
    (\fuel.source_deltaRight mode(source_pureKnot mode fuel)env d a b)) /\
   (!mode env d a b.source_fuelMonotone
    (\fuel.source_deltaBoth mode(source_pureKnot mode fuel)env d a b)) /\
   (!mode env d a b.source_fuelMonotone
    (\fuel.source_lazyDeltaStep mode(source_pureKnot mode fuel)env d a b))`,
  REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN
  MESON_TAC[SOURCE_DELTA_QUICK_REFINES;SOURCE_DELTA_LEFT_REFINES;
   SOURCE_DELTA_RIGHT_REFINES;SOURCE_DELTA_BOTH_REFINES;
   SOURCE_LAZY_DELTA_STEP_REFINES;SOURCE_KNOT_FUEL_REFINES;SOURCE_RESULT_REFINES]);;
let SOURCE_CACHED_DELTA_QUICK_SIMULATION = prove
 (`!mode env r d a b st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d a /\ source_frame d b /\ source_cachedDeltaQuick mode r d a b st=INR(value,next) ==>
   source_cachedOK mode env next /\
   (!x y.value=SourceDeltaCont x y ==> source_frame d x /\ source_frame d y) /\
   source_fuelRuns(\fuel.source_deltaQuick mode(source_pureKnot mode fuel)env d a b)value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_DELTA_QUICK;
   SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?q.source_cachedQuickDefeq mode r d a b st=INR(q,next) /\
   value=(match q with SOME T->SourceDeltaEq | SOME F->SourceDeltaDiff | NONE->SourceDeltaCont a b)`
   (X_CHOOSE_THEN `q:bool option` STRIP_ASSUME_TAC) THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_quickDefEq mode(source_pureKnot mode fuel)env d a b)q`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_QUICK_SIMULATION];ALL_TAC] THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `ok:bool` SUBST_ALL_TAC)
   (ISPEC `q:bool option`(cases "option")) THENL [ALL_TAC;BOOL_CASES_TAC `ok:bool`] THEN
  ASM_REWRITE_TAC[SOURCE_DELTA_QUICK;
   SOURCE_FUEL_RUNS;distinctness "source_delta_step";injectivity "source_delta_step"] THEN
  ASM_MESON_TAC[SOURCE_BIND_INR]);;
let SOURCE_CACHED_DELTA_LEFT_SIMULATION = prove
 (`!mode env fe r d a b st value next.source_envScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d a /\ source_frame d b /\ source_cachedDeltaLeft mode r fe d a b st=INR(value,next) ==>
   source_cachedOK mode env next /\
   (!x y.value=SourceDeltaCont x y ==> source_frame d x /\ source_frame d y) /\
   source_fuelRuns(\fuel.source_deltaLeft mode(source_pureKnot mode fuel)env d a b)value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?out first.source_cachedUnfoldDefinition fe a st=INR(out,first) /\
   (match out with SOME a2->source_cachedBind(source_cachedCallWhnfCore r T d a2)
    (\a3.source_cachedDeltaQuick mode r d a3 b)first | NONE->source_cachedPure SourceDeltaUnknown first)=INR(value,next)`
   (X_CHOOSE_THEN `out:kexpr option`(X_CHOOSE_THEN `first:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_CACHED_DELTA_LEFT;SOURCE_CACHED_BIND_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env first /\ source_unfoldDefinition env a=out`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_UNFOLD_RUN];ALL_TAC] THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `a2:kexpr` SUBST_ALL_TAC)
   (ISPEC `out:kexpr option`(cases "option")) THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_PURE_RUN]) THEN
    ASM_REWRITE_TAC[SOURCE_DELTA_LEFT;SOURCE_FUEL_RUNS_PURE;distinctness "source_delta_step"] THEN
    ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d a2` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_DELTA_OUTPUT_FRAME];ALL_TAC] THEN
  SUBGOAL_THEN `?a3 second.source_cachedCallWhnfCore r T d a2 first=INR(a3,second) /\
   source_cachedDeltaQuick mode r d a3 b second=INR(value,next)`
   (X_CHOOSE_THEN `a3:kexpr`(X_CHOOSE_THEN `second:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_CACHED_BIND_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env second /\ source_frame d a3 /\
   source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)T env d a2)a3`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_CORE_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
   (!x y.value=SourceDeltaCont x y ==> source_frame d x /\ source_frame d y) /\
   source_fuelRuns(\fuel.source_deltaQuick mode(source_pureKnot mode fuel)env d a3 b)value`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_DELTA_QUICK_SIMULATION];ALL_TAC] THEN
  MP_TAC(ISPECL[`\fuel.source_call_whnfcore(source_pureKnot mode fuel)T env d a2`;
   `\fuel.source_deltaQuick mode(source_pureKnot mode fuel)env d a3 b`;
   `a3:kexpr`;`value:source_delta_step`]SOURCE_FUEL_RUNS_COMMON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_KNOT_DELTA_FAMILIES_MONOTONE] THEN
    MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE];
    ASM_REWRITE_TAC[SOURCE_DELTA_LEFT;SOURCE_FUEL_RUNS] THEN MESON_TAC[SOURCE_BIND_INR]]);;
let SOURCE_CACHED_DELTA_RIGHT_SIMULATION = prove
 (`!mode env fe r d a b st value next.source_envScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d a /\ source_frame d b /\ source_cachedDeltaRight mode r fe d a b st=INR(value,next) ==>
   source_cachedOK mode env next /\
   (!x y.value=SourceDeltaCont x y ==> source_frame d x /\ source_frame d y) /\
   source_fuelRuns(\fuel.source_deltaRight mode(source_pureKnot mode fuel)env d a b)value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?out first.source_cachedUnfoldDefinition fe b st=INR(out,first) /\
   (match out with SOME b2->source_cachedBind(source_cachedCallWhnfCore r T d b2)
    (\b3.source_cachedDeltaQuick mode r d a b3)first | NONE->source_cachedPure SourceDeltaUnknown first)=INR(value,next)`
   (X_CHOOSE_THEN `out:kexpr option`(X_CHOOSE_THEN `first:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_CACHED_DELTA_RIGHT;SOURCE_CACHED_BIND_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env first /\ source_unfoldDefinition env b=out`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_UNFOLD_RUN];ALL_TAC] THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `b2:kexpr` SUBST_ALL_TAC)
   (ISPEC `out:kexpr option`(cases "option")) THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_PURE_RUN]) THEN
    ASM_REWRITE_TAC[SOURCE_DELTA_RIGHT;SOURCE_FUEL_RUNS_PURE;distinctness "source_delta_step"] THEN
    ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d b2` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_DELTA_OUTPUT_FRAME];ALL_TAC] THEN
  SUBGOAL_THEN `?b3 second.source_cachedCallWhnfCore r T d b2 first=INR(b3,second) /\
   source_cachedDeltaQuick mode r d a b3 second=INR(value,next)`
   (X_CHOOSE_THEN `b3:kexpr`(X_CHOOSE_THEN `second:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_CACHED_BIND_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env second /\ source_frame d b3 /\
   source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)T env d b2)b3`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_CORE_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
   (!x y.value=SourceDeltaCont x y ==> source_frame d x /\ source_frame d y) /\
   source_fuelRuns(\fuel.source_deltaQuick mode(source_pureKnot mode fuel)env d a b3)value`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_DELTA_QUICK_SIMULATION];ALL_TAC] THEN
  MP_TAC(ISPECL[`\fuel.source_call_whnfcore(source_pureKnot mode fuel)T env d b2`;
   `\fuel.source_deltaQuick mode(source_pureKnot mode fuel)env d a b3`;
   `b3:kexpr`;`value:source_delta_step`]SOURCE_FUEL_RUNS_COMMON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_KNOT_DELTA_FAMILIES_MONOTONE] THEN
    MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE];
    ASM_REWRITE_TAC[SOURCE_DELTA_RIGHT;SOURCE_FUEL_RUNS] THEN MESON_TAC[SOURCE_BIND_INR]]);;
let SOURCE_CACHED_DELTA_BOTH_TRACE = prove
 (`!mode r fe d a b st value next.source_cachedDeltaBoth mode r fe d a b st=INR(value,next) <=>
   ?left first right second.source_cachedUnfoldDefinition fe a st=INR(left,first) /\
    source_cachedUnfoldDefinition fe b first=INR(right,second) /\
    (((left=NONE \/ right=NONE) /\ value=SourceDeltaUnknown /\ next=second) \/
     (?a2 b2 a3 third b3 fourth.left=SOME a2 /\ right=SOME b2 /\
      source_cachedCallWhnfCore r T d a2 second=INR(a3,third) /\
      source_cachedCallWhnfCore r T d b2 third=INR(b3,fourth) /\
      source_cachedDeltaQuick mode r d a3 b3 fourth=INR(value,next)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_DELTA_BOTH;SOURCE_CACHED_BIND_RUN] THEN
  REPEAT(FIRST[source_refinement_match_case_tac;source_refinement_cond_tac] THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN] THEN
  MESON_TAC[cases "option";injectivity "option";distinctness "option"]);;
let SOURCE_CACHED_DELTA_BOTH_SIMULATION = prove
 (`!mode env fe r d a b st value next.source_envScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d a /\ source_frame d b /\ source_cachedDeltaBoth mode r fe d a b st=INR(value,next) ==>
   source_cachedOK mode env next /\
   (!x y.value=SourceDeltaCont x y ==> source_frame d x /\ source_frame d y) /\
   source_fuelRuns(\fuel.source_deltaBoth mode(source_pureKnot mode fuel)env d a b)value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_DELTA_BOTH_TRACE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_cachedOK mode env first /\ source_unfoldDefinition env a=left`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_UNFOLD_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env second /\ source_unfoldDefinition env b=right`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_UNFOLD_RUN];ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN2 STRIP_ASSUME_TAC
   (X_CHOOSE_THEN `a2:kexpr`(X_CHOOSE_THEN `b2:kexpr`(X_CHOOSE_THEN `a3:kexpr`
    (X_CHOOSE_THEN `third:source_cached_state`(X_CHOOSE_THEN `b3:kexpr`
     (X_CHOOSE_THEN `fourth:source_cached_state` STRIP_ASSUME_TAC))))))) THENL
   [ASM_REWRITE_TAC[SOURCE_DELTA_BOTH;SOURCE_FUEL_RUNS_PURE;distinctness "source_delta_step"] THEN
    ASM_MESON_TAC[cases "option"];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d a2 /\ source_frame d b2` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_DELTA_OUTPUT_FRAME];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env third /\ source_frame d a3 /\
   source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)T env d a2)a3`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_CORE_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env fourth /\ source_frame d b3 /\
   source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)T env d b2)b3`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_CORE_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
   (!x y.value=SourceDeltaCont x y ==> source_frame d x /\ source_frame d y) /\
   source_fuelRuns(\fuel.source_deltaQuick mode(source_pureKnot mode fuel)env d a3 b3)value`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_DELTA_QUICK_SIMULATION];ALL_TAC] THEN
  MP_TAC(ISPECL[`\fuel.source_call_whnfcore(source_pureKnot mode fuel)T env d a2`;
   `\fuel.source_call_whnfcore(source_pureKnot mode fuel)T env d b2`;
   `\fuel.source_deltaQuick mode(source_pureKnot mode fuel)env d a3 b3`;
   `a3:kexpr`;`b3:kexpr`;`value:source_delta_step`]SOURCE_FUEL_RUNS_THREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_KNOT_DELTA_FAMILIES_MONOTONE] THEN
    MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE];
    ASM_REWRITE_TAC[SOURCE_DELTA_BOTH;SOURCE_FUEL_RUNS] THEN MESON_TAC[SOURCE_BIND_INR]]);;
let SOURCE_CACHED_LAZY_DELTA_STEP_SIMULATION = prove
 (`!mode env fe r d a b st value next.source_envScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d a /\ source_frame d b /\ source_cachedLazyDeltaStep mode r fe d a b st=INR(value,next) ==>
   source_cachedOK mode env next /\
   (!x y.value=SourceDeltaCont x y ==> source_frame d x /\ source_frame d y) /\
   source_fuelRuns(\fuel.source_lazyDeltaStep mode(source_pureKnot mode fuel)env d a b)value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(!e.source_indexedUnfoldableHead fe e <=> source_unfoldableHead env e) /\
   (!e.source_indexedHeadHint fe e=source_headHint env e)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_INDEXED_DELTA_GUARDS];ALL_TAC] THEN
  RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_LAZY_DELTA_STEP;LET_DEF;LET_END_DEF]) THEN
  ASM_REWRITE_TAC[SOURCE_LAZY_DELTA_STEP;LET_DEF;LET_END_DEF] THEN
  REPEAT(FIRST[source_refinement_match_case_tac;source_refinement_cond_tac] THEN
   ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(ASM_REWRITE_RULE[
    SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN])) THEN
  REPEAT STRIP_TAC THEN
  TRY(ASM_MESON_TAC[SOURCE_CACHED_DELTA_LEFT_SIMULATION;SOURCE_CACHED_DELTA_RIGHT_SIMULATION;
   SOURCE_CACHED_DELTA_BOTH_SIMULATION;SOURCE_FUEL_RUNS_PURE;distinctness "source_delta_step"]) THEN
  ASM_SIMP_TAC[SOURCE_FUEL_RUNS_BIND;SOURCE_KNOT_DELTA_FAMILIES_MONOTONE;
   SOURCE_KNOT_DEFEQ_LIST_MONOTONE;SOURCE_FUEL_MONOTONE_PURE;SOURCE_FUEL_RUNS_PURE] THEN
  ASM_MESON_TAC[SOURCE_CACHED_UNFOLD_PROJ_APP_SIMULATION;SOURCE_CACHED_DEFEQ_SPINE_SIMULATION;
   SOURCE_CACHED_DELTA_QUICK_SIMULATION;SOURCE_CACHED_DELTA_BOTH_SIMULATION;
   SOURCE_CACHED_DELTA_LEFT_SIMULATION;SOURCE_CACHED_DELTA_RIGHT_SIMULATION;
   SOURCE_FUEL_RUNS_COMMON;SOURCE_UNFOLD_PROJ_APP_REFINES;SOURCE_DEFEQ_SPINE_REFINES;
   SOURCE_FUEL_MONOTONE;SOURCE_KNOT_FUEL_REFINES;SOURCE_RESULT_REFINES]);;
let source_cached_delta_step_theorems=[
 "SOURCE_INDEXED_DELTA_GUARDS",SOURCE_INDEXED_DELTA_GUARDS;
 "SOURCE_KNOT_DELTA_FAMILIES_MONOTONE",SOURCE_KNOT_DELTA_FAMILIES_MONOTONE;
 "SOURCE_CACHED_DELTA_QUICK_SIMULATION",SOURCE_CACHED_DELTA_QUICK_SIMULATION;
 "SOURCE_CACHED_DELTA_LEFT_SIMULATION",SOURCE_CACHED_DELTA_LEFT_SIMULATION;
 "SOURCE_CACHED_DELTA_RIGHT_SIMULATION",SOURCE_CACHED_DELTA_RIGHT_SIMULATION;
 "SOURCE_CACHED_DELTA_BOTH_TRACE",SOURCE_CACHED_DELTA_BOTH_TRACE;
 "SOURCE_CACHED_DELTA_BOTH_SIMULATION",SOURCE_CACHED_DELTA_BOTH_SIMULATION;
 "SOURCE_CACHED_LAZY_DELTA_STEP_SIMULATION",SOURCE_CACHED_LAZY_DELTA_STEP_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED DELTA STEP VERIFIED] %s\n%!" name)source_cached_delta_step_theorems;;
