(* Literal CoreC.defeqStuckI/defeqBodyI composition. Proof irrelevance
   precedes head normalization; the non-cheap retry preserves both
   resulting states even when it returns to the original stuck pair. *)
open Con_leche;;
open Source_inference;;
open Source_lambda;;
open Source_quick;;
open Source_defeq_body;;
open Source_syntax;;
open Source_io;;
open Source_nat_reduction;;
open Source_literal_sound;;
open Source_constants;;
open Source_indexed_literal_guards;;
open Source_cached_calls;;
open Source_cached_effect_simulation;;
open Source_cached_comparison_lists;;
open Source_cached_quick_equality;;
open Source_cached_delta_loops;;
open Source_cached_whnf_loop;;
open Source_cached_eta_equality;;
open Source_cached_structural_equality;;
open Source_cached_proposition_equality;;
open Source_cached_memo_lanes;;
open Source_cached_memo_wrappers;;
open Source_fuel_run_composition;;
open Source_success_refinement;;
open Source_knot_fuel_monotone;;
open Source_refinement_inference;;
open Source_refinement_equality;;
let SOURCE_CACHED_DEFEQ_STUCK = new_definition
 `source_cachedDefeqStuck mode r fe d a b=match a,b with
   ELit(LitStr s),EApp(EConst c [])x->if c=stringOfListName /\ source_indexedStrSupported fe then
    source_cachedCallDefeq r d(strLitToConstructor s)b else source_cachedStuckIrrel r fe d a b
  | EApp(EConst c [])x,ELit(LitStr s)->if c=stringOfListName /\ source_indexedStrSupported fe then
    source_cachedCallDefeq r d a(strLitToConstructor s) else source_cachedStuckIrrel r fe d a b
  | EFVar i ty,EFVar j ty2->if i=j then source_cachedPure T else source_cachedStuckIrrel r fe d a b
  | EConst c us,EConst c2 vs->if c=c2 then source_cachedBind(source_cachedEquivList us vs)(\levels.
     source_cachedBind(source_cachedLiftFueled SourceUniverseMismatch levels)
      (\eq.if eq then source_cachedPure T else source_cachedStuckIrrel r fe d a b))
    else source_cachedStuckIrrel r fe d a b
  | EApp f x,EApp g y->if LENGTH(getAppArgs a)=LENGTH(getAppArgs b) then
     source_cachedBind(source_cachedCallDefeq r d(getAppFn a)(getAppFn b))(\eh.if eh then
      source_cachedBind(source_cachedDefeqList(getAppArgs a)r d(getAppArgs b))
       (\es.if es then source_cachedPure T else source_cachedStuckIrrel r fe d a b)
      else source_cachedStuckIrrel r fe d a b) else source_cachedStuckIrrel r fe d a b
  | ELam A body,_->source_cachedBind(source_cachedEtaCert mode r d A body b)
     (\ok.if ok then source_cachedPure T else source_cachedStuckIrrel r fe d a b)
  | _,ELam A body->source_cachedBind(source_cachedEtaCert mode r d A body a)
     (\ok.if ok then source_cachedPure T else source_cachedStuckIrrel r fe d a b)
  | _->source_cachedStuckIrrel r fe d a b`;;
let SOURCE_CACHED_DEFEQ_BODY = new_definition
 `source_cachedDefeqBody mode r fe d a b=if a=b then source_cachedPure T else
   source_cachedBind(if source_isBoolTrue b /\ (source_eagerMode mode \/ source_fvarRange a=0)
    then source_cachedBoolTrueShortcut r d a else source_cachedPure F)(\bt.if bt then source_cachedPure T else
    source_cachedBind(source_cachedQuickDefeq mode r d a b)(\q.match q with SOME v->source_cachedPure v | NONE->
     source_cachedBind(source_cachedPropIrrel r fe d a b)(\pi.if pi then source_cachedPure T else
      source_cachedBind(source_cachedCallWhnfCore r T d a)(\a0.
       source_cachedBind(source_cachedCallWhnfCore r T d b)(\b0.
        source_cachedBind(source_cachedQuickDefeq mode r d a0 b0)(\q0.match q0 with SOME v->source_cachedPure v | NONE->
         source_cachedBind(source_cachedLazyDeltaReduction source_defeqLoopFuel mode r fe d a0 b0)(\lazy.
          match lazy with SourceLazyVerdict v->source_cachedPure v | SourceLazyStuck a1 b1->
           source_cachedBind(source_cachedDefeqProjPair mode r fe d a1 b1)(\pp.if pp then source_cachedPure T else
            if ~source_headIsProj a1 /\ ~source_headIsProj b1 then source_cachedDefeqStuck mode r fe d a1 b1 else
             source_cachedBind(source_cachedCallWhnfCore r F d a1)(\a2.
              source_cachedBind(source_cachedCallWhnfCore r F d b1)(\b2.
               if a2=a1 /\ b2=b1 then source_cachedDefeqStuck mode r fe d a1 b1
               else source_cachedCallDefeq r d a2 b2))))))))))`;;
let SOURCE_KNOT_EQUALITY_FAMILIES_MONOTONE = prove
 (`(!mode env d a b.source_fuelMonotone
    (\fuel.source_defeqStuck mode(source_pureKnot mode fuel)env d a b)) /\
   (!mode env d a b.source_fuelMonotone
    (\fuel.source_defeqBody mode(source_pureKnot mode fuel)env d a b)) /\
   (!mode env d a b.source_fuelMonotone
    (\fuel.source_defeqProjPair mode(source_pureKnot mode fuel)env d a b)) /\
   (!mode env d a.source_fuelMonotone
    (\fuel.source_boolTrueShortcut(source_pureKnot mode fuel)env d a))`,
  REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN
  MESON_TAC[SOURCE_DEFEQ_STUCK_REFINES;SOURCE_DEFEQ_BODY_REFINES;
   SOURCE_DEFEQ_PROJ_PAIR_REFINES;SOURCE_BOOL_TRUE_REFINES;
   SOURCE_KNOT_FUEL_REFINES;SOURCE_RESULT_REFINES]);;
let SOURCE_EQUALITY_SPINE_FRAMES = prove
 (`!d a.source_frame d a ==>
   source_frame d(getAppFn a) /\ ALL(source_frame d)(getAppArgs a)`,
  MESON_TAC[SOURCE_FRAME_MKAPPN;MKAPPN_GETAPP]);;
let SOURCE_CACHED_DEFEQ_STUCK_SIMULATION = prove
 (`!mode env fe r d a b st value next.
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d a /\ source_frame d b /\ source_cachedDefeqStuck mode r fe d a b st=INR(value,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_defeqStuck mode(source_pureKnot mode fuel)env d a b)value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_indexedStrSupported fe=source_strLitSupported env` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_INDEXED_STR_SUPPORTED_EQ];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d(getAppFn a) /\ ALL(source_frame d)(getAppArgs a) /\
   source_frame d(getAppFn b) /\ ALL(source_frame d)(getAppArgs b)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_EQUALITY_SPINE_FRAMES];ALL_TAC] THEN
  SUBGOAL_THEN `!s.source_frame d(strLitToConstructor s)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_STR_CTOR_CLOSED;SOURCE_CLOSED_FRAME];ALL_TAC] THEN
  RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_DEFEQ_STUCK]) THEN
  REWRITE_TAC[SOURCE_DEFEQ_STUCK] THEN
  REPEAT(FIRST[source_refinement_match_case_tac;source_refinement_cond_tac] THEN
   ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(ASM_REWRITE_RULE[
    SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN])) THEN
  REPEAT(FIRST_X_ASSUM(CHOOSE_THEN STRIP_ASSUME_TAC)) THEN
  ASM_SIMP_TAC[SOURCE_FUEL_RUNS_BIND;SOURCE_KNOT_BINARY_FAMILY_MONOTONE;
   SOURCE_KNOT_DEFEQ_LIST_MONOTONE;SOURCE_KNOT_ETA_CERT_MONOTONE;
   SOURCE_KNOT_STRUCTURAL_MONOTONE;SOURCE_FUEL_MONOTONE_BIND;
   SOURCE_FUEL_MONOTONE_PURE;SOURCE_FUEL_RUNS_PURE] THEN
  ASM_MESON_TAC[SOURCE_CACHED_DEFEQ_RUN_LOCAL;SOURCE_CACHED_STUCK_IRREL_SIMULATION;
   SOURCE_CACHED_ETA_SIMULATION;SOURCE_CACHED_DEFEQ_LIST_SIMULATION;
   SOURCE_CACHED_EQUIV_LIST_CORRECT;SOURCE_CACHED_LIFT_FUELED_RUN;
   SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_COMMON;
   SOURCE_KNOT_BINARY_FAMILY_MONOTONE;SOURCE_KNOT_DEFEQ_LIST_MONOTONE;
   SOURCE_KNOT_ETA_CERT_MONOTONE;SOURCE_KNOT_STRUCTURAL_MONOTONE;SOURCE_BIND_INR]);;
let SOURCE_CACHED_DEFEQ_BODY_SIMULATION = prove
 (`!mode env fe r d a b st value next.source_envScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d a /\ source_frame d b /\ source_cachedDefeqBody mode r fe d a b st=INR(value,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_defeqBody mode(source_pureKnot mode fuel)env d a b)value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `a:kexpr=b` THENL
   [RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_DEFEQ_BODY;SOURCE_CACHED_PURE_RUN]) THEN
    ASM_REWRITE_TAC[SOURCE_DEFEQ_BODY;SOURCE_FUEL_RUNS_PURE] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_DEFEQ_BODY;SOURCE_CACHED_BIND_RUN]) THEN
  ASM_REWRITE_TAC[SOURCE_DEFEQ_BODY] THEN
  REPEAT(FIRST_X_ASSUM(CHOOSE_THEN STRIP_ASSUME_TAC)) THEN
  REPEAT(FIRST[source_refinement_match_case_tac;source_refinement_cond_tac] THEN
   ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(ASM_REWRITE_RULE[
    SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN])) THEN
  REPEAT(FIRST_X_ASSUM(CHOOSE_THEN STRIP_ASSUME_TAC)) THEN
  ASM_SIMP_TAC[SOURCE_FUEL_RUNS_BIND;SOURCE_KNOT_EQUALITY_FAMILIES_MONOTONE;
   SOURCE_KNOT_QUICK_MONOTONE;SOURCE_KNOT_PROP_IRREL_MONOTONE;
   SOURCE_KNOT_LAZY_LOOPS_MONOTONE;SOURCE_KNOT_BINARY_FAMILY_MONOTONE;
   SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE;
   SOURCE_FUEL_MONOTONE_BIND;SOURCE_FUEL_MONOTONE_PURE;SOURCE_FUEL_RUNS_PURE] THEN
  ASM_MESON_TAC[SOURCE_CACHED_BOOL_TRUE_SIMULATION;SOURCE_CACHED_QUICK_SIMULATION;
   SOURCE_CACHED_PROP_IRREL_SIMULATION;SOURCE_CACHED_CORE_RUN_LOCAL;
   SOURCE_CACHED_LAZY_DELTA_SIMULATION;SOURCE_CACHED_PROJ_PAIR_SIMULATION;
   SOURCE_CACHED_DEFEQ_STUCK_SIMULATION;SOURCE_CACHED_DEFEQ_RUN_LOCAL;
   SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_BIND;SOURCE_FUEL_RUNS_COMMON;
   SOURCE_KNOT_EQUALITY_FAMILIES_MONOTONE;SOURCE_KNOT_QUICK_MONOTONE;
   SOURCE_KNOT_PROP_IRREL_MONOTONE;SOURCE_KNOT_LAZY_LOOPS_MONOTONE;
   SOURCE_KNOT_BINARY_FAMILY_MONOTONE;SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE]);;
let SOURCE_CACHED_DEFEQ_MEMO_SIMULATION = prove
 (`!mode env fe r d a b st value next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d a /\ source_frame d b /\
   source_cachedMemoBinary(source_cachedDefeqBody mode r fe)d a b st=INR(value,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_call_defeq(source_pureKnot mode fuel)env d a b)value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`mode:source_mode`;`env:kenv`;`source_cachedDefeqBody mode r fe`;
   `d:num`;`a:kexpr`;`b:kexpr`;`st:source_cached_state`;`value:bool`;`next:source_cached_state`]
   SOURCE_CACHED_MEMO_BINARY_FROM_BODY) THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_DEFEQ_BODY_SIMULATION;SOURCE_FUEL_RUNS];
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN MESON_TAC[]]);;
let source_cached_equality_body_theorems=[
 "SOURCE_KNOT_EQUALITY_FAMILIES_MONOTONE",SOURCE_KNOT_EQUALITY_FAMILIES_MONOTONE;
 "SOURCE_EQUALITY_SPINE_FRAMES",SOURCE_EQUALITY_SPINE_FRAMES;
 "SOURCE_CACHED_DEFEQ_STUCK_SIMULATION",SOURCE_CACHED_DEFEQ_STUCK_SIMULATION;
 "SOURCE_CACHED_DEFEQ_BODY_SIMULATION",SOURCE_CACHED_DEFEQ_BODY_SIMULATION;
 "SOURCE_CACHED_DEFEQ_MEMO_SIMULATION",SOURCE_CACHED_DEFEQ_MEMO_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED EQUALITY BODY VERIFIED] %s\n%!" name)source_cached_equality_body_theorems;;
