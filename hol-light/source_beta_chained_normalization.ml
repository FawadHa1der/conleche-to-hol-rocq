(* Bulk beta peeling to the original chained weak-head core. Successful
   continuation fuel is expanded constructively through original beta
   applications and their actual enclosing application spine. *)
open Con_leche;;
open Source_inference;;
open Source_lambda;;
open Source_knot;;
open Source_whnf_core;;
open Source_list_inst;;
open Source_bulk_instantiation;;
open Source_cached_beta_peel;;
open Source_cached_memo_lanes;;
open Source_fuel_run_composition;;
open Source_success_refinement;;
open Source_knot_fuel_monotone;;
open Source_refinement_normalization;;
let SOURCE_KNOT_ZERO_NEVER_CORES = prove
 (`!mode cheap env d e value.~(source_call_whnfcore(source_pureKnot mode 0)cheap env d e=INR value)`,
  REWRITE_TAC[SOURCE_PURE_KNOT;SOURCE_CORE_KNOT;SOURCE_CALL_WHNFCORE;SOURCE_FAIL;distinctness "sum"]);;
let SOURCE_CORE_APP_FAMILY_MONOTONE = prove
 (`!mode env cheap d f a.source_fuelMonotone
   (\fuel.source_whnfCoreApp mode(source_pureKnot mode fuel)env cheap d f a)`,
  REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN
  MESON_TAC[SOURCE_WHNF_CORE_APP_REFINES;SOURCE_KNOT_FUEL_REFINES;SOURCE_RESULT_REFINES]);;
let SOURCE_CORE_APPLICATION_WITNESSES = prove
 (`!mode env cheap d f a value.
   source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d(EApp f a))value ==>
   ?head.source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d f)head /\
    source_fuelRuns(\fuel.source_whnfCoreApp mode(source_pureKnot mode fuel)env cheap d head a)value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN
  MP_TAC(SPEC `fuel:num`num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_KNOT_ZERO_NEVER_CORES];
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_KNOT_CORE_SLOT;SOURCE_WHNF_CORE_BODY;SOURCE_BIND_SUCCESS]) THEN
    ASM_MESON_TAC[]]);;
let SOURCE_CORE_APPLICATION_JOIN = prove
 (`!mode env cheap d f a head value.
   source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d f)head /\
   source_fuelRuns(\fuel.source_whnfCoreApp mode(source_pureKnot mode fuel)env cheap d head a)value ==>
   source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d(EApp f a))value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d f`;
    `\fuel.source_whnfCoreApp mode(source_pureKnot mode fuel)env cheap d head a`;
    `head:kexpr`;`value:kexpr`]SOURCE_FUEL_RUNS_COMMON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_CORE_APP_FAMILY_MONOTONE] THEN
    MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE];
    DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `SUC fuel` THEN
    ASM_REWRITE_TAC[SOURCE_KNOT_CORE_SLOT;SOURCE_WHNF_CORE_BODY;SOURCE_BIND_INR]]);;
let SOURCE_CORE_APPLICATION_EXPANSION = prove
 (`!mode env cheap d before after a.
   (!value.source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d after)value ==>
      source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d before)value) ==>
   !value.source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d(EApp after a))value ==>
     source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d(EApp before a))value`,
  MESON_TAC[SOURCE_CORE_APPLICATION_WITNESSES;SOURCE_CORE_APPLICATION_JOIN]);;
let SOURCE_CORE_SPINE_EXPANSION = prove
 (`!args mode env cheap d before after.
   (!value.source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d after)value ==>
      source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d before)value) ==>
   !value.source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d(mkAppN after args))value ==>
     source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d(mkAppN before args))value`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[mkAppN] THEN REPEAT GEN_TAC THEN DISCH_TAC THENL
   [ASM_REWRITE_TAC[];FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[SOURCE_CORE_APPLICATION_EXPANSION]]);;
let SOURCE_CORE_BETA_EXPANSION = prove
 (`!mode env cheap d ty body a value.
   source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d(source_inst1 a 0 body))value ==>
   source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d(EApp(ELam ty body)a))value`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_CORE_APPLICATION_JOIN THEN
  EXISTS_TAC `ELam ty body` THEN CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `SUC 0` THEN
    REWRITE_TAC[SOURCE_KNOT_CORE_SLOT;SOURCE_WHNF_CORE_BODY];
    ASM_REWRITE_TAC[SOURCE_WHNF_CORE_APP]]);;
let SOURCE_BETA_PEEL_ORIGINAL_CORE = prove
 (`!args mode env cheap d term acc value.
   source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d
     (source_betaPeelTerm args term acc))value ==>
   source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d
     (mkAppN(source_instantiateList acc term 0)args))value`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_BETA_PEEL_TERM;mkAppN];ALL_TAC] THEN
  REPEAT GEN_TAC THEN ASM_CASES_TAC `?ty body.term=ELam ty body` THENL
   [UNDISCH_TAC `?ty body.term=ELam ty body` THEN
    DISCH_THEN(X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `body:kexpr` SUBST_ALL_TAC));
    STRUCT_CASES_TAC(ISPEC `term:kexpr`(cases "kexpr")) THEN
    ASM_REWRITE_TAC[SOURCE_BETA_PEEL_TERM] THEN ASM_MESON_TAC[]] THEN
  REWRITE_TAC[SOURCE_BETA_PEEL_TERM] THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_INSTANTIATE_LIST_LAM;mkAppN] THEN
  MATCH_MP_TAC SOURCE_CORE_SPINE_EXPANSION THEN
  EXISTS_TAC `source_instantiateList(CONS h acc)body 0` THEN CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_INSTANTIATE_LIST_CONS] THEN
    MESON_TAC[SOURCE_CORE_BETA_EXPANSION;ONE];
    ASM_MESON_TAC[]]);;
let SOURCE_CACHED_BETA_ORIGINAL_CONTINUATION = prove
 (`!args mode env cheap d t acc st reduct next value.
   source_cachedOK mode env st /\
   source_cachedBetaPeel args t acc st=INR(SourceCachedWhnfContinue reduct,next) /\
   source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d reduct)value ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)cheap env d
     (mkAppN(source_instantiateList acc t 0)args))value`,
  MESON_TAC[SOURCE_CACHED_BETA_PEEL_EXACT;SOURCE_BETA_PEEL_ORIGINAL_CORE;
    injectivity "source_cached_whnf_step"]);;
let source_beta_chained_normalization_theorems=[
 "SOURCE_KNOT_ZERO_NEVER_CORES",SOURCE_KNOT_ZERO_NEVER_CORES;
 "SOURCE_CORE_APP_FAMILY_MONOTONE",SOURCE_CORE_APP_FAMILY_MONOTONE;
 "SOURCE_CORE_APPLICATION_WITNESSES",SOURCE_CORE_APPLICATION_WITNESSES;
 "SOURCE_CORE_APPLICATION_JOIN",SOURCE_CORE_APPLICATION_JOIN;
 "SOURCE_CORE_APPLICATION_EXPANSION",SOURCE_CORE_APPLICATION_EXPANSION;
 "SOURCE_CORE_SPINE_EXPANSION",SOURCE_CORE_SPINE_EXPANSION;
 "SOURCE_CORE_BETA_EXPANSION",SOURCE_CORE_BETA_EXPANSION;
 "SOURCE_BETA_PEEL_ORIGINAL_CORE",SOURCE_BETA_PEEL_ORIGINAL_CORE;
 "SOURCE_CACHED_BETA_ORIGINAL_CONTINUATION",SOURCE_CACHED_BETA_ORIGINAL_CONTINUATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE BETA CHAINED NORMALIZATION VERIFIED] %s\n%!" name)source_beta_chained_normalization_theorems;;
