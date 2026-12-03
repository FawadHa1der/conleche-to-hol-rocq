(* Whole CoreC.iotaRecI and its allocation-free arity precheck. The
   preparation and selected firing share the actual major and cache state;
   their finite original fuel witnesses are combined constructively. *)
open Con_leche;;
open Source_inference;;
open Source_iota;;
open Source_major;;
open Source_frame;;
open Source_nat_reduction;;
open Source_rule_scope;;
open Source_shift_iota_run;;
open Source_indexed_env;;
open Source_cached_calls;;
open Source_cached_effect_simulation;;
open Source_cached_major_rescue;;
open Source_cached_iota_selected;;
open Source_fuel_run_composition;;
open Source_success_refinement;;
open Source_knot_fuel_monotone;;
open Source_refinement_iota;;
open Source_refinement_major;;
open Source_refinement_inference;;
let SOURCE_CACHED_IOTA_NUM_ARGS = new_recursive_definition expr_RECURSION
 `(!i n.source_cachedIotaNumArgs(EBVar i)n=n) /\
  (!i ty n.source_cachedIotaNumArgs(EFVar i ty)n=n) /\
  (!u n.source_cachedIotaNumArgs(ESort u)n=n) /\
  (!c us n.source_cachedIotaNumArgs(EConst c us)n=n) /\
  (!f a n.source_cachedIotaNumArgs(EApp f a)n=source_cachedIotaNumArgs f(n+1)) /\
  (!A b n.source_cachedIotaNumArgs(ELam A b)n=n) /\
  (!A B n.source_cachedIotaNumArgs(EForall A B)n=n) /\
  (!A v b n.source_cachedIotaNumArgs(ELet A v b)n=n) /\
  (!lit n.source_cachedIotaNumArgs(ELit lit)n=n) /\
  (!sn i e n.source_cachedIotaNumArgs(EProj sn i e)n=n)`;;
let SOURCE_CACHED_IOTA_ARITY_OK = new_definition
 `source_cachedIotaArityOk fe e <=> match getAppFn e with EConst c us->
   (match source_indexedFind fe c with SOME(CIRec cv mI rP rules)->
    source_cachedIotaNumArgs e 0=mI+1 /\ LENGTH us=LENGTH(cv_lparams cv) | _->F) | _->F`;;
let SOURCE_CACHED_RUN_IOTA = new_definition
 `source_cachedRunIota mode r fe d e=match getAppFn e with EConst c us->
   (match source_indexedFind fe c with SOME(CIRec cv mI rP rules)->
    let args=getAppArgs e in
    if LENGTH args=mI+1 /\ LENGTH us=LENGTH(cv_lparams cv) /\
     ~(source_peelPis(mI+1)(cv_type cv)=NONE) then
      source_cachedBind(source_cachedPrepareMajor mode r fe d c rules(source_nth mI args))
       (source_cachedIotaPrepared mode r fe d c cv mI rP rules us args)
    else source_cachedPure NONE | _->source_cachedPure NONE) | _->source_cachedPure NONE`;;
let SOURCE_CACHED_IOTA_NUM_ARGS_EXACT = prove
 (`!e n.source_cachedIotaNumArgs e n=n+LENGTH(getAppArgs e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_IOTA_NUM_ARGS;getAppArgs;LENGTH;LENGTH_APPEND;ADD_CLAUSES] THEN ARITH_TAC);;
let SOURCE_CACHED_IOTA_ARITY_DECLINE = prove
 (`!mode r fe d e.~source_cachedIotaArityOk fe e ==>
   source_cachedRunIota mode r fe d e=source_cachedPure NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_IOTA_ARITY_OK;SOURCE_CACHED_RUN_IOTA;
   SOURCE_CACHED_IOTA_NUM_ARGS_EXACT;ADD_CLAUSES;LET_DEF;LET_END_DEF] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn e`(cases "kexpr")) THEN REWRITE_TAC[] THEN
  REPEAT(source_refinement_match_case_tac THEN ASM_REWRITE_TAC[]) THEN
  MESON_TAC[]);;
let SOURCE_KNOT_IOTA_PARTS_MONOTONE = prove
 (`(!mode env d c rules e.source_fuelMonotone
    (\fuel.source_prepareMajor mode(source_pureKnot mode fuel)env d c rules e)) /\
   (!mode env d cv mI rP rules us args major.source_fuelMonotone
    (\fuel.source_iotaPrepared mode(source_pureKnot mode fuel)env d cv mI rP rules us args major))`,
  REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN
  MESON_TAC[SOURCE_PREPARE_MAJOR_REFINES;SOURCE_IOTA_PREPARED_REFINES;
    SOURCE_KNOT_FUEL_REFINES;SOURCE_RESULT_REFINES]);;
let SOURCE_CACHED_IOTA_ACTIVE_SIMULATION = prove
 (`!mode env fe r d e c cv mI rP rules us st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\
   source_frame d e /\ Env_find env c=SOME(CIRec cv mI rP rules) /\ LENGTH(getAppArgs e)=mI+1 /\
   source_cachedBind(source_cachedPrepareMajor mode r fe d c rules(source_nth mI(getAppArgs e)))
    (source_cachedIotaPrepared mode r fe d c cv mI rP rules us(getAppArgs e))st=INR(value,next) ==>
   source_cachedOK mode env next /\ (!out.value=SOME out ==> source_frame d out) /\
   source_fuelRuns(\fuel.source_bind
    (source_prepareMajor mode(source_pureKnot mode fuel)env d c rules(source_nth mI(getAppArgs e)))
    (source_iotaPrepared mode(source_pureKnot mode fuel)env d cv mI rP rules us(getAppArgs e)))value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_BIND_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?major interim.
   source_cachedPrepareMajor mode r fe d c rules(source_nth mI(getAppArgs e))st=INR(major,interim) /\
   source_cachedIotaPrepared mode r fe d c cv mI rP rules us(getAppArgs e)major interim=INR(value,next)`
   (X_CHOOSE_THEN `major:kexpr`(X_CHOOSE_THEN `interim:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_frame d)(getAppArgs e) /\ source_frame d(source_nth mI(getAppArgs e))`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_RECURSOR_MAJOR_FRAME;SOURCE_FRAME_MKAPPN;MKAPPN_GETAPP];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env interim /\ source_frame d major /\
   source_fuelRuns(\fuel.source_prepareMajor mode(source_pureKnot mode fuel)env d c rules
    (source_nth mI(getAppArgs e)))major` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_PREPARE_MAJOR_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\ (!out.value=SOME out ==> source_frame d out) /\
   source_fuelRuns(\fuel.source_iotaPrepared mode(source_pureKnot mode fuel)env d
    cv mI rP rules us(getAppArgs e)major)value` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_IOTA_PREPARED_SIMULATION;SOURCE_CACHED_IOTA_PREPARED_OUTPUT_FRAME];ALL_TAC] THEN
  MP_TAC(ISPECL [`\fuel.source_prepareMajor mode(source_pureKnot mode fuel)env d c rules(source_nth mI(getAppArgs e))`;
   `\fuel.source_iotaPrepared mode(source_pureKnot mode fuel)env d cv mI rP rules us(getAppArgs e)major`;
   `major:kexpr`;`value:kexpr option`]SOURCE_FUEL_RUNS_COMMON) THEN
  ASM_REWRITE_TAC[SOURCE_KNOT_IOTA_PARTS_MONOTONE] THEN
  REWRITE_TAC[SOURCE_FUEL_RUNS] THEN MESON_TAC[SOURCE_BIND_INR]);;
let SOURCE_CACHED_RUN_IOTA_SIMULATION = prove
 (`!mode env fe r d e st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_frame d e /\
   source_cachedRunIota mode r fe d e st=INR(value,next) ==>
   source_cachedOK mode env next /\ (!out.value=SOME out ==> source_frame d out) /\
   source_fuelRuns(\fuel.source_runIota mode(source_pureKnot mode fuel)env d e)value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_cachedRunIota mode r fe d e st=INR(value,next)` THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_RUN_IOTA;SOURCE_RUN_IOTA;SOURCE_IOTA_REC;LET_DEF;LET_END_DEF] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn e`(cases "kexpr")) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_PURE] THEN
  REPEAT(source_refinement_match_case_tac THEN ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;
    SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_PURE]) THEN
  REPEAT(source_refinement_cond_tac THEN ASM_REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_PURE]) THEN
  DISCH_TAC THEN ASM_MESON_TAC[SOURCE_CACHED_IOTA_ACTIVE_SIMULATION;distinctness "option"]);;
let source_cached_iota_run_theorems=[
 "SOURCE_CACHED_IOTA_NUM_ARGS_EXACT",SOURCE_CACHED_IOTA_NUM_ARGS_EXACT;
 "SOURCE_CACHED_IOTA_ARITY_DECLINE",SOURCE_CACHED_IOTA_ARITY_DECLINE;
 "SOURCE_KNOT_IOTA_PARTS_MONOTONE",SOURCE_KNOT_IOTA_PARTS_MONOTONE;
 "SOURCE_CACHED_IOTA_ACTIVE_SIMULATION",SOURCE_CACHED_IOTA_ACTIVE_SIMULATION;
 "SOURCE_CACHED_RUN_IOTA_SIMULATION",SOURCE_CACHED_RUN_IOTA_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED IOTA RUN VERIFIED] %s\n%!" name)source_cached_iota_run_theorems;;
