(* The selected iota rule keeps the lazy RHS read after all certificate
   effects. A declined certificate leaves exactly the reached state. *)
open Con_leche;;
open Plain_rule;;
open Source_inference;;
open Source_iota;;
open Source_iota_facts;;
open Source_frame;;
open Source_nat_reduction;;
open Source_rule_scope;;
open Source_shift_iota_prepared;;
open Source_indexed_env;;
open Source_cached_calls;;
open Source_cached_effect_simulation;;
open Source_cached_constant_reads;;
open Source_cached_constant_effects;;
open Source_cached_iota_fire;;
open Source_fuel_run_composition;;
open Source_refinement_inference;;
let SOURCE_CACHED_IOTA_SELECTED = new_definition
 `source_cachedIotaSelected mode r fe d c cv mI rP rl cj cvj us usj args margs=
   source_cachedBind(source_cachedFireCheck mode r fe d cv mI rP rl cvj cj us usj args margs)(\ok.
    if ok then source_cachedBind(source_cachedRuleAt fe c cj c cj us)(\rhs.
     source_cachedPure(SOME(mkAppN rhs(APPEND(rule_take rP args)(rule_drop(rr_ctorParams rl)margs)))))
    else source_cachedPure NONE)`;;
let SOURCE_CACHED_IOTA_PREPARED = new_definition
 `source_cachedIotaPrepared mode r fe d c cv mI rP rules us args major=
   match getAppFn major with EConst cj usj->
    (match source_indexedFind fe cj with SOME(CICtor cvj np nf)->
     (match source_findRecRule rules cj with SOME rl->
       let margs=getAppArgs major in
       if LENGTH margs=rr_ctorParams rl+rr_nfields rl then
        source_cachedIotaSelected mode r fe d c cv mI rP rl cj cvj us usj args margs
       else source_cachedPure NONE | NONE->source_cachedPure NONE)
     | _->source_cachedPure NONE) | _->source_cachedPure NONE`;;
let SOURCE_CACHED_IOTA_SELECTED_SIMULATION = prove
 (`!mode env fe r d c cv mI rP rules rl cj cvj np nf us usj args margs st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   source_envScoped env /\ source_rulesScoped env /\
   Env_find env c=SOME(CIRec cv mI rP rules) /\ source_findRecRule rules cj=SOME rl /\
   Env_find env cj=SOME(CICtor cvj np nf) /\ LENGTH args=mI+1 /\
   ALL(source_frame d)args /\ ALL(source_frame d)margs /\
   source_cachedIotaSelected mode r fe d c cv mI rP rl cj cvj us usj args margs st=INR(value,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_bind
    (source_fireCheck mode(source_pureKnot mode fuel)env d cv mI rP rl cvj us usj args margs)
    (\ok.if ok then INR(SOME(mkAppN(source_instantiateLevels(cv_lparams cv)us(rr_rhs rl))
      (APPEND(rule_take rP args)(rule_drop(rr_ctorParams rl)margs)))) else INR NONE))value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_IOTA_SELECTED;SOURCE_CACHED_BIND_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?ok afterCheck.
   source_cachedFireCheck mode r fe d cv mI rP rl cvj cj us usj args margs st=INR(ok,afterCheck) /\
   (if ok then source_cachedBind(source_cachedRuleAt fe c cj c cj us)(\rhs.
     source_cachedPure(SOME(mkAppN rhs(APPEND(rule_take rP args)(rule_drop(rr_ctorParams rl)margs)))))afterCheck
    else source_cachedPure NONE afterCheck)=INR(value,next)`
    (X_CHOOSE_THEN `ok:bool`(X_CHOOSE_THEN `afterCheck:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env afterCheck /\
   source_fuelRuns(\fuel.source_fireCheck mode(source_pureKnot mode fuel)env d
    cv mI rP rl cvj us usj args margs)ok` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_FIRE_CHECK_SIMULATION;SOURCE_SELECTED_RULE_STORED];ALL_TAC] THEN
  ASM_CASES_TAC `ok:bool` THENL
   [SUBGOAL_THEN `?rhs.source_cachedRuleAt fe c cj c cj us afterCheck=INR(rhs,next) /\
     value=SOME(mkAppN rhs(APPEND(rule_take rP args)(rule_drop(rr_ctorParams rl)margs)))`
     (X_CHOOSE_THEN `rhs:kexpr` STRIP_ASSUME_TAC) THENL
     [ASM_MESON_TAC[SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN];ALL_TAC] THEN
    SUBGOAL_THEN `source_cachedOK mode env next /\
     rhs=source_instantiateLevels(cv_lparams cv)us(rr_rhs rl)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_CACHED_RULE_AT_CORRECT;injectivity "option";injectivity "constant_info"];ALL_TAC];
    RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_PURE_RUN])] THEN
  UNDISCH_TAC `source_fuelRuns(\fuel.source_fireCheck mode(source_pureKnot mode fuel)env d
    cv mI rP rl cvj us usj args margs)ok` THEN REWRITE_TAC[SOURCE_FUEL_RUNS] THEN
  DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN ASM_REWRITE_TAC[SOURCE_FUEL_RUNS] THEN
  EXISTS_TAC `fuel:num` THEN ASM_REWRITE_TAC[SOURCE_BIND_INR] THEN ASM_MESON_TAC[]);;
let SOURCE_CACHED_IOTA_PREPARED_SIMULATION = prove
 (`!mode env fe r d c cv mI rP rules us args major st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   source_envScoped env /\ source_rulesScoped env /\
   Env_find env c=SOME(CIRec cv mI rP rules) /\ LENGTH args=mI+1 /\
   ALL(source_frame d)args /\ source_frame d major /\
   source_cachedIotaPrepared mode r fe d c cv mI rP rules us args major st=INR(value,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_iotaPrepared mode(source_pureKnot mode fuel)env d cv mI rP rules us args major)value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_frame d)(getAppArgs major)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_MKAPPN;MKAPPN_GETAPP];ALL_TAC] THEN
  UNDISCH_TAC `source_cachedIotaPrepared mode r fe d c cv mI rP rules us args major st=INR(value,next)` THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_IOTA_PREPARED;SOURCE_IOTA_PREPARED;LET_DEF;LET_END_DEF] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn major`(cases "kexpr")) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_PURE] THEN
  REPEAT(source_refinement_match_case_tac THEN ASM_REWRITE_TAC[LET_DEF;LET_END_DEF;
    SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_PURE]) THEN
  REPEAT(source_refinement_cond_tac THEN ASM_REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_PURE]) THEN
  DISCH_TAC THEN ASM_MESON_TAC[SOURCE_CACHED_IOTA_SELECTED_SIMULATION]);;
let SOURCE_CACHED_IOTA_PREPARED_OUTPUT_FRAME = prove
 (`!mode env fe r d c cv mI rP rules us args major st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\
   Env_find env c=SOME(CIRec cv mI rP rules) /\ LENGTH args=mI+1 /\
   ALL(source_frame d)args /\ source_frame d major /\
   source_cachedIotaPrepared mode r fe d c cv mI rP rules us args major st=INR(SOME value,next) ==>
   source_cachedOK mode env next /\ source_frame d value`,
  MESON_TAC[SOURCE_CACHED_IOTA_PREPARED_SIMULATION;SOURCE_FUEL_RUNS;SOURCE_IOTA_PREPARED_FRAME]);;
let source_cached_iota_selected_theorems=[
 "SOURCE_CACHED_IOTA_SELECTED_SIMULATION",SOURCE_CACHED_IOTA_SELECTED_SIMULATION;
 "SOURCE_CACHED_IOTA_PREPARED_SIMULATION",SOURCE_CACHED_IOTA_PREPARED_SIMULATION;
 "SOURCE_CACHED_IOTA_PREPARED_OUTPUT_FRAME",SOURCE_CACHED_IOTA_PREPARED_OUTPUT_FRAME];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED IOTA SELECTED VERIFIED] %s\n%!" name)source_cached_iota_selected_theorems;;
