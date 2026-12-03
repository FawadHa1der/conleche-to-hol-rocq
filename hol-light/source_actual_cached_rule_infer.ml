(* sharedOpsRuleR's literal entry/exit flushes. The recursor RHS runs
   against its own overlay; its environment-specific memos cannot escape
   into subsequent constructor-environment comparisons. *)
open Con_leche;;
open Source_actual_cached_knot;;
open Source_cached_calls;;
open Source_cached_control;;
open Source_cached_call_composition;;
open Source_cached_invariant;;
open Source_fuel_run_composition;;
open Source_inference;;
let SOURCE_ACTUAL_CACHED_RULE_INFER = new_definition
 `source_actualCachedRuleInfer fuel mode fe d e=
   source_cachedBind source_cachedFlush(\unused.
   source_cachedBind(source_cachedCallInfer(source_actualCachedKnot fuel mode fe)d e)(\value.
   source_cachedBind source_cachedFlush(\unused.source_cachedPure value)))`;;
let SOURCE_ACTUAL_CACHED_RULE_INFER_RUN = prove
 (`!fuel mode fe d e st value next.
   source_actualCachedRuleInfer fuel mode fe d e st=INR(value,next) <=>
   ?middle.source_cachedCallInfer(source_actualCachedKnot fuel mode fe)d e
     (source_cachedFlushed st)=INR(value,middle) /\ next=source_cachedFlushed middle`,
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_RULE_INFER;SOURCE_CACHED_BIND_RUN;
   SOURCE_CACHED_FLUSH_RUN;SOURCE_CACHED_PURE_RUN;injectivity "sum";PAIR_EQ] THEN MESON_TAC[]);;
let SOURCE_ACTUAL_CACHED_RULE_INFER_ERROR = prove
 (`!fuel mode fe d e st err.
   source_cachedCallInfer(source_actualCachedKnot fuel mode fe)d e(source_cachedFlushed st)=INL err ==>
   source_actualCachedRuleInfer fuel mode fe d e st=INL err`,
  SIMP_TAC[SOURCE_ACTUAL_CACHED_RULE_INFER;SOURCE_CACHED_BIND;SOURCE_CACHED_FLUSH_RUN;
   SOURCE_BIND_INR;SOURCE_BIND_INL;FST;SND]);;
let SOURCE_ACTUAL_CACHED_RULE_INFER_SIMULATION = prove
 (`!fuel mode env fe d e st value next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_frame d e /\ source_cachedResidue st /\
   source_actualCachedRuleInfer fuel mode fe d e st=INR(value,next) ==>
   source_frame d value /\ source_cachedResidue next /\
   (!nextEnv.source_cachedOK mode nextEnv next) /\
   source_fuelRuns(\f.source_call_infer(source_pureKnot mode f)env d e)value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_RULE_INFER_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_cachedOK mode env(source_cachedFlushed st)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_FLUSH_OK];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env middle /\ source_frame d value /\
   source_fuelRuns(\f.source_call_infer(source_pureKnot mode f)env d e)value`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_KNOT_SIMULATION;SOURCE_CACHED_INFER_RUN_LOCAL];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_CACHED_OK_RESIDUE;SOURCE_CACHED_FLUSH_RESIDUE;SOURCE_CACHED_FLUSH_OK]);;
let source_actual_cached_rule_infer_theorems=[
 "SOURCE_ACTUAL_CACHED_RULE_INFER_RUN",SOURCE_ACTUAL_CACHED_RULE_INFER_RUN;
 "SOURCE_ACTUAL_CACHED_RULE_INFER_ERROR",SOURCE_ACTUAL_CACHED_RULE_INFER_ERROR;
 "SOURCE_ACTUAL_CACHED_RULE_INFER_SIMULATION",SOURCE_ACTUAL_CACHED_RULE_INFER_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED RULE INFER VERIFIED] %s\n%!" name)source_actual_cached_rule_infer_theorems;;
