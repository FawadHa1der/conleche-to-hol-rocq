(* Complete peel-fuel induction for the two actual cached binder loops.
   Every next-call frame is derived from the concrete opened binder.
   The smaller CoreFnsI record's simulation is the knot induction
   hypothesis; no separate loop or frame callback remains. *)
open Con_leche;;
open Source_inference;;
open Source_cached_inference_loops;;
open Source_cached_bulk_mirrors;;
open Source_cached_bulk_step_joins;;
open Source_cached_bulk_leaf_simulation;;
open Source_cached_call_composition;;
open Source_bulk_inference_frames;;
let source_cached_bulk_raw_constructor name : tactic = fun (asl,w as g)->
 let source=if name="ELam" then "source_cachedInferLams" else "source_cachedInferPis" in
 let predicate tm=try let f,args=strip_comb tm in fst(dest_const f)=source && length args=8 with _->false in
 let th=find(fun th->can(find_term predicate)(concl th))(map snd asl) in
 let args=snd(strip_comb(find_term predicate(concl th))) in
 let head,_=strip_comb(List.nth args 3) in
 if is_const head && fst(dest_const head)=name then ALL_TAC g else failwith "not the binder branch";;
let SOURCE_CACHED_LAMS_LOOP_FROM_RECURSIVE_CALLS = prove
 (`!peel mode env r d t k fvs stack st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame(d+k)(source_instantiateList(REVERSE fvs)t 0) /\
   source_cachedInferLams peel r d t k fvs stack st=INR(value,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_bulkLamsLoop peel(source_pureKnot mode fuel)env d t k(REVERSE fvs)stack)value`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CACHED_INFER_LAMS;SOURCE_BULK_LAMS_LOOP] THEN
    MESON_TAC[SOURCE_CACHED_LAMS_LEAF_FROM_RECURSIVE_CALLS];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN STRUCT_CASES_TAC(ISPEC `t:kexpr`(cases "kexpr")) THEN
  FIRST
   [source_cached_bulk_raw_constructor "ELam" THEN
    ASM_MESON_TAC[SOURCE_CACHED_LAMS_STEP_TRACE;SOURCE_CACHED_INFER_RUN_LOCAL;
     SOURCE_CACHED_WHNF_RUN_LOCAL;SOURCE_BULK_LAM_OPEN_FRAME;SOURCE_BULK_LAMS_STEP_JOIN;
     REVERSE_APPEND;REVERSE;APPEND;ADD_CLAUSES];
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_INFER_LAMS]) THEN
    ASM_REWRITE_TAC[SOURCE_BULK_LAMS_LOOP] THEN
    ASM_MESON_TAC[SOURCE_CACHED_LAMS_LEAF_FROM_RECURSIVE_CALLS]]);;
let SOURCE_CACHED_PIS_LOOP_FROM_RECURSIVE_CALLS = prove
 (`!peel mode env r d t k fvs stack st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame(d+k)(source_instantiateList(REVERSE fvs)t 0) /\
   source_cachedInferPis peel r d t k fvs stack st=INR(value,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_bulkPisLoop peel(source_pureKnot mode fuel)env d t k(REVERSE fvs)stack)value`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CACHED_INFER_PIS;SOURCE_BULK_PIS_LOOP] THEN
    MESON_TAC[SOURCE_CACHED_PIS_LEAF_FROM_RECURSIVE_CALLS];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN STRUCT_CASES_TAC(ISPEC `t:kexpr`(cases "kexpr")) THEN
  FIRST
   [source_cached_bulk_raw_constructor "EForall" THEN
    ASM_MESON_TAC[SOURCE_CACHED_PIS_STEP_TRACE;SOURCE_CACHED_INFER_RUN_LOCAL;
     SOURCE_CACHED_WHNF_RUN_LOCAL;SOURCE_BULK_PI_OPEN_FRAME;SOURCE_BULK_PIS_STEP_JOIN;
     REVERSE_APPEND;REVERSE;APPEND;ADD_CLAUSES];
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_INFER_PIS]) THEN
    ASM_REWRITE_TAC[SOURCE_BULK_PIS_LOOP] THEN
    ASM_MESON_TAC[SOURCE_CACHED_PIS_LEAF_FROM_RECURSIVE_CALLS]]);;
let source_cached_bulk_loop_simulation_theorems=[
 "SOURCE_CACHED_LAMS_LOOP_FROM_RECURSIVE_CALLS",SOURCE_CACHED_LAMS_LOOP_FROM_RECURSIVE_CALLS;
 "SOURCE_CACHED_PIS_LOOP_FROM_RECURSIVE_CALLS",SOURCE_CACHED_PIS_LOOP_FROM_RECURSIVE_CALLS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED BULK LOOP SIMULATION VERIFIED] %s\n%!" name)source_cached_bulk_loop_simulation_theorems;;
