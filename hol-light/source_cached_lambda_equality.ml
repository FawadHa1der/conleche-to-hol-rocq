(* CoreC.defeqLamsI: the bounded telescope traversal is separate from
   recursive-call fuel. Both opened bodies use the right domain annotation. *)
open Con_leche;;
open Source_inference;;
open Source_lambda;;
open Source_syntax;;
open Source_frame;;
open Source_io;;
open Source_cached_calls;;
open Source_cached_inference_operations;;
open Source_cached_call_composition;;
open Source_cached_comparison_lists;;
open Source_cached_effect_simulation;;
open Source_cached_memo_lanes;;
open Source_fuel_run_composition;;
open Source_success_refinement;;
open Source_knot_fuel_monotone;;
open Source_refinement_primitives;;
open Source_refinement_inference;;
let SOURCE_CACHED_OPEN_PAIR = new_definition
 `source_cachedOpenPair d A b1 b2=
   source_cachedBind(source_cachedInstOne b1(EFVar d A)0)(\o1.
    source_cachedBind(source_cachedInstOne b2(EFVar d A)0)(\o2.
     source_cachedPure(o1,o2)))`;;
let SOURCE_CACHED_LAMS_INNER = new_definition
 `source_cachedLamsInner mode r d b1 b2=
   source_cachedBind(source_cachedCallDefeq r(SUC d)b1 b2)(\ok.
    if ok then if source_verifiedChecks mode then
     source_cachedBind(source_cachedCallInfer r(SUC d)b1)(\t1.
      source_cachedBind(source_cachedCallInfer r(SUC d)b2)(\t2.
       source_cachedCallDefeq r(SUC d)t1 t2))
    else source_cachedPure T else source_cachedPure F)`;;
let SOURCE_CACHED_LAMS = new_recursive_definition num_RECURSION
 `(!mode r d A1 b1 A2 b2.source_cachedLams 0 mode r d A1 b1 A2 b2=
   source_cachedBind(source_cachedCallDefeq r d A1 A2)(\ok.if ok then
    source_cachedBind(source_cachedOpenPair d A2 b1 b2)(\opened.
     source_cachedLamsInner mode r d(FST opened)(SND opened))
    else source_cachedPure F)) /\
  (!peel mode r d A1 b1 A2 b2.source_cachedLams(SUC peel)mode r d A1 b1 A2 b2=
   source_cachedBind(source_cachedCallDefeq r d A1 A2)(\ok.if ok then
    source_cachedBind(source_cachedOpenPair d A2 b1 b2)(\opened.
     match FST opened,SND opened with
      ELam C1 c1,ELam C2 c2->if FST opened=SND opened then source_cachedPure T
       else source_cachedLams peel mode r(SUC d)C1 c1 C2 c2
      | _->source_cachedLamsInner mode r d(FST opened)(SND opened))
    else source_cachedPure F))`;;
let SOURCE_CACHED_OPEN_PAIR_RUN = prove
 (`!d A b1 b2 st.source_cachedOpenPair d A b1 b2 st=
   INR((source_inst1(EFVar d A)0 b1,source_inst1(EFVar d A)0 b2),st)`,
  REWRITE_TAC[SOURCE_CACHED_OPEN_PAIR;SOURCE_CACHED_INST_ONE;
   SOURCE_CACHED_BIND;SOURCE_CACHED_PURE;SOURCE_BIND_INR]);;
let SOURCE_KNOT_INFER_FAMILY_MONOTONE = prove
 (`!mode env d e.source_fuelMonotone
   (\fuel.source_call_infer(source_pureKnot mode fuel)env d e)`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL[`SourceMemoInfer`;`mode:source_mode`;
   `env:kenv`;`d:num`;`e:kexpr`]SOURCE_KNOT_UNARY_FAMILY_MONOTONE) THEN
  REWRITE_TAC[SOURCE_CACHED_UNARY_PURE]);;
let SOURCE_KNOT_LAMS_INNER_MONOTONE = prove
 (`!mode env d b1 b2.source_fuelMonotone
   (\fuel.source_defeqLamsInner mode(source_pureKnot mode fuel)env d b1 b2)`,
  REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN
  MESON_TAC[SOURCE_LAMS_INNER_REFINES;SOURCE_KNOT_FUEL_REFINES;SOURCE_RESULT_REFINES]);;
let SOURCE_KNOT_LAMS_MONOTONE = prove
 (`!peel mode env d A1 b1 A2 b2.source_fuelMonotone
   (\fuel.source_defeqLams mode(source_pureKnot mode fuel)env peel d A1 b1 A2 b2)`,
  REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN
  MESON_TAC[SOURCE_LAMS_REFINES;SOURCE_KNOT_FUEL_REFINES;SOURCE_RESULT_REFINES]);;
let SOURCE_ORIGINAL_LAMS_INNER_RUN = prove
 (`!mode env d b1 b2 value.
   source_fuelRuns(\fuel.source_defeqLamsInner mode(source_pureKnot mode fuel)env d b1 b2)value <=>
   ?ok.source_fuelRuns(\fuel.source_call_defeq(source_pureKnot mode fuel)env(SUC d)b1 b2)ok /\
    (if ok then if source_verifiedChecks mode then
      ?t1 t2.source_fuelRuns(\fuel.source_call_infer(source_pureKnot mode fuel)env(SUC d)b1)t1 /\
       source_fuelRuns(\fuel.source_call_infer(source_pureKnot mode fuel)env(SUC d)b2)t2 /\
       source_fuelRuns(\fuel.source_call_defeq(source_pureKnot mode fuel)env(SUC d)t1 t2)value
     else value=T else value=F)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_DEFEQ_LAMS_INNER] THEN
  SIMP_TAC[SOURCE_FUEL_RUNS_BIND;SOURCE_KNOT_BINARY_FAMILY_MONOTONE;
   SOURCE_KNOT_INFER_FAMILY_MONOTONE;SOURCE_FUEL_MONOTONE_BIND;
   SOURCE_FUEL_MONOTONE_PURE;COND_RAND;COND_RATOR] THEN
  BOOL_CASES_TAC `source_verifiedChecks mode` THEN ASM_REWRITE_TAC[] THEN
  MESON_TAC[SOURCE_FUEL_RUNS_PURE]);;
let SOURCE_CACHED_LAMS_INNER_SIMULATION = prove
 (`!mode env r d b1 b2 st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame(SUC d)b1 /\ source_frame(SUC d)b2 /\
   source_cachedLamsInner mode r d b1 b2 st=INR(value,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_defeqLamsInner mode(source_pureKnot mode fuel)env d b1 b2)value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?ok first.source_cachedCallDefeq r(SUC d)b1 b2 st=INR(ok,first) /\
    (if ok then if source_verifiedChecks mode then
      source_cachedBind(source_cachedCallInfer r(SUC d)b1)(\t1.
       source_cachedBind(source_cachedCallInfer r(SUC d)b2)(\t2.
        source_cachedCallDefeq r(SUC d)t1 t2))first
     else source_cachedPure T first else source_cachedPure F first)=INR(value,next)`
   (X_CHOOSE_THEN `ok:bool`(X_CHOOSE_THEN `first:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_CACHED_LAMS_INNER;SOURCE_CACHED_BIND_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env first /\
   source_fuelRuns(\fuel.source_call_defeq(source_pureKnot mode fuel)env(SUC d)b1 b2)ok`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_DEFEQ_RUN_LOCAL];ALL_TAC] THEN
  ASM_CASES_TAC `ok:bool` THENL
   [ALL_TAC;RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_PURE_RUN]) THEN
    ASM_REWRITE_TAC[SOURCE_ORIGINAL_LAMS_INNER_RUN] THEN ASM_MESON_TAC[]] THEN
  ASM_CASES_TAC `source_verifiedChecks mode` THENL
   [ALL_TAC;RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_PURE_RUN]) THEN
    ASM_REWRITE_TAC[SOURCE_ORIGINAL_LAMS_INNER_RUN] THEN ASM_MESON_TAC[]] THEN
  SUBGOAL_THEN `?t1 second t2 third.
    source_cachedCallInfer r(SUC d)b1 first=INR(t1,second) /\
    source_cachedCallInfer r(SUC d)b2 second=INR(t2,third) /\
    source_cachedCallDefeq r(SUC d)t1 t2 third=INR(value,next)`
   (X_CHOOSE_THEN `t1:kexpr`(X_CHOOSE_THEN `second:source_cached_state`
    (X_CHOOSE_THEN `t2:kexpr`(X_CHOOSE_THEN `third:source_cached_state` STRIP_ASSUME_TAC)))) THENL
   [ASM_MESON_TAC[SOURCE_CACHED_BIND_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env second /\ source_frame(SUC d)t1 /\
   source_fuelRuns(\fuel.source_call_infer(source_pureKnot mode fuel)env(SUC d)b1)t1`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_INFER_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env third /\ source_frame(SUC d)t2 /\
   source_fuelRuns(\fuel.source_call_infer(source_pureKnot mode fuel)env(SUC d)b2)t2`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_INFER_RUN_LOCAL];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_ORIGINAL_LAMS_INNER_RUN] THEN
  ASM_MESON_TAC[SOURCE_CACHED_DEFEQ_RUN_LOCAL]);;
let SOURCE_LAMS_OPENED_FRAMES = prove
 (`!d A1 b1 A2 b2.source_frame d(ELam A1 b1) /\ source_frame d(ELam A2 b2) ==>
   source_frame d A1 /\ source_frame d A2 /\
   source_frame(SUC d)(source_inst1(EFVar d A2)0 b1) /\
   source_frame(SUC d)(source_inst1(EFVar d A2)0 b2)`,
  MESON_TAC[SOURCE_FRAME_LAM;SOURCE_FRAME_OPEN]);;
let SOURCE_CACHED_LAMS_SIMULATION = prove
 (`!peel mode env r d A1 b1 A2 b2 st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d(ELam A1 b1) /\ source_frame d(ELam A2 b2) /\
   source_cachedLams peel mode r d A1 b1 A2 b2 st=INR(value,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_defeqLams mode(source_pureKnot mode fuel)env peel d A1 b1 A2 b2)value`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame d A1 /\ source_frame d A2 /\
   source_frame(SUC d)(source_inst1(EFVar d A2)0 b1) /\
   source_frame(SUC d)(source_inst1(EFVar d A2)0 b2)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LAMS_OPENED_FRAMES];ALL_TAC;
    ASM_MESON_TAC[SOURCE_LAMS_OPENED_FRAMES];ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_LAMS;SOURCE_CACHED_BIND_RUN;
   SOURCE_CACHED_OPEN_PAIR_RUN;FST;SND;injectivity "sum";PAIR_EQ]) THEN
  REWRITE_TAC[SOURCE_DEFEQ_LAMS;LET_DEF;LET_END_DEF] THEN
  REPEAT(FIRST[source_refinement_match_case_tac;source_refinement_cond_tac] THEN
   ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_PURE_RUN])) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?ok first.source_cachedCallDefeq r d A1 A2 st=INR(ok,first) /\
   source_cachedOK mode env first /\
   source_fuelRuns(\fuel.source_call_defeq(source_pureKnot mode fuel)env d A1 A2)ok`
   (X_CHOOSE_THEN `ok:bool`(X_CHOOSE_THEN `first:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_CACHED_DEFEQ_RUN_LOCAL];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_FUEL_RUNS_BIND;SOURCE_KNOT_BINARY_FAMILY_MONOTONE;
   SOURCE_KNOT_LAMS_INNER_MONOTONE;SOURCE_KNOT_LAMS_MONOTONE;
   SOURCE_FUEL_MONOTONE_PURE;SOURCE_FUEL_RUNS_PURE] THEN
  ASM_MESON_TAC[SOURCE_CACHED_LAMS_INNER_SIMULATION;SOURCE_CACHED_PURE_RUN]);;
let source_cached_lambda_equality_theorems=[
 "SOURCE_CACHED_OPEN_PAIR_RUN",SOURCE_CACHED_OPEN_PAIR_RUN;
 "SOURCE_KNOT_INFER_FAMILY_MONOTONE",SOURCE_KNOT_INFER_FAMILY_MONOTONE;
 "SOURCE_KNOT_LAMS_INNER_MONOTONE",SOURCE_KNOT_LAMS_INNER_MONOTONE;
 "SOURCE_KNOT_LAMS_MONOTONE",SOURCE_KNOT_LAMS_MONOTONE;
 "SOURCE_ORIGINAL_LAMS_INNER_RUN",SOURCE_ORIGINAL_LAMS_INNER_RUN;
 "SOURCE_CACHED_LAMS_INNER_SIMULATION",SOURCE_CACHED_LAMS_INNER_SIMULATION;
 "SOURCE_LAMS_OPENED_FRAMES",SOURCE_LAMS_OPENED_FRAMES;
 "SOURCE_CACHED_LAMS_SIMULATION",SOURCE_CACHED_LAMS_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED LAMBDA EQUALITY VERIFIED] %s\n%!" name)source_cached_lambda_equality_theorems;;
