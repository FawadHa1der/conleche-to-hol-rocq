(* Fuel joins at a literal binder-loop step. The peel count and pure
   recursive fuel are separate: only the latter is enlarged. *)
open Con_leche;;
open Source_inference;;
open Source_lambda;;
open Source_cached_calls;;
open Source_cached_inference_operations;;
open Source_cached_inference_loops;;
open Source_cached_bulk_mirrors;;
open Source_cached_bulk_mirror_fuel;;
open Source_cached_bulk_leaf_simulation;;
open Source_cached_memo_lanes;;
open Source_fuel_run_composition;;
let SOURCE_FUEL_RUNS_THREE = prove
 (`!p:num->source_error+A. !q:num->source_error+B. !r:num->source_error+C. !a b c.
   source_fuelMonotone p /\ source_fuelMonotone q /\ source_fuelMonotone r /\
   source_fuelRuns p a /\ source_fuelRuns q b /\ source_fuelRuns r c ==>
   ?fuel. p fuel=INR a /\ q fuel=INR b /\ r fuel=INR c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FUEL_RUNS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2(X_CHOOSE_TAC `f1:num`)
    (CONJUNCTS_THEN2(X_CHOOSE_TAC `f2:num`)(X_CHOOSE_TAC `f3:num`)))))) THEN
  EXISTS_TAC `f1+f2+f3:num` THEN
  ASM_MESON_TAC[SOURCE_FUEL_MONOTONE;ARITH_RULE `f1<=f1+f2+f3`;
   ARITH_RULE `f2<=f1+f2+f3`;ARITH_RULE `f3<=f1+f2+f3`]);;
let SOURCE_BULK_LAMS_STEP_JOIN = prove
 (`!mode env peel d ty body k fvs stack tty u value.
   source_fuelRuns(\fuel.source_call_infer(source_pureKnot mode fuel)env(d+k)
    (source_instantiateList fvs ty 0))tty /\
   source_fuelRuns(\fuel.source_call_whnf(source_pureKnot mode fuel)env(d+k)tty)(ESort u) /\
   source_fuelRuns(\fuel.source_bulkLamsLoop peel(source_pureKnot mode fuel)env d body(SUC k)
    (CONS(EFVar(d+k)(source_instantiateList fvs ty 0))fvs)
    (CONS(source_instantiateList fvs ty 0)stack))value ==>
   source_fuelRuns(\fuel.source_bulkLamsLoop(SUC peel)(source_pureKnot mode fuel)env d
    (ELam ty body)k fvs stack)value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\fuel.source_call_infer(source_pureKnot mode fuel)env(d+k)(source_instantiateList fvs ty 0)`;
    `\fuel.source_call_whnf(source_pureKnot mode fuel)env(d+k)tty`;
    `\fuel.source_bulkLamsLoop peel(source_pureKnot mode fuel)env d body(SUC k)
      (CONS(EFVar(d+k)(source_instantiateList fvs ty 0))fvs)
      (CONS(source_instantiateList fvs ty 0)stack)`;
    `tty:kexpr`;`ESort u`;`value:kexpr`] SOURCE_FUEL_RUNS_THREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_BULK_LAMS_FUEL_MONOTONE] THEN
    MP_TAC(SPECL[`SourceMemoInfer`;`mode:source_mode`;`env:kenv`;`d+k:num`;
      `source_instantiateList fvs ty 0`]SOURCE_KNOT_UNARY_FAMILY_MONOTONE) THEN
    MP_TAC(SPECL[`SourceMemoWhnf`;`mode:source_mode`;`env:kenv`;`d+k:num`;`tty:kexpr`]
      SOURCE_KNOT_UNARY_FAMILY_MONOTONE) THEN
    REWRITE_TAC[SOURCE_CACHED_UNARY_PURE] THEN MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `fuel:num` (STRIP_ASSUME_TAC o REWRITE_RULE[])) THEN
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `fuel:num` THEN
    ASM_REWRITE_TAC[SOURCE_BULK_LAMS_LOOP;LET_DEF;LET_END_DEF;SOURCE_BIND_INR]]);;
let SOURCE_BULK_PIS_STEP_JOIN = prove
 (`!mode env peel d ty body k fvs stack tty u value.
   source_fuelRuns(\fuel.source_call_infer(source_pureKnot mode fuel)env(d+k)
    (source_instantiateList fvs ty 0))tty /\
   source_fuelRuns(\fuel.source_call_whnf(source_pureKnot mode fuel)env(d+k)tty)(ESort u) /\
   source_fuelRuns(\fuel.source_bulkPisLoop peel(source_pureKnot mode fuel)env d body(SUC k)
    (CONS(EFVar(d+k)(source_instantiateList fvs ty 0))fvs)(CONS u stack))value ==>
   source_fuelRuns(\fuel.source_bulkPisLoop(SUC peel)(source_pureKnot mode fuel)env d
    (EForall ty body)k fvs stack)value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\fuel.source_call_infer(source_pureKnot mode fuel)env(d+k)(source_instantiateList fvs ty 0)`;
    `\fuel.source_call_whnf(source_pureKnot mode fuel)env(d+k)tty`;
    `\fuel.source_bulkPisLoop peel(source_pureKnot mode fuel)env d body(SUC k)
      (CONS(EFVar(d+k)(source_instantiateList fvs ty 0))fvs)(CONS u stack)`;
    `tty:kexpr`;`ESort u`;`value:kexpr`] SOURCE_FUEL_RUNS_THREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_BULK_PIS_FUEL_MONOTONE] THEN
    MP_TAC(SPECL[`SourceMemoInfer`;`mode:source_mode`;`env:kenv`;`d+k:num`;
      `source_instantiateList fvs ty 0`]SOURCE_KNOT_UNARY_FAMILY_MONOTONE) THEN
    MP_TAC(SPECL[`SourceMemoWhnf`;`mode:source_mode`;`env:kenv`;`d+k:num`;`tty:kexpr`]
      SOURCE_KNOT_UNARY_FAMILY_MONOTONE) THEN
    REWRITE_TAC[SOURCE_CACHED_UNARY_PURE] THEN MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `fuel:num` (STRIP_ASSUME_TAC o REWRITE_RULE[])) THEN
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `fuel:num` THEN
    ASM_REWRITE_TAC[SOURCE_BULK_PIS_LOOP;LET_DEF;LET_END_DEF;SOURCE_BIND_INR]]);;
let source_cached_bulk_step_match_tac : tactic = fun (asl,w as g)->
 let predicate tm=try let f,args=strip_comb tm in fst(dest_const f)="_MATCH" && length args=2 with _->false in
 let th=find(fun th->can(find_term predicate)(concl th))(map snd asl) in
 let scrutinee=hd(snd(strip_comb(find_term predicate(concl th)))) in
 STRUCT_CASES_THEN SUBST_ALL_TAC (ISPEC scrutinee(cases "kexpr"))g;;
let SOURCE_CACHED_LAMS_STEP_TRACE = prove
 (`!peel r d ty body k fvs stack st value next.
   source_cachedInferLams(SUC peel)r d(ELam ty body)k fvs stack st=INR(value,next) ==>
   ?tty u s1 s2.
    source_cachedCallInfer r(d+k)(source_instantiateList(REVERSE fvs)ty 0)st=INR(tty,s1) /\
    source_cachedCallWhnf r(d+k)tty s1=INR(ESort u,s2) /\
    source_cachedInferLams peel r d body(SUC k)
     (APPEND fvs[EFVar(d+k)(source_instantiateList(REVERSE fvs)ty 0)])
     (CONS(source_instantiateList(REVERSE fvs)ty 0)stack)s2=INR(value,next)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_INFER_LAMS;SOURCE_CACHED_BIND_RUN;
    SOURCE_CACHED_INST_REV_RUN] THEN REPEAT STRIP_TAC THEN
  source_cached_bulk_step_match_tac THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_THROW;distinctness "sum"]) THEN ASM_MESON_TAC[]);;
let SOURCE_CACHED_PIS_STEP_TRACE = prove
 (`!peel r d ty body k fvs stack st value next.
   source_cachedInferPis(SUC peel)r d(EForall ty body)k fvs stack st=INR(value,next) ==>
   ?tty u s1 s2.
    source_cachedCallInfer r(d+k)(source_instantiateList(REVERSE fvs)ty 0)st=INR(tty,s1) /\
    source_cachedCallWhnf r(d+k)tty s1=INR(ESort u,s2) /\
    source_cachedInferPis peel r d body(SUC k)
     (APPEND fvs[EFVar(d+k)(source_instantiateList(REVERSE fvs)ty 0)])
     (CONS u stack)s2=INR(value,next)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_INFER_PIS;SOURCE_CACHED_BIND_RUN;
    SOURCE_CACHED_INST_REV_RUN] THEN REPEAT STRIP_TAC THEN
  source_cached_bulk_step_match_tac THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_THROW;distinctness "sum"]) THEN ASM_MESON_TAC[]);;
let source_cached_bulk_step_joins_theorems=[
 "SOURCE_FUEL_RUNS_THREE",SOURCE_FUEL_RUNS_THREE;
 "SOURCE_BULK_LAMS_STEP_JOIN",SOURCE_BULK_LAMS_STEP_JOIN;
 "SOURCE_BULK_PIS_STEP_JOIN",SOURCE_BULK_PIS_STEP_JOIN;
 "SOURCE_CACHED_LAMS_STEP_TRACE",SOURCE_CACHED_LAMS_STEP_TRACE;
 "SOURCE_CACHED_PIS_STEP_TRACE",SOURCE_CACHED_PIS_STEP_TRACE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED BULK STEP JOINS VERIFIED] %s\n%!" name)source_cached_bulk_step_joins_theorems;;
