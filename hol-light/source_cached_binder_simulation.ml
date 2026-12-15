(* Actual stateful telescope traversal composed with the original chained
   inference. The smaller recursive record is the mutual-knot induction
   hypothesis. Every intermediate state and opened frame comes from the
   executed body; no successful output or global fuel bound is assumed. *)
open Con_leche;;
open Source_inference;;
open Source_frame;;
open Source_io;;
open Source_io_app;;
open Source_lambda;;
open Source_list_inst;;
open Source_bulk_instantiation;;
open Source_cached_calls;;
open Source_cached_inference_body;;
open Source_cached_inference_operations;;
open Source_cached_call_composition;;
open Source_cached_bulk_step_joins;;
open Source_cached_bulk_leaf_simulation;;
open Source_cached_bulk_loop_simulation;;
open Source_binder_chained_inference;;
open Source_fuel_run_composition;;
open Source_knot;;
let SOURCE_CACHED_LAM_BODY_TRACE = prove
 (`!r fe d ty body st value next.
   source_cachedInferBody r fe d(ELam ty body)st=INR(value,next) <=>
   ?tty u afterTy afterSort.
    source_cachedCallInfer r d ty st=INR(tty,afterTy) /\
    source_cachedCallWhnf r d tty afterTy=INR(ESort u,afterSort) /\
    source_cachedInferLams source_cachedPeelFuel r d body 1[EFVar d ty][ty]afterSort=INR(value,next)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_INFER_BODY;SOURCE_CACHED_BIND_RUN] THEN
  EQ_TAC THENL
   [REPEAT STRIP_TAC THEN source_cached_bulk_step_match_tac THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_THROW;distinctness "sum"]) THEN ASM_MESON_TAC[];
    REPEAT STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`tty:kexpr`;`afterTy:source_cached_state`] THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`ESort u`;`afterSort:source_cached_state`] THEN ASM_REWRITE_TAC[]]);;
let SOURCE_CACHED_PI_BODY_TRACE = prove
 (`!r fe d ty body st value next.
   source_cachedInferBody r fe d(EForall ty body)st=INR(value,next) <=>
   ?tty u afterTy afterSort.
    source_cachedCallInfer r d ty st=INR(tty,afterTy) /\
    source_cachedCallWhnf r d tty afterTy=INR(ESort u,afterSort) /\
    source_cachedInferPis source_cachedPeelFuel r d body 1[EFVar d ty][u]afterSort=INR(value,next)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_INFER_BODY;SOURCE_CACHED_BIND_RUN] THEN
  EQ_TAC THENL
   [REPEAT STRIP_TAC THEN source_cached_bulk_step_match_tac THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_THROW;distinctness "sum"]) THEN ASM_MESON_TAC[];
    REPEAT STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`tty:kexpr`;`afterTy:source_cached_state`] THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`ESort u`;`afterSort:source_cached_state`] THEN ASM_REWRITE_TAC[]]);;
let SOURCE_CACHED_LAM_ORIGINAL_BODY_RUN = prove
 (`!mode env fe r d ty body st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d(ELam ty body) /\ source_cachedInferBody r fe d(ELam ty body)st=INR(value,next) ==>
   source_cachedOK mode env next /\
   ?fuel.source_inferFullBody(source_pureKnot mode fuel)env d(ELam ty body)=INR value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_LAM_BODY_TRACE;SOURCE_FRAME_LAM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (X_CHOOSE_THEN `tty:kexpr`(X_CHOOSE_THEN `u:klevel`
        (X_CHOOSE_THEN `afterTy:source_cached_state`
          (X_CHOOSE_THEN `afterSort:source_cached_state` STRIP_ASSUME_TAC))))))) THEN
  MP_TAC(ISPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d:num`;`ty:kexpr`;
    `st:source_cached_state`;`tty:kexpr`;`afterTy:source_cached_state`]
    SOURCE_CACHED_INFER_RUN_LOCAL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN STRIP_ASSUME_TAC] THEN
  MP_TAC(ISPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d:num`;`tty:kexpr`;
    `afterTy:source_cached_state`;`ESort u`;`afterSort:source_cached_state`]
    SOURCE_CACHED_WHNF_RUN_LOCAL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN STRIP_ASSUME_TAC] THEN
  SUBGOAL_THEN `source_frame(d+1)(source_instantiateList(REVERSE[EFVar d ty])body 0)`
    ASSUME_TAC THENL
   [REWRITE_TAC[REVERSE;APPEND;SOURCE_INSTANTIATE_LIST_SINGLE;ARITH_RULE `d+1=SUC d`] THEN
    MATCH_MP_TAC SOURCE_FRAME_OPEN THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(ISPECL [`source_cachedPeelFuel`;`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;
    `d:num`;`body:kexpr`;`1`;`[EFVar d ty]`;`[ty:kexpr]`;`afterSort:source_cached_state`;
    `value:kexpr`;`next:source_cached_state`] SOURCE_CACHED_LAMS_LOOP_FROM_RECURSIVE_CALLS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `bulkfuel:num` ASSUME_TAC o REWRITE_RULE[REVERSE;APPEND;SOURCE_FUEL_RUNS])) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(ISPECL [`mode:source_mode`;`env:kenv`;`source_cachedPeelFuel`;`bulkfuel:num`;
    `d:num`;`ty:kexpr`;`body:kexpr`;`value:kexpr`;`tty:kexpr`;`u:klevel`]
    SOURCE_BULK_LAMS_INITIAL_CHAINED_BODY) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `fuel:num` (LABEL_TAC "run") o REWRITE_RULE[SOURCE_FUEL_RUNS]) THEN
  MP_TAC(SPEC `fuel:num` num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC)) THENL
   [REMOVE_THEN "run" MP_TAC THEN REWRITE_TAC[SOURCE_KNOT_ZERO_NEVER_INFERS];
    EXISTS_TAC `n:num` THEN REMOVE_THEN "run" (ACCEPT_TAC o REWRITE_RULE[SOURCE_KNOT_INFER_SLOT])]);;
let SOURCE_CACHED_PI_ORIGINAL_BODY_RUN = prove
 (`!mode env fe r d ty body st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d(EForall ty body) /\ source_cachedInferBody r fe d(EForall ty body)st=INR(value,next) ==>
   source_cachedOK mode env next /\
   ?fuel.source_inferFullBody(source_pureKnot mode fuel)env d(EForall ty body)=INR value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_PI_BODY_TRACE;SOURCE_FRAME_PI_PARTS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (X_CHOOSE_THEN `tty:kexpr`(X_CHOOSE_THEN `u:klevel`
        (X_CHOOSE_THEN `afterTy:source_cached_state`
          (X_CHOOSE_THEN `afterSort:source_cached_state` STRIP_ASSUME_TAC))))))) THEN
  MP_TAC(ISPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d:num`;`ty:kexpr`;
    `st:source_cached_state`;`tty:kexpr`;`afterTy:source_cached_state`]
    SOURCE_CACHED_INFER_RUN_LOCAL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN STRIP_ASSUME_TAC] THEN
  MP_TAC(ISPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d:num`;`tty:kexpr`;
    `afterTy:source_cached_state`;`ESort u`;`afterSort:source_cached_state`]
    SOURCE_CACHED_WHNF_RUN_LOCAL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN STRIP_ASSUME_TAC] THEN
  SUBGOAL_THEN `source_frame(d+1)(source_instantiateList(REVERSE[EFVar d ty])body 0)`
    ASSUME_TAC THENL
   [REWRITE_TAC[REVERSE;APPEND;SOURCE_INSTANTIATE_LIST_SINGLE;ARITH_RULE `d+1=SUC d`] THEN
    MATCH_MP_TAC SOURCE_FRAME_OPEN THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(ISPECL [`source_cachedPeelFuel`;`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;
    `d:num`;`body:kexpr`;`1`;`[EFVar d ty]`;`[u:klevel]`;`afterSort:source_cached_state`;
    `value:kexpr`;`next:source_cached_state`] SOURCE_CACHED_PIS_LOOP_FROM_RECURSIVE_CALLS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `bulkfuel:num` ASSUME_TAC o REWRITE_RULE[REVERSE;APPEND;SOURCE_FUEL_RUNS])) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(ISPECL [`mode:source_mode`;`env:kenv`;`source_cachedPeelFuel`;`bulkfuel:num`;
    `d:num`;`ty:kexpr`;`body:kexpr`;`value:kexpr`;`tty:kexpr`;`u:klevel`]
    SOURCE_BULK_PIS_INITIAL_CHAINED_BODY) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `fuel:num` (LABEL_TAC "run") o REWRITE_RULE[SOURCE_FUEL_RUNS]) THEN
  MP_TAC(SPEC `fuel:num` num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC)) THENL
   [REMOVE_THEN "run" MP_TAC THEN REWRITE_TAC[SOURCE_KNOT_ZERO_NEVER_INFERS];
    EXISTS_TAC `n:num` THEN REMOVE_THEN "run" (ACCEPT_TAC o REWRITE_RULE[SOURCE_KNOT_INFER_SLOT])]);;
let source_cached_binder_simulation_theorems=[
 "SOURCE_CACHED_LAM_BODY_TRACE",SOURCE_CACHED_LAM_BODY_TRACE;
 "SOURCE_CACHED_PI_BODY_TRACE",SOURCE_CACHED_PI_BODY_TRACE;
 "SOURCE_CACHED_LAM_ORIGINAL_BODY_RUN",SOURCE_CACHED_LAM_ORIGINAL_BODY_RUN;
 "SOURCE_CACHED_PI_ORIGINAL_BODY_RUN",SOURCE_CACHED_PI_ORIGINAL_BODY_RUN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED BINDER SIMULATION VERIFIED] %s\n%!" name)source_cached_binder_simulation_theorems;;
