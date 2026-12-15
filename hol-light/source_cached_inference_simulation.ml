(* Complete inference dispatch at logical indexed views. The recursive
   record premise is the smaller-knot induction hypothesis. The theorem
   preserves the actual returned CState and constructs fuel for the
   original full/IO body, rather than replacing the checker by a mirror. *)
open Con_leche;;
open Source_inference;;
open Source_frame;;
open Source_syntax;;
open Source_io;;
open Source_io_app;;
open Source_io_let;;
open Source_projection;;
open Source_cached_calls;;
open Source_cached_inference_operations;;
open Source_cached_inference_body;;
open Source_cached_effect_simulation;;
open Source_cached_call_composition;;
open Source_cached_leaf_refinement;;
open Source_cached_invariant;;
open Source_cached_memo_lanes;;
open Source_cached_memo_wrappers;;
open Source_cached_bulk_leaf_simulation;;
open Source_cached_bulk_step_joins;;
open Source_cached_spine_simulation;;
open Source_cached_binder_simulation;;
open Source_binder_chained_inference;;
open Source_spine_chained_inference;;
open Source_fuel_run_composition;;
open Source_knot;;
let SOURCE_FUEL_RUNS_FIVE = prove
 (`!p:num->source_error+A. !q:num->source_error+B. !r:num->source_error+C.
   !s:num->source_error+D. !t:num->source_error+E. !a b c d e.
   source_fuelMonotone p /\ source_fuelMonotone q /\ source_fuelMonotone r /\
   source_fuelMonotone s /\ source_fuelMonotone t /\
   source_fuelRuns p a /\ source_fuelRuns q b /\ source_fuelRuns r c /\
   source_fuelRuns s d /\ source_fuelRuns t e ==>
   ?fuel.p fuel=INR a /\ q fuel=INR b /\ r fuel=INR c /\ s fuel=INR d /\ t fuel=INR e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FUEL_RUNS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?f1.(p:num->source_error+A)f1=INR a` (X_CHOOSE_TAC `f1:num`) THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `?f2.(q:num->source_error+B)f2=INR b` (X_CHOOSE_TAC `f2:num`) THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `?f3.(r:num->source_error+C)f3=INR c` (X_CHOOSE_TAC `f3:num`) THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `?f4.(s:num->source_error+D)f4=INR d` (X_CHOOSE_TAC `f4:num`) THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `?f5.(t:num->source_error+E)f5=INR e` (X_CHOOSE_TAC `f5:num`) THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  EXISTS_TAC `f1+f2+f3+f4+f5:num` THEN
  ASM_MESON_TAC[SOURCE_FUEL_MONOTONE;ARITH_RULE `f1<=f1+f2+f3+f4+f5`;
   ARITH_RULE `f2<=f1+f2+f3+f4+f5`;ARITH_RULE `f3<=f1+f2+f3+f4+f5`;
   ARITH_RULE `f4<=f1+f2+f3+f4+f5`;ARITH_RULE `f5<=f1+f2+f3+f4+f5`]);;
let SOURCE_CACHED_LET_BODY_TRACE = prove
 (`!r fe d ty v body st value next.
   source_cachedInferBody r fe d(ELet ty v body)st=INR(value,next) <=>
   ?tty u tv s1 s2 s3 s4.
    source_cachedCallInfer r d ty st=INR(tty,s1) /\
    source_cachedEnsureSort r d tty s1=INR(u,s2) /\
    source_cachedCallInfer r d v s2=INR(tv,s3) /\
    source_cachedCallDefeq r d tv ty s3=INR(T,s4) /\
    source_cachedCallInfer r d(source_inst1 v 0 body)s4=INR(value,next)`,
  let unpack x s =
    DISCH_THEN(X_CHOOSE_THEN x(X_CHOOSE_THEN s(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) in
  let supply x s =
    MAP_EVERY EXISTS_TAC [x;s] THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] in
  let finish = REWRITE_TAC[SOURCE_CACHED_REQUIRE;SOURCE_CACHED_INST_ONE;
    SOURCE_CACHED_BIND;SOURCE_CACHED_PURE;SOURCE_CACHED_THROW;
    SOURCE_BIND_INR;SOURCE_BIND_INL;distinctness "sum"] in
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_INFER_BODY] THEN
  REPLICATE_TAC 4 (PURE_ONCE_REWRITE_TAC[SOURCE_CACHED_BIND_RUN] THEN BETA_TAC) THEN
  EQ_TAC THENL
   [unpack `tty:kexpr` `s1:source_cached_state` THEN
    unpack `u:klevel` `s2:source_cached_state` THEN
    unpack `tv:kexpr` `s3:source_cached_state` THEN
    DISCH_THEN(X_CHOOSE_THEN `ok:bool`(X_CHOOSE_THEN `s4:source_cached_state` MP_TAC)) THEN
    BOOL_CASES_TAC `ok:bool` THEN finish THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`tty:kexpr`;`u:klevel`;`tv:kexpr`;`s1:source_cached_state`;
      `s2:source_cached_state`;`s3:source_cached_state`;`s4:source_cached_state`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(itlist X_CHOOSE_THEN [`tty:kexpr`;`u:klevel`;`tv:kexpr`;`s1:source_cached_state`;
      `s2:source_cached_state`;`s3:source_cached_state`;`s4:source_cached_state`] STRIP_ASSUME_TAC) THEN
    supply `tty:kexpr` `s1:source_cached_state` THEN
    supply `u:klevel` `s2:source_cached_state` THEN
    supply `tv:kexpr` `s3:source_cached_state` THEN
    supply `T` `s4:source_cached_state` THEN finish THEN FIRST_ASSUM ACCEPT_TAC]);;
let SOURCE_CACHED_LET_ORIGINAL_BODY_RUN = prove
 (`!mode env fe r d ty v body st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d(ELet ty v body) /\ source_cachedInferBody r fe d(ELet ty v body)st=INR(value,next) ==>
   source_cachedOK mode env next /\
   ?fuel.source_inferFullBody(source_pureKnot mode fuel)env d(ELet ty v body)=INR value`,
  let apply_run th args =
    MP_TAC(SPECL ([`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d:num`] @ args) th) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN STRIP_ASSUME_TAC] in
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_LET_BODY_TRACE;SOURCE_FRAME_LET_PARTS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "calls")
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (itlist X_CHOOSE_THEN [`tty:kexpr`;`u:klevel`;`tv:kexpr`;`s1:source_cached_state`;
        `s2:source_cached_state`;`s3:source_cached_state`;`s4:source_cached_state`] STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `source_frame d(source_inst1 v 0 body)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAME_INSTANTIATE THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  apply_run SOURCE_CACHED_INFER_RUN_LOCAL
    [`ty:kexpr`;`st:source_cached_state`;`tty:kexpr`;`s1:source_cached_state`] THEN
  apply_run SOURCE_CACHED_SORT_RUN_LOCAL
    [`tty:kexpr`;`s1:source_cached_state`;`u:klevel`;`s2:source_cached_state`] THEN
  apply_run SOURCE_CACHED_INFER_RUN_LOCAL
    [`v:kexpr`;`s2:source_cached_state`;`tv:kexpr`;`s3:source_cached_state`] THEN
  USE_THEN "calls" (MP_TAC o SPECL [`d:num`;`tv:kexpr`;`ty:kexpr`] o
    CONJUNCT1 o CONJUNCT2 o REWRITE_RULE[SOURCE_CACHED_CALLS_SIM]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CACHED_RESULT_SIM] THEN
  DISCH_THEN(MP_TAC o SPECL [`s3:source_cached_state`;`T`;`s4:source_cached_state`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN STRIP_ASSUME_TAC] THEN
  apply_run SOURCE_CACHED_INFER_RUN_LOCAL
    [`source_inst1 v 0 body`;`s4:source_cached_state`;`value:kexpr`;`next:source_cached_state`] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\fuel.source_call_infer(source_pureKnot mode fuel)env d ty`;
    `\fuel.source_ensureSort(source_pureKnot mode fuel)env d tty`;
    `\fuel.source_call_infer(source_pureKnot mode fuel)env d v`;
    `\fuel.source_call_defeq(source_pureKnot mode fuel)env d tv ty`;
    `\fuel.source_call_infer(source_pureKnot mode fuel)env d(source_inst1 v 0 body)`;
    `tty:kexpr`;`u:klevel`;`tv:kexpr`;`T`;`value:kexpr`] SOURCE_FUEL_RUNS_FIVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REWRITE_RULE[SOURCE_CACHED_UNARY_PURE]
      (SPEC `SourceMemoInfer` SOURCE_KNOT_UNARY_FAMILY_MONOTONE);
      SOURCE_KNOT_SORT_FAMILY_MONOTONE;SOURCE_KNOT_BINARY_FAMILY_MONOTONE];
    DISCH_THEN(X_CHOOSE_THEN `fuel:num` (STRIP_ASSUME_TAC o REWRITE_RULE[])) THEN
    EXISTS_TAC `fuel:num` THEN
    ASM_REWRITE_TAC[SOURCE_INFER_FULL_BODY;SOURCE_INFER_BODY;SOURCE_BIND_INR;SOURCE_GUARD]]);;
let SOURCE_CACHED_PROJECTION_GRADE_BODY_RUN = prove
 (`!full mode env fe r d sn i pe st value next.
   source_cachedCallsSim mode env r(source_gradeCalls full mode) /\ source_cachedOK mode env st /\
   (!cn field.source_indexedFindProj fe cn field=Env_findProj env cn field) /\
   source_frame d(EProj sn i pe) /\ source_cachedInferBody r fe d(EProj sn i pe)st=INR(value,next) ==>
   source_cachedOK mode env next /\
   ?fuel.source_inferBody full(source_gradeCalls full mode fuel)env d(EProj sn i pe)=INR value`,
  let apply_run th args =
    MP_TAC(SPECL args th) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN STRIP_ASSUME_TAC] in
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_INFER_BODY;SOURCE_CACHED_BIND_RUN;SOURCE_FRAME_PROJ] THEN
  REPLICATE_TAC 4 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `tpe:kexpr` (X_CHOOSE_THEN `s1:source_cached_state`
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `te:kexpr`
      (X_CHOOSE_THEN `s2:source_cached_state` STRIP_ASSUME_TAC))))) THEN
  apply_run SOURCE_CACHED_GRADE_INFER_RUN
    [`full:bool`;`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d:num`;
     `pe:kexpr`;`st:source_cached_state`;`tpe:kexpr`;`s1:source_cached_state`] THEN
  apply_run SOURCE_CACHED_GRADE_WHNF_RUN
    [`full:bool`;`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;`d:num`;
     `tpe:kexpr`;`s1:source_cached_state`;`te:kexpr`;`s2:source_cached_state`] THEN
  apply_run SOURCE_CACHED_PROJECTION_CORRECT
    [`mode:source_mode`;`env:kenv`;`fe:source_indexed_env`;`sn:kname`;`i:num`;
     `pe:kexpr`;`te:kexpr`;`s2:source_cached_state`;`value:kexpr`;`next:source_cached_state`] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(ISPECL [`\fuel.source_call_infer(source_gradeCalls full mode fuel)env d pe`;
    `\fuel.source_call_whnf(source_gradeCalls full mode fuel)env d tpe`;`tpe:kexpr`;`te:kexpr`]
    SOURCE_FUEL_RUNS_COMMON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_GRADE_INFER_FUEL_MONOTONE;SOURCE_GRADE_WHNF_FUEL_MONOTONE];
    DISCH_THEN(X_CHOOSE_THEN `fuel:num` (STRIP_ASSUME_TAC o REWRITE_RULE[])) THEN
    EXISTS_TAC `fuel:num` THEN ASM_REWRITE_TAC[SOURCE_INFER_BODY;SOURCE_BIND_INR]]);;
let SOURCE_CACHED_IO_LAM_BODY_RUN = prove
 (`!mode env fe r d ty body st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d(ELam ty body) /\
   source_cachedInferIOBody(source_cachedIOView r)fe d(ELam ty body)st=INR(value,next) ==>
   source_cachedOK mode env next /\
   ?fuel.source_inferOnlyBody(source_ioView(source_pureKnot mode fuel))env d(ELam ty body)=INR value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_INFER_IO_BODY;SOURCE_CACHED_BIND_RUN;
    SOURCE_CACHED_INST_ONE;SOURCE_CACHED_ABSTRACT_ONE;SOURCE_CACHED_PURE_RUN;SOURCE_FRAME_LAM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `opened:kexpr`(X_CHOOSE_THEN `openst:source_cached_state`
    (CONJUNCTS_THEN2 (LABEL_TAC "opened") MP_TAC))) THEN
  REMOVE_THEN "opened" (fun th->REWRITE_TAC[th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `bt:kexpr`(X_CHOOSE_THEN `s1:source_cached_state`
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `closed:kexpr`(X_CHOOSE_THEN `s2:source_cached_state`
    (CONJUNCTS_THEN2 (LABEL_TAC "closed") MP_TAC))) THEN
  REMOVE_THEN "closed" (fun th->REWRITE_TAC[th]) THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `source_frame(SUC d)(source_inst1(EFVar d ty)0 body)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAME_OPEN THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedCallsSim mode env(source_cachedIOView r)(source_gradeCalls F mode)`
    ASSUME_TAC THENL
   [SUBGOAL_THEN `source_gradeCalls F mode=(\fuel.source_ioView(source_pureKnot mode fuel))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM;SOURCE_GRADE_CALLS];ALL_TAC] THEN
    MP_TAC(ISPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;
      `source_pureKnot mode`] SOURCE_CACHED_CALLS_SIM_IO) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  MP_TAC(ISPECL [`F`;`mode:source_mode`;`env:kenv`;`source_cachedIOView r`;`SUC d`;
    `source_inst1(EFVar d ty)0 body`;`st:source_cached_state`;`bt:kexpr`;`s1:source_cached_state`]
    SOURCE_CACHED_GRADE_INFER_RUN) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `fuel:num` ASSUME_TAC o REWRITE_RULE[SOURCE_FUEL_RUNS;SOURCE_GRADE_CALLS]))) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;EXISTS_TAC `fuel:num`] THEN
  ASM_REWRITE_TAC[SOURCE_INFER_ONLY_BODY;SOURCE_INFER_BODY;SOURCE_BIND_INR]);;
let SOURCE_CACHED_IO_LET_BODY_RUN = prove
 (`!mode env fe r d ty v body st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d(ELet ty v body) /\
   source_cachedInferIOBody(source_cachedIOView r)fe d(ELet ty v body)st=INR(value,next) ==>
   source_cachedOK mode env next /\
   ?fuel.source_inferOnlyBody(source_ioView(source_pureKnot mode fuel))env d(ELet ty v body)=INR value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_INFER_IO_BODY;SOURCE_CACHED_INST_ONE;
    SOURCE_CACHED_BIND;SOURCE_CACHED_PURE;SOURCE_BIND_INR;FST;SND;SOURCE_FRAME_LET_PARTS] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `source_frame d(source_inst1 v 0 body)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAME_INSTANTIATE THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedCallsSim mode env(source_cachedIOView r)(source_gradeCalls F mode)`
    ASSUME_TAC THENL
   [SUBGOAL_THEN `source_gradeCalls F mode=(\fuel.source_ioView(source_pureKnot mode fuel))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM;SOURCE_GRADE_CALLS];ALL_TAC] THEN
    MP_TAC(ISPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;
      `source_pureKnot mode`] SOURCE_CACHED_CALLS_SIM_IO) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  MP_TAC(ISPECL [`F`;`mode:source_mode`;`env:kenv`;`source_cachedIOView r`;`d:num`;
    `source_inst1 v 0 body`;`st:source_cached_state`;`value:kexpr`;`next:source_cached_state`]
    SOURCE_CACHED_GRADE_INFER_RUN) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `fuel:num` ASSUME_TAC o REWRITE_RULE[SOURCE_FUEL_RUNS;SOURCE_GRADE_CALLS]))) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;EXISTS_TAC `fuel:num`] THEN
  ASM_REWRITE_TAC[SOURCE_INFER_ONLY_BODY;SOURCE_INFER_BODY;SOURCE_BIND_INR]);;
let SOURCE_CACHED_IO_PI_BODY_RUN = prove
 (`!mode env fe r d ty body st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d(EForall ty body) /\
   source_cachedInferIOBody(source_cachedIOView r)fe d(EForall ty body)st=INR(value,next) ==>
   source_cachedOK mode env next /\
   ?fuel.source_inferOnlyBody(source_ioView(source_pureKnot mode fuel))env d(EForall ty body)=INR value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_INFER_IO_BODY;SOURCE_CACHED_BIND_RUN;
    SOURCE_FRAME_PI_PARTS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `tty:kexpr`(X_CHOOSE_THEN `s1:source_cached_state`
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `wtty:kexpr`(X_CHOOSE_THEN `s2:source_cached_state`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tail")))) THEN
  SUBGOAL_THEN `?u.wtty=ESort u` (X_CHOOSE_THEN `u:klevel` SUBST_ALL_TAC) THENL
   [REMOVE_THEN "tail" MP_TAC THEN STRUCT_CASES_TAC(ISPEC `wtty:kexpr`(cases "kexpr")) THEN
    REWRITE_TAC[SOURCE_CACHED_THROW;distinctness "sum";distinctness "kexpr";injectivity "kexpr"] THEN
    MESON_TAC[];ALL_TAC] THEN
  REMOVE_THEN "tail" MP_TAC THEN
  REWRITE_TAC[SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_INST_ONE;SOURCE_CACHED_PURE_RUN;
    SOURCE_CACHED_ENSURE_SORT_RUN] THEN
  DISCH_THEN(X_CHOOSE_THEN `opened:kexpr`(X_CHOOSE_THEN `openst:source_cached_state`
    (CONJUNCTS_THEN2 (LABEL_TAC "opened") MP_TAC))) THEN
  REMOVE_THEN "opened" (fun th->REWRITE_TAC[th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `bt:kexpr`(X_CHOOSE_THEN `s3:source_cached_state`
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `v:klevel`(X_CHOOSE_THEN `s4:source_cached_state`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN SUBST_ALL_TAC)))) THEN
  SUBGOAL_THEN `source_frame(SUC d)(source_inst1(EFVar d ty)0 body)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAME_OPEN THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedCallsSim mode env(source_cachedIOView r)(source_gradeCalls F mode)`
    ASSUME_TAC THENL
   [SUBGOAL_THEN `source_gradeCalls F mode=(\fuel.source_ioView(source_pureKnot mode fuel))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM;SOURCE_GRADE_CALLS];ALL_TAC] THEN
    MP_TAC(ISPECL [`mode:source_mode`;`env:kenv`;`r:source_cached_calls`;
      `source_pureKnot mode`] SOURCE_CACHED_CALLS_SIM_IO) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  MP_TAC(ISPECL [`F`;`mode:source_mode`;`env:kenv`;`source_cachedIOView r`;`d:num`;
    `ty:kexpr`;`st:source_cached_state`;`tty:kexpr`;`s1:source_cached_state`]
    SOURCE_CACHED_GRADE_INFER_RUN) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN STRIP_ASSUME_TAC] THEN
  MP_TAC(ISPECL [`F`;`mode:source_mode`;`env:kenv`;`source_cachedIOView r`;`d:num`;
    `tty:kexpr`;`s1:source_cached_state`;`ESort u`;`s2:source_cached_state`]
    SOURCE_CACHED_GRADE_WHNF_RUN) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN STRIP_ASSUME_TAC] THEN
  MP_TAC(ISPECL [`F`;`mode:source_mode`;`env:kenv`;`source_cachedIOView r`;`SUC d`;
    `source_inst1(EFVar d ty)0 body`;`s2:source_cached_state`;`bt:kexpr`;`s3:source_cached_state`]
    SOURCE_CACHED_GRADE_INFER_RUN) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN STRIP_ASSUME_TAC] THEN
  MP_TAC(ISPECL [`F`;`mode:source_mode`;`env:kenv`;`source_cachedIOView r`;`SUC d`;
    `bt:kexpr`;`s3:source_cached_state`;`ESort v`;`s4:source_cached_state`]
    SOURCE_CACHED_GRADE_WHNF_RUN) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN STRIP_ASSUME_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(ISPECL [`\fuel.source_call_infer(source_gradeCalls F mode fuel)env d ty`;
    `\fuel.source_call_whnf(source_gradeCalls F mode fuel)env d tty`;
    `\fuel.source_call_infer(source_gradeCalls F mode fuel)env(SUC d)(source_inst1(EFVar d ty)0 body)`;
    `\fuel.source_call_whnf(source_gradeCalls F mode fuel)env(SUC d)bt`;
    `tty:kexpr`;`ESort u`;`bt:kexpr`;`ESort v`]SOURCE_FUEL_RUNS_FOUR) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;
      MATCH_ACCEPT_TAC SOURCE_GRADE_INFER_FUEL_MONOTONE;
      MATCH_ACCEPT_TAC SOURCE_GRADE_WHNF_FUEL_MONOTONE];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `fuel:num`(STRIP_ASSUME_TAC o REWRITE_RULE[SOURCE_GRADE_CALLS])) THEN
  EXISTS_TAC `fuel:num` THEN ASM_REWRITE_TAC[SOURCE_INFER_ONLY_BODY;SOURCE_INFER_BODY;
    SOURCE_BIND_INR;SOURCE_ENSURE_SORT]);;
let SOURCE_CACHED_FULL_INFERENCE_BODY = prove
 (`!e mode env fe r d st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!cn field.source_indexedFindProj fe cn field=Env_findProj env cn field) /\
   source_frame d e /\ source_cachedInferBody r fe d e st=INR(value,next) ==>
   source_cachedOK mode env next /\ ?fuel.source_inferFullBody(source_pureKnot mode fuel)env d e=INR value`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `source_gradeCalls T mode=source_pureKnot mode` MP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM;SOURCE_GRADE_CALLS];
    STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr"))] THEN
  DISCH_THEN(fun grade -> DISCH_THEN(fun fields ->
    let facts = CONJUNCTS fields in
    let sim = List.nth facts 0 and ok = List.nth facts 1 and lookup = List.nth facts 2
    and proj = List.nth facts 3 and frame = List.nth facts 4 and run = List.nth facts 5 in
    let call th = MATCH_MP th (end_itlist CONJ [sim;ok;frame;run]) in
    let direct th = ACCEPT_TAC(call th) in
    let app () = let th = call SOURCE_CACHED_APPLICATION_FULL_BODY_RUN in
      ACCEPT_TAC(CONJ (CONJUNCT1 th) (CONJUNCT2(CONJUNCT2 th))) in
    let fallback tag =
      let actual = run in
      let leaf th hs =
        let result = MATCH_MP th (end_itlist CONJ hs) in
        let pure = List.nth (List.rev (CONJUNCTS result)) 1 in
        CONJ_TAC THENL
         [ACCEPT_TAC(CONJUNCT1 result);
          EXISTS_TAC `0` THEN ACCEPT_TAC(REWRITE_RULE[ARITH_RULE `1=SUC 0`;SOURCE_KNOT_INFER_SLOT] pure)] in
      let project () =
        let calls = sim in
        let theorem = REWRITE_RULE[grade]
          (ISPECL [`T`;`mode:source_mode`] SOURCE_CACHED_PROJECTION_GRADE_BODY_RUN) in
        let result = MATCH_MP theorem (end_itlist CONJ [calls;ok;proj;frame;actual]) in
        REWRITE_TAC[SOURCE_INFER_FULL_BODY] THEN ACCEPT_TAC result in
      let sort () =
        let pair = REWRITE_RULE[SOURCE_CACHED_INFER_BODY;SOURCE_CACHED_PURE_RUN] actual in
        let returned,state = CONJ_PAIR pair in
        CONJ_TAC THENL
         [REWRITE_TAC[state] THEN ACCEPT_TAC ok;
          EXISTS_TAC `0` THEN REWRITE_TAC[SOURCE_INFER_FULL_BODY;SOURCE_INFER_BODY;returned]] in
      match tag with
      | "EBVar" -> CONTR_TAC(REWRITE_RULE[SOURCE_CACHED_INFER_BODY;SOURCE_CACHED_THROW;
                                          distinctness "sum"] actual)
      | "EFVar" -> leaf SOURCE_CACHED_INFER_FVAR_CORRECT [ok;actual]
      | "ESort" -> sort ()
      | "EConst" -> leaf SOURCE_CACHED_INFER_CONST_CORRECT [ok;lookup;actual]
      | "ELit" -> leaf SOURCE_CACHED_INFER_LITERAL_CORRECT [ok;lookup;actual]
      | "EProj" -> project ()
      | _ -> failwith "unknown inference constructor" in
    match fst(dest_const(fst(strip_comb(rand(concl frame))))) with
    | "EApp" -> app ()
    | "ELam" -> direct SOURCE_CACHED_LAM_ORIGINAL_BODY_RUN
    | "EForall" -> direct SOURCE_CACHED_PI_ORIGINAL_BODY_RUN
    | "ELet" -> direct SOURCE_CACHED_LET_ORIGINAL_BODY_RUN
    | tag -> fallback tag)));;
let SOURCE_CACHED_IO_INFERENCE_BODY = prove
 (`!e mode env fe r d st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!cn field.source_indexedFindProj fe cn field=Env_findProj env cn field) /\
   source_frame d e /\ source_cachedInferIOBody(source_cachedIOView r)fe d e st=INR(value,next) ==>
   source_cachedOK mode env next /\
   ?fuel.source_inferOnlyBody(source_ioView(source_pureKnot mode fuel))env d e=INR value`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `source_gradeCalls F mode=(\fuel.source_ioView(source_pureKnot mode fuel))` MP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM;SOURCE_GRADE_CALLS];
    STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr"))] THEN
  DISCH_THEN(fun grade -> DISCH_THEN(fun fields ->
    let facts = CONJUNCTS fields in
    let sim = List.nth facts 0 and ok = List.nth facts 1 and lookup = List.nth facts 2
    and proj = List.nth facts 3 and frame = List.nth facts 4 and run = List.nth facts 5 in
    let call th = MATCH_MP th (end_itlist CONJ [sim;ok;frame;run]) in
    let direct th = ACCEPT_TAC(call th) in
    let app () = let th = call SOURCE_CACHED_APPLICATION_IO_BODY_RUN in
      ACCEPT_TAC(CONJ (CONJUNCT1 th) (CONJUNCT2(CONJUNCT2 th))) in
    let fallback tag =
      let actual = REWRITE_RULE[SOURCE_CACHED_INFER_IO_BODY] run in
      let leaf th hs =
        let result = MATCH_MP th (end_itlist CONJ hs) in
        let pure = List.nth (List.rev (CONJUNCTS result)) 0 in
        CONJ_TAC THENL
         [ACCEPT_TAC(CONJUNCT1 result);
          EXISTS_TAC `0` THEN ACCEPT_TAC(REWRITE_RULE[ARITH_RULE `1=SUC 0`;SOURCE_KNOT_IO_SLOT] pure)] in
      let project () =
        let calls = MATCH_MP SOURCE_CACHED_CALLS_SIM_IO sim in
        let theorem = REWRITE_RULE[grade]
          (ISPECL [`F`;`mode:source_mode`] SOURCE_CACHED_PROJECTION_GRADE_BODY_RUN) in
        let result = MATCH_MP theorem (end_itlist CONJ [calls;ok;proj;frame;actual]) in
        REWRITE_TAC[SOURCE_INFER_ONLY_BODY] THEN ACCEPT_TAC result in
      let sort () =
        let pair = REWRITE_RULE[SOURCE_CACHED_INFER_BODY;SOURCE_CACHED_PURE_RUN] actual in
        let returned,state = CONJ_PAIR pair in
        CONJ_TAC THENL
         [REWRITE_TAC[state] THEN ACCEPT_TAC ok;
          EXISTS_TAC `0` THEN REWRITE_TAC[SOURCE_INFER_ONLY_BODY;SOURCE_INFER_BODY;returned]] in
      match tag with
      | "EBVar" -> CONTR_TAC(REWRITE_RULE[SOURCE_CACHED_INFER_BODY;SOURCE_CACHED_THROW;
                                          distinctness "sum"] actual)
      | "EFVar" -> leaf SOURCE_CACHED_INFER_FVAR_CORRECT [ok;actual]
      | "ESort" -> sort ()
      | "EConst" -> leaf SOURCE_CACHED_INFER_CONST_CORRECT [ok;lookup;actual]
      | "ELit" -> leaf SOURCE_CACHED_INFER_LITERAL_CORRECT [ok;lookup;actual]
      | "EProj" -> project ()
      | _ -> failwith "unknown inference constructor" in
    match fst(dest_const(fst(strip_comb(rand(concl frame))))) with
    | "EApp" -> app ()
    | "ELam" -> direct SOURCE_CACHED_IO_LAM_BODY_RUN
    | "EForall" -> direct SOURCE_CACHED_IO_PI_BODY_RUN
    | "ELet" -> direct SOURCE_CACHED_IO_LET_BODY_RUN
    | tag -> fallback tag)));;
let SOURCE_CACHED_MEMO_FULL_INFERENCE = prove
 (`!mode env fe r d e st value next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   source_cachedCallsSim mode env r(source_pureKnot mode) /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!cn field.source_indexedFindProj fe cn field=Env_findProj env cn field) /\
   source_cachedOK mode env st /\ source_frame d e /\
   source_cachedMemoUnary SourceMemoInfer(source_cachedInferBody r fe)d e st=INR(value,next) ==>
   source_cachedOK mode env next /\ source_frame d value /\
   ?fuel.source_call_infer(source_pureKnot mode fuel)env d e=INR value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`SourceMemoInfer`;`mode:source_mode`;`env:kenv`;
    `source_cachedInferBody r fe`;`d:num`;`e:kexpr`;`st:source_cached_state`;
    `value:kexpr`;`next:source_cached_state`]SOURCE_CACHED_MEMO_UNARY_FROM_BODY) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_UNARY_PURE;SOURCE_CACHED_UNARY_BODY] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_FULL_INFERENCE_BODY];MESON_TAC[]]);;
let SOURCE_CACHED_MEMO_IO_INFERENCE = prove
 (`!mode env fe r d e st value next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   source_cachedCallsSim mode env r(source_pureKnot mode) /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!cn field.source_indexedFindProj fe cn field=Env_findProj env cn field) /\
   source_cachedOK mode env st /\ source_frame d e /\
   source_cachedMemoUnary SourceMemoIO(source_cachedInferIOBody(source_cachedIOView r)fe)d e st=INR(value,next) ==>
   source_cachedOK mode env next /\ source_frame d value /\
   ?fuel.source_call_inferio(source_pureKnot mode fuel)env d e=INR value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`SourceMemoIO`;`mode:source_mode`;`env:kenv`;
    `source_cachedInferIOBody(source_cachedIOView r)fe`;`d:num`;`e:kexpr`;`st:source_cached_state`;
    `value:kexpr`;`next:source_cached_state`]SOURCE_CACHED_MEMO_UNARY_FROM_BODY) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_UNARY_PURE;SOURCE_CACHED_UNARY_BODY] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_IO_INFERENCE_BODY];MESON_TAC[]]);;
let source_cached_inference_simulation_theorems=[
 "SOURCE_FUEL_RUNS_FIVE",SOURCE_FUEL_RUNS_FIVE;
 "SOURCE_CACHED_LET_BODY_TRACE",SOURCE_CACHED_LET_BODY_TRACE;
 "SOURCE_CACHED_LET_ORIGINAL_BODY_RUN",SOURCE_CACHED_LET_ORIGINAL_BODY_RUN;
 "SOURCE_CACHED_PROJECTION_GRADE_BODY_RUN",SOURCE_CACHED_PROJECTION_GRADE_BODY_RUN;
 "SOURCE_CACHED_IO_LAM_BODY_RUN",SOURCE_CACHED_IO_LAM_BODY_RUN;
 "SOURCE_CACHED_IO_LET_BODY_RUN",SOURCE_CACHED_IO_LET_BODY_RUN;
 "SOURCE_CACHED_IO_PI_BODY_RUN",SOURCE_CACHED_IO_PI_BODY_RUN;
 "SOURCE_CACHED_FULL_INFERENCE_BODY",SOURCE_CACHED_FULL_INFERENCE_BODY;
 "SOURCE_CACHED_IO_INFERENCE_BODY",SOURCE_CACHED_IO_INFERENCE_BODY;
 "SOURCE_CACHED_MEMO_FULL_INFERENCE",SOURCE_CACHED_MEMO_FULL_INFERENCE;
 "SOURCE_CACHED_MEMO_IO_INFERENCE",SOURCE_CACHED_MEMO_IO_INFERENCE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED INFERENCE SIMULATION VERIFIED] %s\n%!" name)source_cached_inference_simulation_theorems;;
