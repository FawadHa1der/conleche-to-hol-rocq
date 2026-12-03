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
  REWRITE_TAC[SOURCE_CACHED_INFER_BODY;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_REQUIRE_RUN;
   SOURCE_CACHED_INST_ONE;SOURCE_CACHED_PURE_RUN] THEN MESON_TAC[]);;
let SOURCE_CACHED_LET_ORIGINAL_BODY_RUN = prove
 (`!mode env fe r d ty v body st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d(ELet ty v body) /\ source_cachedInferBody r fe d(ELet ty v body)st=INR(value,next) ==>
   source_cachedOK mode env next /\
   ?fuel.source_inferFullBody(source_pureKnot mode fuel)env d(ELet ty v body)=INR value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_LET_BODY_TRACE;SOURCE_FRAME_LET_PARTS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame d(source_inst1 v 0 body)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_INSTANTIATE];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s1 /\ source_frame d tty /\
    source_fuelRuns(\fuel.source_call_infer(source_pureKnot mode fuel)env d ty)tty`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_INFER_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s2 /\
    source_fuelRuns(\fuel.source_ensureSort(source_pureKnot mode fuel)env d tty)u`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_SORT_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s3 /\ source_frame d tv /\
    source_fuelRuns(\fuel.source_call_infer(source_pureKnot mode fuel)env d v)tv`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_INFER_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s4 /\
    source_fuelRuns(\fuel.source_call_defeq(source_pureKnot mode fuel)env d tv ty)T`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_CALLS_SIM;SOURCE_CACHED_RESULT_SIM];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
    source_fuelRuns(\fuel.source_call_infer(source_pureKnot mode fuel)env d(source_inst1 v 0 body))value`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_INFER_RUN_LOCAL];ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\fuel.source_call_infer(source_pureKnot mode fuel)env d ty`;
    `\fuel.source_ensureSort(source_pureKnot mode fuel)env d tty`;
    `\fuel.source_call_infer(source_pureKnot mode fuel)env d v`;
    `\fuel.source_call_defeq(source_pureKnot mode fuel)env d tv ty`;
    `\fuel.source_call_infer(source_pureKnot mode fuel)env d(source_inst1 v 0 body)`;
    `tty:kexpr`;`u:klevel`;`tv:kexpr`;`T`;`value:kexpr`]SOURCE_FUEL_RUNS_FIVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE;
      SOURCE_KNOT_SORT_FAMILY_MONOTONE;SOURCE_KNOT_BINARY_FAMILY_MONOTONE];
    DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `fuel:num` THEN
    ASM_REWRITE_TAC[SOURCE_INFER_FULL_BODY;SOURCE_INFER_BODY;SOURCE_BIND_INR;SOURCE_GUARD]]);;
let SOURCE_CACHED_PROJECTION_GRADE_BODY_RUN = prove
 (`!full mode env fe r d sn i pe st value next.
   source_cachedCallsSim mode env r(source_gradeCalls full mode) /\ source_cachedOK mode env st /\
   (!cn field.source_indexedFindProj fe cn field=Env_findProj env cn field) /\
   source_frame d(EProj sn i pe) /\ source_cachedInferBody r fe d(EProj sn i pe)st=INR(value,next) ==>
   source_cachedOK mode env next /\
   ?fuel.source_inferBody full(source_gradeCalls full mode fuel)env d(EProj sn i pe)=INR value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_INFER_BODY;SOURCE_CACHED_BIND_RUN;SOURCE_FRAME_PROJ] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `?tpe te s1 s2.
    source_cachedCallInfer r d pe st=INR(tpe,s1) /\
    source_cachedCallWhnf r d tpe s1=INR(te,s2) /\
    source_cachedInferProjection fe sn i pe te s2=INR(value,next)`
    (X_CHOOSE_THEN `tpe:kexpr`(X_CHOOSE_THEN `te:kexpr`
     (X_CHOOSE_THEN `s1:source_cached_state`(X_CHOOSE_THEN `s2:source_cached_state` STRIP_ASSUME_TAC)))) THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s1 /\ source_frame d tpe /\
    source_fuelRuns(\fuel.source_call_infer(source_gradeCalls full mode fuel)env d pe)tpe`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_GRADE_INFER_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s2 /\
    source_fuelRuns(\fuel.source_call_whnf(source_gradeCalls full mode fuel)env d tpe)te`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_GRADE_WHNF_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\ source_inferProjection env sn i pe te=INR value`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_PROJECTION_CORRECT];ALL_TAC] THEN
  MP_TAC(ISPECL [`\fuel.source_call_infer(source_gradeCalls full mode fuel)env d pe`;
    `\fuel.source_call_whnf(source_gradeCalls full mode fuel)env d tpe`;`tpe:kexpr`;`te:kexpr`]
    SOURCE_FUEL_RUNS_COMMON) THEN
  ASM_REWRITE_TAC[SOURCE_GRADE_INFER_FUEL_MONOTONE;SOURCE_GRADE_WHNF_FUEL_MONOTONE] THEN
  DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `fuel:num` THEN
  ASM_REWRITE_TAC[SOURCE_INFER_BODY;SOURCE_BIND_INR]);;
let SOURCE_CACHED_IO_LAM_BODY_RUN = prove
 (`!mode env fe r d ty body st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d(ELam ty body) /\
   source_cachedInferIOBody(source_cachedIOView r)fe d(ELam ty body)st=INR(value,next) ==>
   source_cachedOK mode env next /\
   ?fuel.source_inferOnlyBody(source_ioView(source_pureKnot mode fuel))env d(ELam ty body)=INR value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_INFER_IO_BODY;SOURCE_CACHED_BIND_RUN;
    SOURCE_CACHED_INST_ONE;SOURCE_CACHED_ABSTRACT_ONE;SOURCE_CACHED_PURE_RUN;SOURCE_FRAME_LAM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame(SUC d)(source_inst1(EFVar d ty)0 body)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_OPEN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedCallsSim mode env(source_cachedIOView r)(source_gradeCalls F mode)` ASSUME_TAC THENL
   [SUBGOAL_THEN `source_gradeCalls F mode=(\fuel.source_ioView(source_pureKnot mode fuel))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM;SOURCE_GRADE_CALLS];ASM_MESON_TAC[SOURCE_CACHED_CALLS_SIM_IO]];ALL_TAC] THEN
  SUBGOAL_THEN `?bt.source_cachedCallInfer(source_cachedIOView r)(SUC d)(source_inst1(EFVar d ty)0 body)st=INR(bt,next) /\
    value=EForall ty(source_abstract1 d 0 bt)` (X_CHOOSE_THEN `bt:kexpr` STRIP_ASSUME_TAC) THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
    source_fuelRuns(\fuel.source_call_infer(source_gradeCalls F mode fuel)env(SUC d)
      (source_inst1(EFVar d ty)0 body))bt` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_GRADE_INFER_RUN];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_FUEL_RUNS;SOURCE_GRADE_CALLS;SOURCE_INFER_ONLY_BODY;SOURCE_INFER_BODY;SOURCE_BIND_INR]);;
let SOURCE_CACHED_IO_LET_BODY_RUN = prove
 (`!mode env fe r d ty v body st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d(ELet ty v body) /\
   source_cachedInferIOBody(source_cachedIOView r)fe d(ELet ty v body)st=INR(value,next) ==>
   source_cachedOK mode env next /\
   ?fuel.source_inferOnlyBody(source_ioView(source_pureKnot mode fuel))env d(ELet ty v body)=INR value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_IO_LET_RUN;SOURCE_FRAME_LET_PARTS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame d(source_inst1 v 0 body)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_INSTANTIATE];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedCallsSim mode env(source_cachedIOView r)(source_gradeCalls F mode)` ASSUME_TAC THENL
   [SUBGOAL_THEN `source_gradeCalls F mode=(\fuel.source_ioView(source_pureKnot mode fuel))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM;SOURCE_GRADE_CALLS];ASM_MESON_TAC[SOURCE_CACHED_CALLS_SIM_IO]];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
    source_fuelRuns(\fuel.source_call_infer(source_gradeCalls F mode fuel)env d(source_inst1 v 0 body))value`
    STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_GRADE_INFER_RUN;SOURCE_CACHED_IO_VIEW_FIELDS];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_FUEL_RUNS;SOURCE_GRADE_CALLS;SOURCE_INFER_ONLY_BODY;SOURCE_INFER_BODY;SOURCE_BIND_INR]);;
let SOURCE_CACHED_IO_PI_BODY_RUN = prove
 (`!mode env fe r d ty body st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d(EForall ty body) /\
   source_cachedInferIOBody(source_cachedIOView r)fe d(EForall ty body)st=INR(value,next) ==>
   source_cachedOK mode env next /\
   ?fuel.source_inferOnlyBody(source_ioView(source_pureKnot mode fuel))env d(EForall ty body)=INR value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_cachedCallsSim mode env(source_cachedIOView r)(source_gradeCalls F mode)` ASSUME_TAC THENL
   [SUBGOAL_THEN `source_gradeCalls F mode=(\fuel.source_ioView(source_pureKnot mode fuel))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM;SOURCE_GRADE_CALLS];ASM_MESON_TAC[SOURCE_CACHED_CALLS_SIM_IO]];ALL_TAC] THEN
  SUBGOAL_THEN `?tty u bt v s1 s2 s3.
    source_cachedCallInfer(source_cachedIOView r)d ty st=INR(tty,s1) /\
    source_cachedCallWhnf(source_cachedIOView r)d tty s1=INR(ESort u,s2) /\
    source_cachedCallInfer(source_cachedIOView r)(SUC d)(source_inst1(EFVar d ty)0 body)s2=INR(bt,s3) /\
    source_cachedCallWhnf(source_cachedIOView r)(SUC d)bt s3=INR(ESort v,next) /\ value=ESort(LIMax u v)`
    (X_CHOOSE_THEN `tty:kexpr`(X_CHOOSE_THEN `u:klevel`(X_CHOOSE_THEN `bt:kexpr`
     (X_CHOOSE_THEN `v:klevel`(X_CHOOSE_THEN `s1:source_cached_state`
      (X_CHOOSE_THEN `s2:source_cached_state`(X_CHOOSE_THEN `s3:source_cached_state` STRIP_ASSUME_TAC))))))) THENL
   [FIRST_X_ASSUM(MP_TAC o check(fun th->can(find_term(fun t->try fst(dest_const(fst(strip_comb t)))="source_cachedInferIOBody" with _->false))(concl th))) THEN
    REWRITE_TAC[SOURCE_CACHED_INFER_IO_BODY;SOURCE_CACHED_BIND_RUN;
      SOURCE_CACHED_INST_ONE;SOURCE_CACHED_PURE_RUN;SOURCE_CACHED_ENSURE_SORT_RUN] THEN
    REPEAT STRIP_TAC THEN source_cached_bulk_step_match_tac THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_THROW;distinctness "sum"]) THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d ty /\ source_frame(SUC d)(source_inst1(EFVar d ty)0 body)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_FRAME_PI_PARTS;SOURCE_FRAME_OPEN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s1 /\ source_frame d tty /\
    source_fuelRuns(\fuel.source_call_infer(source_gradeCalls F mode fuel)env d ty)tty`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_GRADE_INFER_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s2 /\
    source_fuelRuns(\fuel.source_call_whnf(source_gradeCalls F mode fuel)env d tty)(ESort u)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_GRADE_WHNF_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s3 /\ source_frame(SUC d)bt /\
    source_fuelRuns(\fuel.source_call_infer(source_gradeCalls F mode fuel)env(SUC d)(source_inst1(EFVar d ty)0 body))bt`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_GRADE_INFER_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
    source_fuelRuns(\fuel.source_call_whnf(source_gradeCalls F mode fuel)env(SUC d)bt)(ESort v)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_GRADE_WHNF_RUN];ALL_TAC] THEN
  MP_TAC(ISPECL [`\fuel.source_call_infer(source_gradeCalls F mode fuel)env d ty`;
    `\fuel.source_call_whnf(source_gradeCalls F mode fuel)env d tty`;
    `\fuel.source_call_infer(source_gradeCalls F mode fuel)env(SUC d)(source_inst1(EFVar d ty)0 body)`;
    `\fuel.source_call_whnf(source_gradeCalls F mode fuel)env(SUC d)bt`;
    `tty:kexpr`;`ESort u`;`bt:kexpr`;`ESort v`]SOURCE_FUEL_RUNS_FOUR) THEN
  ASM_REWRITE_TAC[SOURCE_GRADE_INFER_FUEL_MONOTONE;SOURCE_GRADE_WHNF_FUEL_MONOTONE] THEN
  DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `fuel:num` THEN
  ASM_MESON_TAC[SOURCE_GRADE_CALLS;SOURCE_INFER_ONLY_BODY;SOURCE_INFER_BODY;SOURCE_ENSURE_SORT;SOURCE_BIND_INR]);;
let SOURCE_CACHED_FULL_INFERENCE_BODY = prove
 (`!e mode env fe r d st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!cn field.source_indexedFindProj fe cn field=Env_findProj env cn field) /\
   source_frame d e /\ source_cachedInferBody r fe d e st=INR(value,next) ==>
   source_cachedOK mode env next /\ ?fuel.source_inferFullBody(source_pureKnot mode fuel)env d e=INR value`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_gradeCalls T mode=source_pureKnot mode` ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM;SOURCE_GRADE_CALLS];ALL_TAC] THEN
  TRY(ASM_MESON_TAC[SOURCE_CACHED_APPLICATION_FULL_BODY_RUN;SOURCE_CACHED_LAM_ORIGINAL_BODY_RUN;
    SOURCE_CACHED_PI_ORIGINAL_BODY_RUN;SOURCE_CACHED_LET_ORIGINAL_BODY_RUN]) THEN
  TRY(ASM_MESON_TAC[SOURCE_CACHED_PROJECTION_GRADE_BODY_RUN;SOURCE_GRADE_CALLS;SOURCE_INFER_FULL_BODY]) THEN
  TRY(ASM_MESON_TAC[SOURCE_CACHED_INFER_CONST_CORRECT;SOURCE_CACHED_INFER_FVAR_CORRECT;
    SOURCE_CACHED_INFER_LITERAL_CORRECT;SOURCE_KNOT_INFER_SLOT;ARITH_RULE `1=SUC 0`;SOURCE_INFER_FULL_BODY]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_INFER_BODY;SOURCE_CACHED_THROW;SOURCE_CACHED_PURE;
    distinctness "sum";injectivity "sum";PAIR_EQ]) THEN
  ASM_REWRITE_TAC[SOURCE_INFER_FULL_BODY;SOURCE_INFER_BODY] THEN ASM_MESON_TAC[]);;
let SOURCE_CACHED_IO_INFERENCE_BODY = prove
 (`!e mode env fe r d st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!cn field.source_indexedFindProj fe cn field=Env_findProj env cn field) /\
   source_frame d e /\ source_cachedInferIOBody(source_cachedIOView r)fe d e st=INR(value,next) ==>
   source_cachedOK mode env next /\
   ?fuel.source_inferOnlyBody(source_ioView(source_pureKnot mode fuel))env d e=INR value`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_gradeCalls F mode=(\fuel.source_ioView(source_pureKnot mode fuel))` ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM;SOURCE_GRADE_CALLS];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedCallsSim mode env(source_cachedIOView r)(source_gradeCalls F mode)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CACHED_CALLS_SIM_IO];ALL_TAC] THEN
  TRY(ASM_MESON_TAC[SOURCE_CACHED_APPLICATION_IO_BODY_RUN;SOURCE_CACHED_IO_LAM_BODY_RUN;
    SOURCE_CACHED_IO_PI_BODY_RUN;SOURCE_CACHED_IO_LET_BODY_RUN]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_INFER_IO_BODY]) THEN
  TRY(ASM_MESON_TAC[SOURCE_CACHED_PROJECTION_GRADE_BODY_RUN;SOURCE_CACHED_CALLS_SIM_IO;
    SOURCE_GRADE_CALLS;SOURCE_INFER_ONLY_BODY]) THEN
  TRY(ASM_MESON_TAC[SOURCE_CACHED_INFER_CONST_CORRECT;SOURCE_CACHED_INFER_FVAR_CORRECT;
    SOURCE_CACHED_INFER_LITERAL_CORRECT;SOURCE_KNOT_IO_SLOT;ARITH_RULE `1=SUC 0`;SOURCE_INFER_ONLY_BODY]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_INFER_BODY;SOURCE_CACHED_THROW;SOURCE_CACHED_PURE;
    distinctness "sum";injectivity "sum";PAIR_EQ]) THEN
  ASM_REWRITE_TAC[SOURCE_INFER_ONLY_BODY;SOURCE_INFER_BODY] THEN ASM_MESON_TAC[]);;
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
