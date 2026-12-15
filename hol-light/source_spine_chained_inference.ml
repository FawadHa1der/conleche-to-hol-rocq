(* Application inference at both grades. The source bulk mirror is an
   intermediate calculation: its successful result is reproduced by
   the original one-application-at-a-time knot at existential fuel. *)
open Con_leche;;
open Source_inference;;
open Source_lambda;;
open Source_declaration_checks;;
open Source_success_refinement;;
open Source_refinement_inference;;
open Source_knot;;
open Source_knot_fuel_monotone;;
open Source_whnf_core;;
open Source_whnf_loop;;
open Source_native;;
open Source_delta;;
open Source_list_inst;;
open Source_bulk_instantiation;;
open Source_cached_bulk_mirrors;;
open Source_cached_bulk_mirror_fuel;;
open Source_fuel_run_composition;;
let SOURCE_GRADE_CALLS = new_definition
 `source_gradeCalls full mode fuel=
   if full then source_pureKnot mode fuel else source_ioView(source_pureKnot mode fuel)`;;
let SOURCE_SPINE_ARGUMENT_CHECK = new_definition
 `source_spineArgumentCheck full r env d a dom=
   if full then source_bind(source_call_infer r env d a)(\ta.
    source_bind(source_defeqArg r env d a ta dom)(\ok.
     source_guard ok SourceInvalid SourceParameterMismatch)) else INR T`;;
let SOURCE_CHAINED_INFER_STEP = new_definition
 `source_chainedInferStep full r env d ty a=
   source_bind(source_call_whnf r env d ty)(\w.
    match w with EForall dom body ->
     source_bind(source_spineArgumentCheck full r env d a dom)(\unused.
      INR(source_inst1 a 0 body))
    | _ -> source_fail SourceInvalid SourceFormerTelescope)`;;
let SOURCE_GRADE_CALLS_REFINES = prove
 (`!full mode small large env. small<=large ==>
   source_callsRefines env(source_gradeCalls full mode small)(source_gradeCalls full mode large)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_GRADE_CALLS] THEN COND_CASES_TAC THEN
  ASM_MESON_TAC[SOURCE_KNOT_FUEL_REFINES;SOURCE_CALLS_REFINES_IO]);;
let SOURCE_GRADE_INFER_FUEL_MONOTONE = prove
 (`!full mode env d e.
   source_fuelMonotone(\fuel.source_call_infer(source_gradeCalls full mode fuel)env d e)`,
  REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN
  MESON_TAC[SOURCE_GRADE_CALLS_REFINES;SOURCE_CALLS_REFINES;SOURCE_RESULT_REFINES]);;
let SOURCE_GRADE_WHNF_FUEL_MONOTONE = prove
 (`!full mode env d e.
   source_fuelMonotone(\fuel.source_call_whnf(source_gradeCalls full mode fuel)env d e)`,
  REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN
  MESON_TAC[SOURCE_GRADE_CALLS_REFINES;SOURCE_CALLS_REFINES;SOURCE_RESULT_REFINES]);;
let SOURCE_SPINE_ARGUMENT_REFINES = prove
 (`!full env left right d a dom. source_callsRefines env left right ==>
   source_resultRefines(source_spineArgumentCheck full left env d a dom)
    (source_spineArgumentCheck full right env d a dom)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_SPINE_ARGUMENT_CHECK] THEN
  source_refinement_tac[SOURCE_DEFEQ_ARG_REFINES]);;
let SOURCE_CHAINED_STEP_REFINES = prove
 (`!full env left right d ty a. source_callsRefines env left right ==>
   source_resultRefines(source_chainedInferStep full left env d ty a)
    (source_chainedInferStep full right env d ty a)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_CHAINED_INFER_STEP] THEN
  source_refinement_tac[SOURCE_SPINE_ARGUMENT_REFINES]);;
let SOURCE_SPINE_ARGUMENT_FUEL_MONOTONE = prove
 (`!full mode env d a dom.
   source_fuelMonotone(\fuel.source_spineArgumentCheck full(source_gradeCalls full mode fuel)env d a dom)`,
  REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN
  MESON_TAC[SOURCE_SPINE_ARGUMENT_REFINES;SOURCE_GRADE_CALLS_REFINES;SOURCE_RESULT_REFINES]);;
let SOURCE_CHAINED_STEP_FUEL_MONOTONE = prove
 (`!full mode env d ty a.
   source_fuelMonotone(\fuel.source_chainedInferStep full(source_gradeCalls full mode fuel)env d ty a)`,
  REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN
  MESON_TAC[SOURCE_CHAINED_STEP_REFINES;SOURCE_GRADE_CALLS_REFINES;SOURCE_RESULT_REFINES]);;
let SOURCE_GRADE_SPINE_FUEL_MONOTONE = prove
 (`!full mode env args d ty acc.
   source_fuelMonotone(\fuel.source_bulkSpine full args(source_gradeCalls full mode fuel)env d ty acc)`,
  REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN
  MESON_TAC[SOURCE_BULK_SPINE_REFINES;SOURCE_GRADE_CALLS_REFINES;SOURCE_RESULT_REFINES]);;
let SOURCE_SPINE_ARGUMENT_UNIT = prove
 (`!full r env d a dom value.
   source_spineArgumentCheck full r env d a dom=INR value ==> value=T`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_SPINE_ARGUMENT_CHECK] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;injectivity "sum"] THEN MESON_TAC[]);;
let SOURCE_GRADE_APPLICATION_BODY = prove
 (`!full mode fuel env d f a.
   source_call_infer(source_gradeCalls full mode(SUC fuel))env d(EApp f a)=
   source_bind(source_call_infer(source_gradeCalls full mode fuel)env d f)(\ty.
    source_chainedInferStep full(source_gradeCalls full mode fuel)env d ty a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_GRADE_CALLS] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[SOURCE_IO_VIEW_INFER;SOURCE_KNOT_INFER_SLOT;SOURCE_KNOT_IO_SLOT;
   SOURCE_INFER_FULL_BODY;SOURCE_INFER_ONLY_BODY;SOURCE_INFER_BODY;
   SOURCE_CHAINED_INFER_STEP;SOURCE_SPINE_ARGUMENT_CHECK]);;
let SOURCE_WHNF_PI_AT_TWO = prove
 (`!full mode env d dom body.
   source_call_whnf(source_gradeCalls full mode 2)env d(EForall dom body)=INR(EForall dom body)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `?n.source_whnfLoopFuel=SUC n` (X_CHOOSE_TAC `n:num`) THENL
   [REWRITE_TAC[SOURCE_WHNF_LOOP_FUEL] THEN EXISTS_TAC `2 EXP 62-1` THEN CONV_TAC NUM_REDUCE_CONV;ALL_TAC] THEN
  REWRITE_TAC[SOURCE_GRADE_CALLS] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[SOURCE_IO_VIEW;SOURCE_CALL_WHNF;ARITH_RULE `2=SUC(SUC 0)`;
   SOURCE_KNOT_WHNF_SLOT;SOURCE_WHNF_BODY;SOURCE_WHNF_LOOP;SOURCE_WHNF_STEP;
   SOURCE_KNOT_CORE_SLOT;SOURCE_WHNF_CORE_BODY;SOURCE_BIND_INR;
   SOURCE_REDUCE_NAT;SOURCE_UNFOLD_DEFINITION;SOURCE_UNFOLD_HEAD;getAppFn]);;
let SOURCE_CHAINED_STEP_FROM_PARTS = prove
 (`!full mode env d ty a dom body.
   source_fuelRuns(\fuel.source_call_whnf(source_gradeCalls full mode fuel)env d ty)(EForall dom body) /\
   source_fuelRuns(\fuel.source_spineArgumentCheck full(source_gradeCalls full mode fuel)env d a dom)T ==>
   source_fuelRuns(\fuel.source_chainedInferStep full(source_gradeCalls full mode fuel)env d ty a)
    (source_inst1 a 0 body)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\fuel.source_call_whnf(source_gradeCalls full mode fuel)env d ty`;
    `\fuel.source_spineArgumentCheck full(source_gradeCalls full mode fuel)env d a dom`;
    `EForall dom body`;`T`]SOURCE_FUEL_RUNS_COMMON) THEN
  ASM_REWRITE_TAC[SOURCE_GRADE_WHNF_FUEL_MONOTONE;SOURCE_SPINE_ARGUMENT_FUEL_MONOTONE] THEN
  DISCH_THEN(X_CHOOSE_THEN `fuel:num` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `fuel:num` THEN
  ASM_REWRITE_TAC[SOURCE_CHAINED_INFER_STEP;SOURCE_BIND_INR]);;
let SOURCE_CHAINED_APPLICATION_RUN = prove
 (`!full mode env d f a ty value.
   source_fuelRuns(\fuel.source_call_infer(source_gradeCalls full mode fuel)env d f)ty /\
   source_fuelRuns(\fuel.source_chainedInferStep full(source_gradeCalls full mode fuel)env d ty a)value ==>
   source_fuelRuns(\fuel.source_call_infer(source_gradeCalls full mode fuel)env d(EApp f a))value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\fuel.source_call_infer(source_gradeCalls full mode fuel)env d f`;
    `\fuel.source_chainedInferStep full(source_gradeCalls full mode fuel)env d ty a`;
    `ty:kexpr`;`value:kexpr`]SOURCE_FUEL_RUNS_COMMON) THEN
  ASM_REWRITE_TAC[SOURCE_GRADE_INFER_FUEL_MONOTONE;SOURCE_CHAINED_STEP_FUEL_MONOTONE] THEN
  DISCH_THEN(X_CHOOSE_THEN `fuel:num` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `SUC fuel` THEN
  ASM_REWRITE_TAC[SOURCE_GRADE_APPLICATION_BODY;SOURCE_BIND_INR]);;
let SOURCE_BULK_SPINE_UNCONS = prove
 (`!full mode env fuel d ty acc a rest value.
   source_bulkSpine full(CONS a rest)(source_gradeCalls full mode fuel)env d ty acc=INR value ==>
   ?nextTy nextAcc middle.
    source_fuelRuns(\f.source_chainedInferStep full(source_gradeCalls full mode f)env d
      (source_instantiateList acc ty 0)a)middle /\
    middle=source_instantiateList nextAcc nextTy 0 /\
    source_bulkSpine full rest(source_gradeCalls full mode fuel)env d nextTy nextAcc=INR value`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ty:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_BULK_SPINE;GSYM SOURCE_SPINE_ARGUMENT_CHECK;SOURCE_BIND_SUCCESS] THEN
  REPEAT STRIP_TAC THEN
  TRY((fun ((asl,w)as g)->
   let pred t=try let f,args=strip_comb t in fst(dest_const f)="_MATCH" && length args=2 with _->false in
   let th=find(fun th->can(find_term pred)(concl th))(map snd asl) in
   let scrutinee=hd(snd(strip_comb(find_term pred(concl th)))) in
   STRUCT_CASES_THEN SUBST_ALL_TAC (ISPEC scrutinee(cases "kexpr"))g) THEN
   RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_FAIL;distinctness "sum";SOURCE_BIND_SUCCESS]) THEN
   REPEAT(FIRST_X_ASSUM(CHOOSE_THEN STRIP_ASSUME_TAC))) THEN
  TRY(FIRST_ASSUM CONTR_TAC) THEN
  (fun ((asl,w)as g)->
   let rest th=let head,args=strip_comb(lhs(concl th)) in
     if fst(dest_const head)="source_bulkSpine" && length args=7
     then List.nth args 5,List.nth args 6 else failwith "spine tail" in
   let ty,vs=tryfind rest (map snd asl) in
   MAP_EVERY EXISTS_TAC [ty;vs;list_mk_comb(`source_instantiateList`,[vs;ty;`0`])]g) THEN
  ASM_REWRITE_TAC[SOURCE_INSTANTIATE_LIST_PI;SOURCE_INSTANTIATE_LIST_SINGLE;
    SOURCE_INSTANTIATE_LIST_CONS] THEN
  MATCH_MP_TAC SOURCE_CHAINED_STEP_FROM_PARTS THEN
  FIRST_ASSUM(fun th ->
    let unit = MATCH_MP SOURCE_SPINE_ARGUMENT_UNIT th in
    EXISTS_TAC (rand(lhs(concl th))) THEN
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN CONJ_TAC THENL
      [FIRST[EXISTS_TAC `fuel:num` THEN FIRST_ASSUM ACCEPT_TAC;
             EXISTS_TAC `2` THEN MATCH_ACCEPT_TAC SOURCE_WHNF_PI_AT_TWO];
       EXISTS_TAC `fuel:num` THEN ACCEPT_TAC (REWRITE_RULE[unit]th)]));;
let SOURCE_BULK_SPINE_ORIGINAL_CHAINED_RUN = prove
 (`!args full mode env d f ty acc value.
   source_fuelRuns(\fuel.source_call_infer(source_gradeCalls full mode fuel)env d f)
    (source_instantiateList acc ty 0) /\
   source_fuelRuns(\fuel.source_bulkSpine full args(source_gradeCalls full mode fuel)env d ty acc)value ==>
   source_fuelRuns(\fuel.source_call_infer(source_gradeCalls full mode fuel)env d(mkAppN f args))value`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[mkAppN;SOURCE_BULK_SPINE;SOURCE_FUEL_RUNS;injectivity "sum"] THEN MESON_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[mkAppN] THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[SOURCE_FUEL_RUNS]) THEN
    DISCH_THEN(X_CHOOSE_THEN `fuel:num`
      (MP_TAC o MATCH_MP SOURCE_BULK_SPINE_UNCONS)) THEN
    DISCH_THEN(X_CHOOSE_THEN `nextTy:kexpr`
      (X_CHOOSE_THEN `nextAcc:kexpr list`
        (X_CHOOSE_THEN `middle:kexpr`
          (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))))) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`nextTy:kexpr`;`nextAcc:kexpr list`] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_CHAINED_APPLICATION_RUN THEN
      EXISTS_TAC `source_instantiateList acc ty 0` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `fuel:num` THEN
      FIRST_ASSUM ACCEPT_TAC]]);;
let source_spine_chained_inference_theorems=[
 "SOURCE_GRADE_CALLS_REFINES",SOURCE_GRADE_CALLS_REFINES;
 "SOURCE_GRADE_INFER_FUEL_MONOTONE",SOURCE_GRADE_INFER_FUEL_MONOTONE;
 "SOURCE_GRADE_WHNF_FUEL_MONOTONE",SOURCE_GRADE_WHNF_FUEL_MONOTONE;
 "SOURCE_SPINE_ARGUMENT_REFINES",SOURCE_SPINE_ARGUMENT_REFINES;
 "SOURCE_CHAINED_STEP_REFINES",SOURCE_CHAINED_STEP_REFINES;
 "SOURCE_SPINE_ARGUMENT_FUEL_MONOTONE",SOURCE_SPINE_ARGUMENT_FUEL_MONOTONE;
 "SOURCE_CHAINED_STEP_FUEL_MONOTONE",SOURCE_CHAINED_STEP_FUEL_MONOTONE;
 "SOURCE_GRADE_SPINE_FUEL_MONOTONE",SOURCE_GRADE_SPINE_FUEL_MONOTONE;
 "SOURCE_SPINE_ARGUMENT_UNIT",SOURCE_SPINE_ARGUMENT_UNIT;
 "SOURCE_GRADE_APPLICATION_BODY",SOURCE_GRADE_APPLICATION_BODY;
 "SOURCE_WHNF_PI_AT_TWO",SOURCE_WHNF_PI_AT_TWO;
 "SOURCE_CHAINED_STEP_FROM_PARTS",SOURCE_CHAINED_STEP_FROM_PARTS;
 "SOURCE_CHAINED_APPLICATION_RUN",SOURCE_CHAINED_APPLICATION_RUN;
 "SOURCE_BULK_SPINE_UNCONS",SOURCE_BULK_SPINE_UNCONS;
 "SOURCE_BULK_SPINE_ORIGINAL_CHAINED_RUN",SOURCE_BULK_SPINE_ORIGINAL_CHAINED_RUN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SPINE CHAINED INFERENCE VERIFIED] %s\n%!" name)source_spine_chained_inference_theorems;;
