(* Eliminate the pure binder-loop mirrors in favor of actual chained
   inference. The theorem quantifies over every peel count and actual
   accumulator; it neither bounds the required knot fuel nor assumes
   a successful result of the original checker. *)
open Con_leche;;
open Source_inference;;
open Source_lambda;;
open Source_syntax;;
open Source_list_inst;;
open Source_bulk_instantiation;;
open Source_abstract_range;;
open Source_cached_bulk_mirrors;;
open Source_cached_bulk_step_joins;;
open Source_cached_memo_lanes;;
open Source_fuel_run_composition;;
open Source_knot;;
open Source_whnf_loop;;
open Source_whnf_core;;
open Source_native;;
open Source_delta;;
let SOURCE_FUEL_RUNS_FOUR = prove
 (`!p:num->source_error+A. !q:num->source_error+B.
   !r:num->source_error+C. !s:num->source_error+D. !a b c d.
   source_fuelMonotone p /\ source_fuelMonotone q /\ source_fuelMonotone r /\ source_fuelMonotone s /\
   source_fuelRuns p a /\ source_fuelRuns q b /\ source_fuelRuns r c /\ source_fuelRuns s d ==>
   ?fuel.p fuel=INR a /\ q fuel=INR b /\ r fuel=INR c /\ s fuel=INR d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FUEL_RUNS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?f1.(p:num->source_error+A)f1=INR a` (X_CHOOSE_TAC `f1:num`) THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `?f2.(q:num->source_error+B)f2=INR b` (X_CHOOSE_TAC `f2:num`) THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `?f3.(r:num->source_error+C)f3=INR c` (X_CHOOSE_TAC `f3:num`) THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `?f4.(s:num->source_error+D)f4=INR d` (X_CHOOSE_TAC `f4:num`) THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  EXISTS_TAC `f1+f2+f3+f4:num` THEN
  ASM_MESON_TAC[SOURCE_FUEL_MONOTONE;ARITH_RULE `f1<=f1+f2+f3+f4`;
   ARITH_RULE `f2<=f1+f2+f3+f4`;ARITH_RULE `f3<=f1+f2+f3+f4`;ARITH_RULE `f4<=f1+f2+f3+f4`]);;
let SOURCE_LAMS_REBUILD_CHAINED_STEP = prove
 (`!stack d k ty bt.
   source_bulkLamsRebuild(CONS ty stack)d(SUC k-1)(source_abstractRange d(SUC k)0 bt)=
   source_bulkLamsRebuild stack d(k-1)
    (source_abstractRange d k 0(EForall ty(source_abstract1(d+k)0 bt)))`,
  REWRITE_TAC[SUC_SUB1;SOURCE_BULK_LAMS_REBUILD;SOURCE_ABSTRACT_RANGE;SOURCE_ABSTRACT_RANGE_SUCCESSOR]);;
let SOURCE_KNOT_LAM_CHAINED_RUN = prove
 (`!mode env d ty body tty u bt.
   source_fuelRuns(\fuel.source_call_infer(source_pureKnot mode fuel)env d ty)tty /\
   source_fuelRuns(\fuel.source_call_whnf(source_pureKnot mode fuel)env d tty)(ESort u) /\
   source_fuelRuns(\fuel.source_call_infer(source_pureKnot mode fuel)env(SUC d)
    (source_inst1(EFVar d ty)0 body))bt ==>
   source_fuelRuns(\fuel.source_call_infer(source_pureKnot mode fuel)env d(ELam ty body))
    (EForall ty(source_abstract1 d 0 bt))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\fuel.source_call_infer(source_pureKnot mode fuel)env d ty`;
    `\fuel.source_call_whnf(source_pureKnot mode fuel)env d tty`;
    `\fuel.source_call_infer(source_pureKnot mode fuel)env(SUC d)(source_inst1(EFVar d ty)0 body)`;
    `tty:kexpr`;`ESort u`;`bt:kexpr`]SOURCE_FUEL_RUNS_THREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL[`SourceMemoInfer`;`mode:source_mode`;`env:kenv`;`d:num`;`ty:kexpr`]SOURCE_KNOT_UNARY_FAMILY_MONOTONE) THEN
    MP_TAC(SPECL[`SourceMemoWhnf`;`mode:source_mode`;`env:kenv`;`d:num`;`tty:kexpr`]SOURCE_KNOT_UNARY_FAMILY_MONOTONE) THEN
    MP_TAC(SPECL[`SourceMemoInfer`;`mode:source_mode`;`env:kenv`;`SUC d`;`source_inst1(EFVar d ty)0 body`]
      SOURCE_KNOT_UNARY_FAMILY_MONOTONE) THEN REWRITE_TAC[SOURCE_CACHED_UNARY_PURE] THEN MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `fuel:num` (STRIP_ASSUME_TAC o REWRITE_RULE[])) THEN
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `SUC fuel` THEN
    ASM_REWRITE_TAC[SOURCE_KNOT_INFER_SLOT;SOURCE_INFER_FULL_BODY;SOURCE_INFER_BODY;
      SOURCE_ENSURE_SORT;SOURCE_BIND_INR]]);;
let SOURCE_KNOT_PI_CHAINED_RUN = prove
 (`!mode env d ty body tty u bt v.
   source_fuelRuns(\fuel.source_call_infer(source_pureKnot mode fuel)env d ty)tty /\
   source_fuelRuns(\fuel.source_call_whnf(source_pureKnot mode fuel)env d tty)(ESort u) /\
   source_fuelRuns(\fuel.source_call_infer(source_pureKnot mode fuel)env(SUC d)
    (source_inst1(EFVar d ty)0 body))bt /\
   source_fuelRuns(\fuel.source_call_whnf(source_pureKnot mode fuel)env(SUC d)bt)(ESort v) ==>
   source_fuelRuns(\fuel.source_call_infer(source_pureKnot mode fuel)env d(EForall ty body))
    (ESort(LIMax u v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\fuel.source_call_infer(source_pureKnot mode fuel)env d ty`;
    `\fuel.source_call_whnf(source_pureKnot mode fuel)env d tty`;
    `\fuel.source_call_infer(source_pureKnot mode fuel)env(SUC d)(source_inst1(EFVar d ty)0 body)`;
    `\fuel.source_call_whnf(source_pureKnot mode fuel)env(SUC d)bt`;
    `tty:kexpr`;`ESort u`;`bt:kexpr`;`ESort v`]SOURCE_FUEL_RUNS_FOUR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL[`SourceMemoInfer`;`mode:source_mode`;`env:kenv`;`d:num`;`ty:kexpr`]SOURCE_KNOT_UNARY_FAMILY_MONOTONE) THEN
    MP_TAC(SPECL[`SourceMemoWhnf`;`mode:source_mode`;`env:kenv`;`d:num`;`tty:kexpr`]SOURCE_KNOT_UNARY_FAMILY_MONOTONE) THEN
    MP_TAC(SPECL[`SourceMemoInfer`;`mode:source_mode`;`env:kenv`;`SUC d`;`source_inst1(EFVar d ty)0 body`]
      SOURCE_KNOT_UNARY_FAMILY_MONOTONE) THEN
    MP_TAC(SPECL[`SourceMemoWhnf`;`mode:source_mode`;`env:kenv`;`SUC d`;`bt:kexpr`]SOURCE_KNOT_UNARY_FAMILY_MONOTONE) THEN
    REWRITE_TAC[SOURCE_CACHED_UNARY_PURE] THEN MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `fuel:num` (STRIP_ASSUME_TAC o REWRITE_RULE[])) THEN
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `SUC fuel` THEN
    ASM_REWRITE_TAC[SOURCE_KNOT_INFER_SLOT;SOURCE_INFER_FULL_BODY;SOURCE_INFER_BODY;
      SOURCE_ENSURE_SORT;SOURCE_BIND_INR]]);;
let SOURCE_WHNF_SORT_AT_TWO = prove
 (`!mode env d u. source_call_whnf(source_pureKnot mode 2)env d(ESort u)=INR(ESort u)`,
  REPEAT GEN_TAC THEN SUBGOAL_THEN `?n.source_whnfLoopFuel=SUC n` (X_CHOOSE_TAC `n:num`) THENL
   [REWRITE_TAC[SOURCE_WHNF_LOOP_FUEL] THEN EXISTS_TAC `2 EXP 62-1` THEN CONV_TAC NUM_REDUCE_CONV;ALL_TAC] THEN
  ASM_REWRITE_TAC[ARITH_RULE `2=SUC(SUC 0)`;SOURCE_KNOT_WHNF_SLOT;SOURCE_WHNF_BODY;
   SOURCE_WHNF_LOOP;SOURCE_WHNF_STEP;SOURCE_KNOT_CORE_SLOT;SOURCE_WHNF_CORE_BODY;
   SOURCE_BIND_INR;SOURCE_REDUCE_NAT;SOURCE_UNFOLD_DEFINITION;SOURCE_UNFOLD_HEAD;getAppFn]);;
let SOURCE_BULK_LAMS_ORIGINAL_LEAF_RUN = prove
 (`!peel mode env fuel d t k fvs stack value.
   source_bulkLamsLoop peel(source_pureKnot mode fuel)env d t k fvs stack=INR value ==>
   ?bt.source_fuelRuns(\f.source_call_infer(source_pureKnot mode f)env(d+k)
     (source_instantiateList fvs t 0))bt /\
    value=source_bulkLamsRebuild stack d(k-1)(source_abstractRange d k 0 bt)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_BULK_LAMS_LOOP;SOURCE_BULK_LAMS_LEAF_RUN;SOURCE_FUEL_RUNS] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `t:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_BULK_LAMS_LOOP;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS] THEN
  REPEAT STRIP_TAC THEN
  (fun g -> if can source_cached_bulk_step_match_tac g then
   (source_cached_bulk_step_match_tac THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_FAIL;distinctness "sum"]) THEN
    TRY(FIRST_ASSUM CONTR_TAC) THEN
    (fun ((asl,w)as g)->
    let step th=let head,args=strip_comb(lhs(concl th)) in
      if fst(dest_const head)="source_bulkLamsLoop" && length args=8 && is_var(hd args)
      then args else failwith "recursive loop" in
    let args=tryfind step (map snd asl) in
    FIRST_X_ASSUM(MP_TAC o SPECL [`mode:source_mode`;`env:kenv`;`fuel:num`;
      `d:num`;List.nth args 4;List.nth args 5;List.nth args 6;List.nth args 7;
      `value:kexpr`])g) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_INSTANTIATE_LIST_CONS;ADD_CLAUSES;SOURCE_LAMS_REBUILD_CHAINED_STEP]) THEN
    ASM_REWRITE_TAC[SOURCE_INSTANTIATE_LIST_LAM] THEN
    EXISTS_TAC `EForall (source_instantiateList fvs a0 0)
      (source_abstract1 (d+k) 0 bt)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_KNOT_LAM_CHAINED_RUN THEN
    MAP_EVERY EXISTS_TAC [`x:kexpr`;`a:klevel`] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SOURCE_FUEL_RUNS] THEN
    CONJ_TAC THEN EXISTS_TAC `fuel:num` THEN ASM_REWRITE_TAC[])g
   else ASM_MESON_TAC[SOURCE_BULK_LAMS_LEAF_RUN;SOURCE_FUEL_RUNS]g));;
let SOURCE_BULK_PIS_ORIGINAL_LEAF_RUN = prove
 (`!peel mode env fuel d t k fvs stack value.
   source_bulkPisLoop peel(source_pureKnot mode fuel)env d t k fvs stack=INR value ==>
   ?bt v.source_fuelRuns(\f.source_call_infer(source_pureKnot mode f)env(d+k)
     (source_instantiateList fvs t 0))bt /\
    source_fuelRuns(\f.source_call_whnf(source_pureKnot mode f)env(d+k)bt)(ESort v) /\
    value=ESort(source_bulkPisRebuild stack v)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_BULK_PIS_LOOP;SOURCE_BULK_PIS_LEAF_RUN;SOURCE_FUEL_RUNS] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `t:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_BULK_PIS_LOOP;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS] THEN
  REPEAT STRIP_TAC THEN
  (fun g -> if can source_cached_bulk_step_match_tac g then
   (source_cached_bulk_step_match_tac THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_FAIL;distinctness "sum"]) THEN
    TRY(FIRST_ASSUM CONTR_TAC) THEN
    (fun ((asl,w)as g)->
    let step th=let head,args=strip_comb(lhs(concl th)) in
      if fst(dest_const head)="source_bulkPisLoop" && length args=8 && is_var(hd args)
      then args else failwith "recursive loop" in
    let args=tryfind step (map snd asl) in
    FIRST_X_ASSUM(MP_TAC o SPECL [`mode:source_mode`;`env:kenv`;`fuel:num`;
      `d:num`;List.nth args 4;List.nth args 5;List.nth args 6;List.nth args 7;
      `value:kexpr`])g) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_INSTANTIATE_LIST_CONS;ADD_CLAUSES;SOURCE_BULK_PIS_REBUILD]) THEN
    ASM_REWRITE_TAC[SOURCE_INSTANTIATE_LIST_PI] THEN
    MAP_EVERY EXISTS_TAC [`ESort(LIMax a v)`;`LIMax a v`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_KNOT_PI_CHAINED_RUN THEN
      MAP_EVERY EXISTS_TAC [`x:kexpr`;`bt:kexpr`] THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[SOURCE_FUEL_RUNS] THEN
      CONJ_TAC THEN EXISTS_TAC `fuel:num` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `2` THEN
      MATCH_ACCEPT_TAC SOURCE_WHNF_SORT_AT_TWO])g
   else ASM_MESON_TAC[SOURCE_BULK_PIS_LEAF_RUN;SOURCE_FUEL_RUNS]g));;
let SOURCE_BULK_LAMS_INITIAL_CHAINED_BODY = prove
 (`!mode env peel fuel d ty body value tty u.
   source_fuelRuns(\f.source_call_infer(source_pureKnot mode f)env d ty)tty /\
   source_fuelRuns(\f.source_call_whnf(source_pureKnot mode f)env d tty)(ESort u) /\
   source_bulkLamsLoop peel(source_pureKnot mode fuel)env d body 1[EFVar d ty][ty]=INR value ==>
   source_fuelRuns(\f.source_call_infer(source_pureKnot mode f)env d(ELam ty body))value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`peel:num`;`mode:source_mode`;`env:kenv`;`fuel:num`;`d:num`;`body:kexpr`;
    `1`;`[EFVar d ty]`;`[ty:kexpr]`;`value:kexpr`]SOURCE_BULK_LAMS_ORIGINAL_LEAF_RUN) THEN
  ASM_REWRITE_TAC[SOURCE_INSTANTIATE_LIST_SINGLE;SOURCE_BULK_LAMS_REBUILD;
   SOURCE_ABSTRACT_RANGE_SINGLE;SOURCE_ABSTRACT_RANGE_ZERO;
   ARITH_RULE `1-1=0`;ARITH_RULE `d+1=SUC d`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_KNOT_LAM_CHAINED_RUN THEN
  MAP_EVERY EXISTS_TAC [`tty:kexpr`;`u:klevel`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_BULK_PIS_INITIAL_CHAINED_BODY = prove
 (`!mode env peel fuel d ty body value tty u.
   source_fuelRuns(\f.source_call_infer(source_pureKnot mode f)env d ty)tty /\
   source_fuelRuns(\f.source_call_whnf(source_pureKnot mode f)env d tty)(ESort u) /\
   source_bulkPisLoop peel(source_pureKnot mode fuel)env d body 1[EFVar d ty][u]=INR value ==>
   source_fuelRuns(\f.source_call_infer(source_pureKnot mode f)env d(EForall ty body))value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`peel:num`;`mode:source_mode`;`env:kenv`;`fuel:num`;`d:num`;`body:kexpr`;
    `1`;`[EFVar d ty]`;`[u:klevel]`;`value:kexpr`]SOURCE_BULK_PIS_ORIGINAL_LEAF_RUN) THEN
  ASM_REWRITE_TAC[SOURCE_INSTANTIATE_LIST_SINGLE;SOURCE_BULK_PIS_REBUILD;
   ARITH_RULE `d+1=SUC d`] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_KNOT_PI_CHAINED_RUN THEN
  MAP_EVERY EXISTS_TAC [`tty:kexpr`;`bt:kexpr`] THEN ASM_REWRITE_TAC[]);;
let source_binder_chained_inference_theorems=[
 "SOURCE_FUEL_RUNS_FOUR",SOURCE_FUEL_RUNS_FOUR;
 "SOURCE_LAMS_REBUILD_CHAINED_STEP",SOURCE_LAMS_REBUILD_CHAINED_STEP;
 "SOURCE_KNOT_LAM_CHAINED_RUN",SOURCE_KNOT_LAM_CHAINED_RUN;
 "SOURCE_KNOT_PI_CHAINED_RUN",SOURCE_KNOT_PI_CHAINED_RUN;
 "SOURCE_WHNF_SORT_AT_TWO",SOURCE_WHNF_SORT_AT_TWO;
 "SOURCE_BULK_LAMS_ORIGINAL_LEAF_RUN",SOURCE_BULK_LAMS_ORIGINAL_LEAF_RUN;
 "SOURCE_BULK_PIS_ORIGINAL_LEAF_RUN",SOURCE_BULK_PIS_ORIGINAL_LEAF_RUN;
 "SOURCE_BULK_LAMS_INITIAL_CHAINED_BODY",SOURCE_BULK_LAMS_INITIAL_CHAINED_BODY;
 "SOURCE_BULK_PIS_INITIAL_CHAINED_BODY",SOURCE_BULK_PIS_INITIAL_CHAINED_BODY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE BINDER CHAINED INFERENCE VERIFIED] %s\n%!" name)source_binder_chained_inference_theorems;;
