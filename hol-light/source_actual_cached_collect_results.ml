(* Literal ordered collectChecks control after worker results have been
   written. The counter is exactly pending.size-j, not a checker fuel.
   Missing and misaddressed results remain internal failures with their
   actual slot, reported index and original declaration position. *)
open Con_leche;;
open Source_actual_cached_record_results;;
open Source_actual_cached_array_walk;;
open Source_actual_cached_production;;
open Source_actual_cached_install_run;;
open Source_actual_cached_pending;;
open Source_indexed_env;;
open Source_split_install;;
let source_collect_failure_INDUCT,source_collect_failure_RECURSION = define_type
 "source_collect_failure = SourceCollectCheck source_error num | SourceCollectMissing num num | SourceCollectWrong num num num";;
let SOURCE_ACTUAL_CACHED_COLLECT_COUNT = new_recursive_definition num_RECURSION
 `(!j pcs tab.source_actualCachedCollectCount 0 j pcs tab=INR T) /\
  (!n j pcs tab.source_actualCachedCollectCount(SUC n)j pcs tab=
   if j<LENGTH pcs then
    match tab j with
     NONE -> INL(SourceCollectMissing j(source_splitPendingPos(EL j pcs)))
     | SOME(INL err) -> INL(SourceCollectCheck(FST err)(SND err))
     | SOME(INR k) -> if k=j then source_actualCachedCollectCount n(SUC j)pcs tab
       else INL(SourceCollectWrong j k(source_splitPendingPos(EL j pcs)))
   else INR T)`;;
let SOURCE_ACTUAL_CACHED_COLLECT_CHECKS = new_definition
 `source_actualCachedCollectChecks pcs tab j=
   source_actualCachedCollectCount(LENGTH pcs-j)j pcs tab`;;
let SOURCE_ACTUAL_CACHED_COLLECT_CHECKS_STEP = prove
 (`!pcs tab j.source_actualCachedCollectChecks pcs tab j=
   if j<LENGTH pcs then
    match tab j with
     NONE -> INL(SourceCollectMissing j(source_splitPendingPos(EL j pcs)))
     | SOME(INL err) -> INL(SourceCollectCheck(FST err)(SND err))
     | SOME(INR k) -> if k=j then source_actualCachedCollectChecks pcs tab(SUC j)
       else INL(SourceCollectWrong j k(source_splitPendingPos(EL j pcs)))
   else INR T`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_COLLECT_CHECKS] THEN
  COND_CASES_TAC THENL
   [SUBGOAL_THEN `LENGTH(pcs:source_split_pending list)-j=
      SUC(LENGTH pcs-SUC j)` SUBST1_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_REWRITE_TAC[SOURCE_ACTUAL_CACHED_COLLECT_COUNT];
    SUBGOAL_THEN `LENGTH(pcs:source_split_pending list)-j=0` SUBST1_TAC THENL
     [ASM_ARITH_TAC;REWRITE_TAC[SOURCE_ACTUAL_CACHED_COLLECT_COUNT]]]);;
let SOURCE_ACTUAL_CACHED_COLLECT_COUNT_CHECKED = prove
 (`!n fuel mode exclusive key fe pcs tab j.
   source_actualCachedResultTableOK fuel mode exclusive key fe pcs tab /\
   j+n<=LENGTH pcs /\ source_actualCachedCollectCount n j pcs tab=INR T ==>
   !i.j<=i /\ i<j+n ==> source_actualGroupChecked fuel mode exclusive key fe(EL i pcs)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES] THEN ARITH_TAC;ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `j<LENGTH(pcs:source_split_pending list)` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  UNDISCH_TAC `source_actualCachedCollectCount(SUC n)j pcs tab=INR T` THEN
  ASM_REWRITE_TAC[SOURCE_ACTUAL_CACHED_COLLECT_COUNT] THEN
  STRUCT_CASES_TAC(ISPEC `tab(j:num):((source_error#num)+num)option`(cases "option")) THEN
  REWRITE_TAC[distinctness "sum"] THEN
  STRUCT_CASES_TAC(ISPEC `a:(source_error#num)+num`(cases "sum")) THEN
  REWRITE_TAC[distinctness "sum"] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "sum"] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_actualGroupChecked fuel mode exclusive key fe(EL j pcs)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_RESULT_TABLE_OK;SOURCE_ACTUAL_CACHED_RECORD_RESULT_OK];ALL_TAC] THEN
  SUBGOAL_THEN `!i.SUC j<=i /\ i<SUC j+n ==>
    source_actualGroupChecked fuel mode exclusive key fe(EL i pcs)` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN ASM_CASES_TAC `i=j` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;
let SOURCE_ACTUAL_CACHED_COLLECT_CHECKS_CHECKED = prove
 (`!fuel mode exclusive key fe pcs tab.
   source_actualCachedResultTableOK fuel mode exclusive key fe pcs tab /\
   source_actualCachedCollectChecks pcs tab 0=INR T ==>
   ALL(source_actualGroupChecked fuel mode exclusive key fe)pcs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_COLLECT_CHECKS;SUB_0] THEN
  STRIP_TAC THEN REWRITE_TAC[ALL_EL] THEN
  MP_TAC(ISPECL[`LENGTH(pcs:source_split_pending list)`;`fuel:num`;`mode:source_mode`;
   `exclusive:kexpr->bool`;`key:kexpr->num->num`;`fe:source_indexed_env`;
   `pcs:source_split_pending list`;`tab:num->((source_error#num)+num)option`;`0`]
    SOURCE_ACTUAL_CACHED_COLLECT_COUNT_CHECKED) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES;LE_REFL;LE_0]);;
let SOURCE_ACTUAL_CACHED_COLLECT_EXECUTED = prove
 (`!jobs fuel mode exclusive key fe pcs.
   source_actualCachedCollectChecks pcs
    (source_actualCachedRecordBatch jobs fuel mode exclusive key fe pcs(\k.NONE))0=INR T ==>
   source_actualCachedPendingList pcs fuel mode exclusive key fe=INR T`,
  MESON_TAC[SOURCE_ACTUAL_CACHED_RECORD_BATCH_EMPTY_OK;
    SOURCE_ACTUAL_CACHED_COLLECT_CHECKS_CHECKED;SOURCE_ACTUAL_CACHED_PENDING_LIST_RUN]);;
let SOURCE_COLLECT_LIFT = new_definition
 `source_collectLift(result:(source_error#num)+bool)=
   match result with INL err -> INL(SourceCollectCheck(FST err)(SND err))
    | INR unit -> INR unit`;;
let SOURCE_COLLECT_LIFT_RESULTS = prove
 (`(!err pos.source_collectLift(INL(err,pos))=INL(SourceCollectCheck err pos)) /\
   (!unit.source_collectLift(INR unit)=INR unit)`,
  REWRITE_TAC[SOURCE_COLLECT_LIFT;FST;SND]);;
let SOURCE_ACTUAL_CACHED_COLLECT_COUNT_VERDICT = prove
 (`!n fuel mode exclusive key fe pcs tab j.
   (!k.k<LENGTH pcs ==>
    tab k=SOME(source_actualCachedRecordResult fuel mode exclusive key fe(EL k pcs)k)) /\
   j+n<=LENGTH pcs ==>
   source_actualCachedCollectCount n j pcs tab=
   source_collectLift(source_indexedTaggedFoldN n j
    (source_actualCachedPendingStep fuel mode exclusive key fe)pcs T)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_COLLECT_COUNT;SOURCE_INDEXED_TAGGED_FOLD_N;SOURCE_COLLECT_LIFT_RESULTS];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `j<LENGTH(pcs:source_split_pending list)` ASSUME_TAC THENL
   [ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_COLLECT_COUNT;SOURCE_INDEXED_TAGGED_FOLD_N;
    SOURCE_ACTUAL_CACHED_RECORD_RESULT;SOURCE_ACTUAL_CACHED_PENDING_STEP] THEN
  STRUCT_CASES_TAC(ISPEC
   `source_actualCachedCheckPending fuel mode exclusive key fe(EL j pcs)source_cachedEmpty`(cases "sum")) THEN
  ASM_REWRITE_TAC[SOURCE_SPLIT_TAGGED_BIND;SOURCE_COLLECT_LIFT_RESULTS;FST;SND] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;
let SOURCE_ACTUAL_CACHED_COLLECT_COMPLETE_VERDICT = prove
 (`!fuel mode exclusive key fe pcs tab.
   (!k.k<LENGTH pcs ==>
    tab k=SOME(source_actualCachedRecordResult fuel mode exclusive key fe(EL k pcs)k)) ==>
   source_actualCachedCollectChecks pcs tab 0=
    source_collectLift(source_actualCachedPendingList pcs fuel mode exclusive key fe)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_COLLECT_CHECKS;SUB_0] THEN
  MP_TAC(ISPECL[`LENGTH(pcs:source_split_pending list)`;`fuel:num`;`mode:source_mode`;
   `exclusive:kexpr->bool`;`key:kexpr->num->num`;`fe:source_indexed_env`;
   `pcs:source_split_pending list`;`tab:num->((source_error#num)+num)option`;`0`]
    SOURCE_ACTUAL_CACHED_COLLECT_COUNT_VERDICT) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES;LE_REFL;SOURCE_INDEXED_TAGGED_FOLD_LIST;
    SOURCE_ACTUAL_CACHED_PENDING_ARRAY_FOLD]);;
let SOURCE_ACTUAL_CACHED_COLLECT_BATCH_VERDICT = prove
 (`!jobs fuel mode exclusive key fe pcs.
   (!k.k<LENGTH pcs ==> MEM k jobs) ==>
   source_actualCachedCollectChecks pcs
    (source_actualCachedRecordBatch jobs fuel mode exclusive key fe pcs(\k.NONE))0=
    source_collectLift(source_actualCachedPendingList pcs fuel mode exclusive key fe)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_ACTUAL_CACHED_COLLECT_COMPLETE_VERDICT THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_RECORD_BATCH_POINT]);;
let SOURCE_ACTUAL_CACHED_DRIVER_FUELED = prove
 (`!jobs fuel mode exclusive key pins ds i final pending.
   source_actualCachedInstallRun fuel mode exclusive key pins ds
    (0,source_indexedMake source_fullEmpty,[])(i,final,pending) /\
   source_actualCachedCollectChecks pending
    (source_actualCachedRecordBatch jobs fuel mode exclusive key final pending(\k.NONE))0=INR T ==>
   source_fueledRun mode pins ds source_fullEmpty(source_indexedEnv final)`,
  MESON_TAC[SOURCE_ACTUAL_CACHED_COLLECT_EXECUTED;SOURCE_ACTUAL_CACHED_PENDING_LIST_RUN;
    SOURCE_ACTUAL_CACHED_INSTALL_EMPTY_COMPLETE]);;
let SOURCE_ACTUAL_CACHED_ARRAY_DRIVER_FUELED = prove
 (`!jobs fuel mode exclusive key pins ds i final pending.
   source_actualCachedInstallArray fuel mode exclusive key pins ds
    (0,source_indexedMake source_fullEmpty,[])=INR(i,final,pending) /\
   source_actualCachedCollectChecks pending
    (source_actualCachedRecordBatch jobs fuel mode exclusive key final pending(\k.NONE))0=INR T ==>
   source_fueledRun mode pins ds source_fullEmpty(source_indexedEnv final)`,
  MESON_TAC[SOURCE_ACTUAL_CACHED_INSTALL_ARRAY_RUN;SOURCE_ACTUAL_CACHED_DRIVER_FUELED]);;
let source_actual_cached_collect_results_theorems=[
 "SOURCE_ACTUAL_CACHED_COLLECT_CHECKS_STEP",SOURCE_ACTUAL_CACHED_COLLECT_CHECKS_STEP;
 "SOURCE_ACTUAL_CACHED_COLLECT_COUNT_CHECKED",SOURCE_ACTUAL_CACHED_COLLECT_COUNT_CHECKED;
 "SOURCE_ACTUAL_CACHED_COLLECT_CHECKS_CHECKED",SOURCE_ACTUAL_CACHED_COLLECT_CHECKS_CHECKED;
 "SOURCE_ACTUAL_CACHED_COLLECT_EXECUTED",SOURCE_ACTUAL_CACHED_COLLECT_EXECUTED;
 "SOURCE_COLLECT_LIFT_RESULTS",SOURCE_COLLECT_LIFT_RESULTS;
 "SOURCE_ACTUAL_CACHED_COLLECT_COUNT_VERDICT",SOURCE_ACTUAL_CACHED_COLLECT_COUNT_VERDICT;
 "SOURCE_ACTUAL_CACHED_COLLECT_COMPLETE_VERDICT",SOURCE_ACTUAL_CACHED_COLLECT_COMPLETE_VERDICT;
 "SOURCE_ACTUAL_CACHED_COLLECT_BATCH_VERDICT",SOURCE_ACTUAL_CACHED_COLLECT_BATCH_VERDICT;
 "SOURCE_ACTUAL_CACHED_DRIVER_FUELED",SOURCE_ACTUAL_CACHED_DRIVER_FUELED;
 "SOURCE_ACTUAL_CACHED_ARRAY_DRIVER_FUELED",SOURCE_ACTUAL_CACHED_ARRAY_DRIVER_FUELED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED COLLECT RESULTS VERIFIED] %s\n%!" name)source_actual_cached_collect_results_theorems;;
