(* Proof-erased Cached.checkRecordResult and actual result-table writes.
   A stored success is a record index. Its provenance is derived from
   the checker execution performed by the write, not assumed as a field. *)
open Con_leche;;
open Source_actual_cached_pending;;
open Source_actual_cached_production;;
open Source_cached_calls;;
open Source_block_telescope;;
open Source_split_install;;
let SOURCE_ACTUAL_CACHED_RECORD_RESULT = new_definition
 `source_actualCachedRecordResult fuel mode exclusive key fe pc k=
   match source_actualCachedCheckPending fuel mode exclusive key fe pc source_cachedEmpty with
    INL err -> INL(err,source_splitPendingPos pc)
    | INR result -> INR k`;;
let SOURCE_ACTUAL_CACHED_RECORD_RESULT_OK = prove
 (`!fuel mode exclusive key fe pc k j.
   source_actualCachedRecordResult fuel mode exclusive key fe pc k=INR j <=>
   j=k /\ source_actualGroupChecked fuel mode exclusive key fe pc`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_RECORD_RESULT;
    SOURCE_ACTUAL_GROUP_CHECKED] THEN
  STRUCT_CASES_TAC(ISPEC
   `source_actualCachedCheckPending fuel mode exclusive key fe pc source_cachedEmpty`(cases "sum")) THEN
  REWRITE_TAC[distinctness "sum";injectivity "sum"] THEN
  ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_PENDING_UNIT;PAIR]);;
let SOURCE_ACTUAL_CACHED_RECORD_RESULT_ERROR = prove
 (`!fuel mode exclusive key fe pc k err pos.
   source_actualCachedRecordResult fuel mode exclusive key fe pc k=INL(err,pos) <=>
   source_actualCachedCheckPending fuel mode exclusive key fe pc source_cachedEmpty=INL err /\
   pos=source_splitPendingPos pc`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_RECORD_RESULT] THEN
  STRUCT_CASES_TAC(ISPEC
   `source_actualCachedCheckPending fuel mode exclusive key fe pc source_cachedEmpty`(cases "sum")) THEN
  REWRITE_TAC[distinctness "sum";injectivity "sum";PAIR_EQ] THEN MESON_TAC[]);;
let SOURCE_ACTUAL_CACHED_RESULT_TABLE_OK = new_definition
 `source_actualCachedResultTableOK fuel mode exclusive key fe pcs tab <=>
   !k r.k<LENGTH pcs /\ tab k=SOME r ==>
    r=source_actualCachedRecordResult fuel mode exclusive key fe(EL k pcs)k`;;
let SOURCE_ACTUAL_CACHED_RECORD_WRITE = new_definition
 `source_actualCachedRecordWrite fuel mode exclusive key fe pcs k tab=
   if k<LENGTH pcs then
    (\j.if j=k then SOME(source_actualCachedRecordResult fuel mode exclusive key fe(EL k pcs)k)
        else tab j)
   else tab`;;
let SOURCE_ACTUAL_CACHED_RESULT_TABLE_EMPTY = prove
 (`!fuel mode exclusive key fe pcs.
   source_actualCachedResultTableOK fuel mode exclusive key fe pcs(\k.NONE)`,
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_RESULT_TABLE_OK;distinctness "option"]);;
let SOURCE_ACTUAL_CACHED_RECORD_WRITE_OK = prove
 (`!fuel mode exclusive key fe pcs k tab.
   source_actualCachedResultTableOK fuel mode exclusive key fe pcs tab ==>
   source_actualCachedResultTableOK fuel mode exclusive key fe pcs
    (source_actualCachedRecordWrite fuel mode exclusive key fe pcs k tab)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_RECORD_WRITE] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_RESULT_TABLE_OK] THEN
  DISCH_TAC THEN REPEAT GEN_TAC THEN BETA_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "option"] THEN ASM_MESON_TAC[]);;
let SOURCE_ACTUAL_CACHED_RECORD_BATCH = new_recursive_definition list_RECURSION
 `(!fuel mode exclusive key fe pcs tab.
    source_actualCachedRecordBatch [] fuel mode exclusive key fe pcs tab=tab) /\
  (!k jobs fuel mode exclusive key fe pcs tab.
    source_actualCachedRecordBatch(CONS k jobs)fuel mode exclusive key fe pcs tab=
     source_actualCachedRecordBatch jobs fuel mode exclusive key fe pcs
      (source_actualCachedRecordWrite fuel mode exclusive key fe pcs k tab))`;;
let SOURCE_ACTUAL_CACHED_RECORD_BATCH_OK = prove
 (`!jobs fuel mode exclusive key fe pcs tab.
   source_actualCachedResultTableOK fuel mode exclusive key fe pcs tab ==>
   source_actualCachedResultTableOK fuel mode exclusive key fe pcs
    (source_actualCachedRecordBatch jobs fuel mode exclusive key fe pcs tab)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_ACTUAL_CACHED_RECORD_BATCH] THEN
  ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_RECORD_WRITE_OK]);;
let SOURCE_ACTUAL_CACHED_RECORD_BATCH_POINT = prove
 (`!jobs fuel mode exclusive key fe pcs tab k.
   k<LENGTH pcs ==>
   source_actualCachedRecordBatch jobs fuel mode exclusive key fe pcs tab k=
    if MEM k jobs then SOME(source_actualCachedRecordResult fuel mode exclusive key fe(EL k pcs)k)
    else tab k`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_ACTUAL_CACHED_RECORD_BATCH;MEM];ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_ACTUAL_CACHED_RECORD_BATCH;MEM;SOURCE_ACTUAL_CACHED_RECORD_WRITE] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN ASM_MESON_TAC[]);;
let SOURCE_ACTUAL_CACHED_RECORD_BATCH_EMPTY_OK = prove
 (`!jobs fuel mode exclusive key fe pcs.
   source_actualCachedResultTableOK fuel mode exclusive key fe pcs
    (source_actualCachedRecordBatch jobs fuel mode exclusive key fe pcs(\k.NONE))`,
  MESON_TAC[SOURCE_ACTUAL_CACHED_RECORD_BATCH_OK;SOURCE_ACTUAL_CACHED_RESULT_TABLE_EMPTY]);;
let source_actual_cached_record_results_theorems=[
 "SOURCE_ACTUAL_CACHED_RECORD_RESULT_OK",SOURCE_ACTUAL_CACHED_RECORD_RESULT_OK;
 "SOURCE_ACTUAL_CACHED_RECORD_RESULT_ERROR",SOURCE_ACTUAL_CACHED_RECORD_RESULT_ERROR;
 "SOURCE_ACTUAL_CACHED_RESULT_TABLE_EMPTY",SOURCE_ACTUAL_CACHED_RESULT_TABLE_EMPTY;
 "SOURCE_ACTUAL_CACHED_RECORD_WRITE_OK",SOURCE_ACTUAL_CACHED_RECORD_WRITE_OK;
 "SOURCE_ACTUAL_CACHED_RECORD_BATCH_OK",SOURCE_ACTUAL_CACHED_RECORD_BATCH_OK;
 "SOURCE_ACTUAL_CACHED_RECORD_BATCH_POINT",SOURCE_ACTUAL_CACHED_RECORD_BATCH_POINT;
 "SOURCE_ACTUAL_CACHED_RECORD_BATCH_EMPTY_OK",SOURCE_ACTUAL_CACHED_RECORD_BATCH_EMPTY_OK];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED RECORD RESULTS VERIFIED] %s\n%!" name)source_actual_cached_record_results_theorems;;
