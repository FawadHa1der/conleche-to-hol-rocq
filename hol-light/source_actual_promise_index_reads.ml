(* Actual FEnv lookup control over a concrete promise-backed base.
   Overlay and local-map branches retain the source visibility bound;
   only a local-map miss may force the base. Replacing the slot payloads
   preserves every other index field and models one final thunk view. *)
open Con_leche;;
open Source_actual_promise_protocol;;
open Source_actual_promise_force;;
open Source_actual_promise_base_reads;;
open Source_indexed_env;;
open Source_table_records;;
let SOURCE_PROMISE_REBASE = new_recursive_definition source_frozen_base_RECURSION
 `!B old below slots.source_promiseRebase(SourceFrozenBase B old below)slots=SourceFrozenBase B slots below`;;
let SOURCE_PROMISE_INDEX = new_definition
 `source_promiseIndex fe slots=SourceIndexedEnv(source_indexedEnv fe)(source_indexedMap fe)
   (source_indexedVisible fe)(source_promiseRebase(source_indexedBase fe)slots)
   (source_indexedOverlay fe)(source_indexedTables fe)`;;
let SOURCE_PROMISE_INDEX_FIND_RUN = new_definition
 `source_promiseIndexFindRun fe size sync actor name before commands answer after <=>
   (?ci.find_const(source_indexedOverlay fe)name=SOME ci /\
     commands=[] /\ answer=SOME ci /\ after=before) \/
   (find_const(source_indexedOverlay fe)name=NONE /\
    ((?c ci.source_indexedMap fe name=SOME(c,ci) /\ commands=[] /\ after=before /\
       answer=(if c<source_indexedVisible fe+LENGTH(source_indexedOverlay fe)then SOME ci else NONE)) \/
     (source_indexedMap fe name=NONE /\ ?B old below.source_indexedBase fe=SourceFrozenBase B old below /\
      source_promiseBaseFindRun B size sync actor below name before commands answer after)))`;;
let SOURCE_PROMISE_INDEX_RAW_TABLE_RUN = new_definition
 `source_promiseIndexRawTableRun fe size sync actor name before commands answer after <=>
   (?table.source_indexedTables fe name=SOME table /\ commands=[] /\ answer=SOME table /\ after=before) \/
   (source_indexedTables fe name=NONE /\ ?B old below.source_indexedBase fe=SourceFrozenBase B old below /\
    source_promiseBaseTableRun B size sync actor below name before commands answer after)`;;
let SOURCE_PROMISE_INDEX_TABLE_RUN = new_definition
 `source_promiseIndexTableRun fe size sync actor name before commands answer after <=>
   (?first middle.source_promiseIndexFindRun fe size sync actor name before first NONE middle /\
     commands=first /\ after=middle /\ answer=NONE) \/
   (?first middle ci second.source_promiseIndexFindRun fe size sync actor name before first(SOME ci)middle /\
     source_promiseIndexRawTableRun fe size sync actor name middle second answer after /\
     commands=APPEND first second)`;;
let SOURCE_PROMISE_INDEX_PROJ_RUN = new_definition
 `source_promiseIndexProjRun fe size sync actor name index before commands answer after <=>
   ?table.source_promiseIndexTableRun fe size sync actor name before commands table after /\
   answer=source_optionBind table(\t.if index<source_tableNumFields t then SOME(source_tableEntry t index)else NONE)`;;
let SOURCE_PROMISE_INDEX_FIND_PROGRESS = prove
 (`!fe size sync actor name before commands answer after.
   source_promiseIndexFindRun fe size sync actor name before commands answer after ==>
   source_forceRun size sync commands before after`,
  REWRITE_TAC[SOURCE_PROMISE_INDEX_FIND_RUN] THEN
  MESON_TAC[SOURCE_PROMISE_BASE_FIND_PROGRESS;SOURCE_FORCE_RUN]);;
let SOURCE_PROMISE_INDEX_RAW_TABLE_PROGRESS = prove
 (`!fe size sync actor name before commands answer after.
   source_promiseIndexRawTableRun fe size sync actor name before commands answer after ==>
   source_forceRun size sync commands before after`,
  REWRITE_TAC[SOURCE_PROMISE_INDEX_RAW_TABLE_RUN] THEN
  MESON_TAC[SOURCE_PROMISE_BASE_TABLE_PROGRESS;SOURCE_FORCE_RUN]);;
let SOURCE_PROMISE_INDEX_TABLE_PROGRESS = prove
 (`!fe size sync actor name before commands answer after.
   source_promiseIndexTableRun fe size sync actor name before commands answer after ==>
   source_forceRun size sync commands before after`,
  REWRITE_TAC[SOURCE_PROMISE_INDEX_TABLE_RUN] THEN
  MESON_TAC[SOURCE_PROMISE_INDEX_FIND_PROGRESS;SOURCE_PROMISE_INDEX_RAW_TABLE_PROGRESS;SOURCE_FORCE_RUN_APPEND]);;
let SOURCE_PROMISE_INDEX_FIND_FINAL = prove
 (`!fe size sync actor name before commands answer after rest final.
   source_forceGood before /\ source_promiseIndexFindRun fe size sync actor name before commands answer after /\
   source_forceRun size sync rest after final ==>
   source_indexedFind(source_promiseIndex fe(source_promiseSnapshot size(source_forcePromises final)))name=answer`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROMISE_INDEX_FIND_RUN] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[SOURCE_INDEXED_FIND;SOURCE_PROMISE_INDEX;SOURCE_INDEXED_MAP;
   SOURCE_INDEXED_VISIBLE;SOURCE_INDEXED_BASE;SOURCE_INDEXED_OVERLAY;SOURCE_PROMISE_REBASE] THEN
  ASM_MESON_TAC[SOURCE_PROMISE_BASE_FIND_FINAL]);;
let SOURCE_PROMISE_INDEX_RAW_TABLE_FINAL = prove
 (`!fe size sync actor name before commands answer after rest final.
   source_forceGood before /\ source_promiseIndexRawTableRun fe size sync actor name before commands answer after /\
   source_forceRun size sync rest after final ==>
   source_indexedRawTable(source_promiseIndex fe(source_promiseSnapshot size(source_forcePromises final)))name=answer`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROMISE_INDEX_RAW_TABLE_RUN] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[SOURCE_INDEXED_RAW_TABLE;SOURCE_PROMISE_INDEX;SOURCE_INDEXED_TABLES;
   SOURCE_INDEXED_BASE;SOURCE_PROMISE_REBASE] THEN
  ASM_MESON_TAC[SOURCE_PROMISE_BASE_TABLE_FINAL]);;
let SOURCE_PROMISE_INDEX_TABLE_FINAL = prove
 (`!fe size sync actor name before commands answer after rest final.
   source_forceGood before /\ source_promiseIndexTableRun fe size sync actor name before commands answer after /\
   source_forceRun size sync rest after final ==>
   source_indexedFindTable(source_promiseIndex fe(source_promiseSnapshot size(source_forcePromises final)))name=answer`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROMISE_INDEX_TABLE_RUN] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[SOURCE_INDEXED_FIND_TABLE] THEN
  ASM_MESON_TAC[SOURCE_PROMISE_INDEX_FIND_FINAL;SOURCE_PROMISE_INDEX_RAW_TABLE_FINAL;
   SOURCE_PROMISE_INDEX_FIND_PROGRESS;SOURCE_PROMISE_INDEX_RAW_TABLE_PROGRESS;SOURCE_FORCE_RUN_GOOD;
   SOURCE_FORCE_RUN_APPEND;distinctness "option"]);;
let SOURCE_PROMISE_INDEX_PROJ_FINAL = prove
 (`!fe size sync actor name index before commands answer after rest final.
   source_forceGood before /\ source_promiseIndexProjRun fe size sync actor name index before commands answer after /\
   source_forceRun size sync rest after final ==>
   source_indexedFindProj(source_promiseIndex fe(source_promiseSnapshot size(source_forcePromises final)))name index=answer`,
  REWRITE_TAC[SOURCE_PROMISE_INDEX_PROJ_RUN;SOURCE_INDEXED_FIND_PROJ] THEN
  MESON_TAC[SOURCE_PROMISE_INDEX_TABLE_FINAL]);;
let source_actual_promise_index_reads_theorems=[
 "SOURCE_PROMISE_INDEX_FIND_PROGRESS",SOURCE_PROMISE_INDEX_FIND_PROGRESS;
 "SOURCE_PROMISE_INDEX_RAW_TABLE_PROGRESS",SOURCE_PROMISE_INDEX_RAW_TABLE_PROGRESS;
 "SOURCE_PROMISE_INDEX_TABLE_PROGRESS",SOURCE_PROMISE_INDEX_TABLE_PROGRESS;
 "SOURCE_PROMISE_INDEX_FIND_FINAL",SOURCE_PROMISE_INDEX_FIND_FINAL;
 "SOURCE_PROMISE_INDEX_RAW_TABLE_FINAL",SOURCE_PROMISE_INDEX_RAW_TABLE_FINAL;
 "SOURCE_PROMISE_INDEX_TABLE_FINAL",SOURCE_PROMISE_INDEX_TABLE_FINAL;
 "SOURCE_PROMISE_INDEX_PROJ_FINAL",SOURCE_PROMISE_INDEX_PROJ_FINAL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL PROMISE INDEX READS VERIFIED] %s\n%!" name)source_actual_promise_index_reads_theorems;;
