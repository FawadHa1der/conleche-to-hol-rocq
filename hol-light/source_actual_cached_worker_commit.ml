(* The exact worker record result and serial commit boundary. Returned
   constants and tables are recovered from the worker's empty local store
   in push order; the frozen lookup base is retained throughout. *)
open Con_leche;;
open Source_actual_cached_worker_value;;
open Source_actual_cached_indexed_dispatch_twins;;
open Source_actual_cached_indexed_production;;
open Source_actual_cached_indexed_blocks;;
open Source_cached_relational_push;;
open Source_cached_separable_twins;;
open Source_cached_calls;;
open Source_cached_control;;
open Source_indexed_worker_twins;;
open Source_indexed_env;;
open Source_table_records;;
open Source_inference;;
open Source_lambda;;
let SOURCE_INDEXED_PUSH_ALL_LOCAL = prove
 (`!cs fe.
   source_fullConsts(source_indexedEnv(source_indexedPushAll cs fe))=
    APPEND(REVERSE cs)(source_fullConsts(source_indexedEnv fe)) /\
   source_fullTables(source_indexedEnv(source_indexedPushAll cs fe))=
    source_fullTables(source_indexedEnv fe)`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[SOURCE_INDEXED_PUSH_ALL;SOURCE_INDEXED_PUSH;SOURCE_INDEXED_ENV;
    SOURCE_FULL_ADD_CONST;SOURCE_FULL_CONSTS;SOURCE_FULL_TABLES;REVERSE;
    APPEND;APPEND_ASSOC]);;
let SOURCE_INDEXED_PUSH_TABLES_LOCAL = prove
 (`!Q fe.
   source_fullConsts(source_indexedEnv(source_indexedPushTables Q fe))=
    source_fullConsts(source_indexedEnv fe) /\
   source_fullTables(source_indexedEnv(source_indexedPushTables Q fe))=
    APPEND(REVERSE Q)(source_fullTables(source_indexedEnv fe))`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[SOURCE_INDEXED_PUSH_TABLES;SOURCE_INDEXED_PUSH_TABLE;SOURCE_INDEXED_ENV;
    SOURCE_FULL_ADD_TABLE;SOURCE_FULL_CONSTS;SOURCE_FULL_TABLES;REVERSE;
    APPEND;APPEND_ASSOC]);;
let SOURCE_INDEXED_DELTA_LOCAL = prove
 (`!cs Q fe.
   source_fullConsts(source_indexedEnv(source_indexedDelta fe cs Q))=
    APPEND(REVERSE cs)(source_fullConsts(source_indexedEnv fe)) /\
   source_fullTables(source_indexedEnv(source_indexedDelta fe cs Q))=
    APPEND(REVERSE Q)(source_fullTables(source_indexedEnv fe))`,
  REWRITE_TAC[SOURCE_INDEXED_DELTA;SOURCE_INDEXED_PUSH_TABLES_LOCAL;SOURCE_INDEXED_PUSH_ALL_LOCAL]);;
let SOURCE_INDEXED_WORKER_DELTA_EXACT = prove
 (`!B slots v cs Q.
   REVERSE(source_fullConsts(source_indexedEnv(source_indexedDelta(source_indexedWorkerView B slots v)cs Q)))=cs /\
   REVERSE(source_fullTables(source_indexedEnv(source_indexedDelta(source_indexedWorkerView B slots v)cs Q)))=Q`,
  REWRITE_TAC[SOURCE_INDEXED_DELTA_LOCAL;SOURCE_INDEXED_WORKER_VIEW;SOURCE_INDEXED_ENV;
    SOURCE_FULL_EMPTY;SOURCE_FULL_CONSTS;SOURCE_FULL_TABLES;APPEND_NIL;REVERSE_REVERSE]);;
let SOURCE_ACTUAL_CACHED_WORKER_INSTALL = new_definition
 `source_actualCachedWorkerInstall fuel mode exclusive key pins worker decl=
   match source_actualCachedValueStep exclusive key worker decl with
    SOME result -> source_bind result(\q.INR([FST q],[],SOME(SND q)))
    | NONE -> source_bind(source_actualCachedIndexedCheckDeclStep fuel mode exclusive key pins worker decl source_cachedEmpty)
      (\q.INR(REVERSE(source_fullConsts(source_indexedEnv(FST q))),
       REVERSE(source_fullTables(source_indexedEnv(FST q))),NONE))`;;
let SOURCE_ACTUAL_CACHED_WORKER_ORDINARY_COMMIT = prove
 (`!B slots fe decl fuel mode exclusive key pins i pending workerOut next.
   source_indexedBelow fe /\ source_indexedViewAgrees B slots fe /\ source_andPinOk decl /\
   source_actualCachedValueStep exclusive key(source_indexedWorkerView B slots(source_indexedVisible fe))decl=NONE /\
   source_actualCachedIndexedCheckDeclStep fuel mode exclusive key pins
    (source_indexedWorkerView B slots(source_indexedVisible fe))decl source_cachedEmpty=INR(workerOut,next) ==>
   source_actualCachedIndexedInstallDecl fuel mode exclusive key pins(i,fe,pending)decl=
    INR(SUC i,source_indexedDelta fe
      (REVERSE(source_fullConsts(source_indexedEnv workerOut)))
      (REVERSE(source_fullTables(source_indexedEnv workerOut))),pending)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_indexedTwin(source_indexedWorkerView B slots(source_indexedVisible fe))fe`
    ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_INDEXED_WORKER_TWIN];ALL_TAC] THEN
  SUBGOAL_THEN `?cs Q.
   workerOut=source_indexedDelta(source_indexedWorkerView B slots(source_indexedVisible fe))cs Q /\
   source_actualCachedIndexedCheckDeclStep fuel mode exclusive key pins fe decl source_cachedEmpty=
    INR(source_indexedDelta fe cs Q,next)`
    (X_CHOOSE_THEN `cs:constant_info list`(X_CHOOSE_THEN `Q:source_proj_table list` STRIP_ASSUME_TAC)) THENL
   [MP_TAC(SPECL[`decl:declaration`;`fuel:num`;`mode:source_mode`;`exclusive:kexpr->bool`;
      `key:kexpr->num->num`;`pins:nat_pin_set list`;
      `source_indexedWorkerView B slots(source_indexedVisible fe)`;`fe:source_indexed_env`]
      SOURCE_ACTUAL_CACHED_INDEXED_STEP_TWINS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP SOURCE_CACHED_REL_RESULT) THEN
    REWRITE_TAC[SOURCE_INDEXED_PUSHED_FROM] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN
   `source_actualCachedIndexedInstallStep fuel mode exclusive key pins i fe pending decl=
    source_cachedBind(source_actualCachedIndexedCheckDeclStep fuel mode exclusive key pins fe decl)
     (\out.source_cachedPure(out,pending))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ACTUAL_CACHED_VALUE_NONE_ORDINARY THEN
    EXISTS_TAC `source_indexedWorkerView B slots(source_indexedVisible fe)` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_ACTUAL_CACHED_INDEXED_INSTALL_DECL;LET_DEF;LET_END_DEF;FST;SND;
    SOURCE_CACHED_BIND;SOURCE_BIND_INR;SOURCE_CACHED_PURE;SOURCE_INDEXED_WORKER_DELTA_EXACT]);;
let SOURCE_ACTUAL_CACHED_WORKER_COMMIT = prove
 (`!B slots fe decl fuel mode exclusive key pins i pending cs Q group.
   source_indexedBelow fe /\ source_indexedViewAgrees B slots fe /\ source_andPinOk decl /\
   source_actualCachedWorkerInstall fuel mode exclusive key pins
    (source_indexedWorkerView B slots(source_indexedVisible fe))decl=INR(cs,Q,group) ==>
   source_actualCachedIndexedInstallDecl fuel mode exclusive key pins(i,fe,pending)decl=
    INR(SUC i,source_indexedDelta fe cs Q,
      source_indexedPushPending pending i(source_indexedVisible fe)group)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n.source_indexedFind(source_indexedWorkerView B slots(source_indexedVisible fe))n=source_indexedFind fe n`
    ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_INDEXED_WORKER_TWIN;SOURCE_INDEXED_TWIN];ALL_TAC] THEN
  UNDISCH_TAC `source_actualCachedWorkerInstall fuel mode exclusive key pins
    (source_indexedWorkerView B slots(source_indexedVisible fe))decl=INR(cs,Q,group)` THEN
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_WORKER_INSTALL] THEN
  STRUCT_CASES_TAC(ISPEC
   `source_actualCachedValueStep exclusive key(source_indexedWorkerView B slots(source_indexedVisible fe))decl`
    (cases "option")) THENL
   [REWRITE_TAC[SOURCE_BIND_SUCCESS;injectivity "sum";PAIR_EQ] THEN
    DISCH_THEN(X_CHOOSE_THEN `answer:source_indexed_env#source_cached_state` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[SOURCE_INDEXED_PUSH_PENDING] THEN
    ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_WORKER_ORDINARY_COMMIT;PAIR];
    STRUCT_CASES_TAC(ISPEC `a:source_error+(constant_info#source_split_group)`(cases "sum")) THEN
    REWRITE_TAC[SOURCE_BIND_INL;distinctness "sum";SOURCE_BIND_INR;injectivity "sum";PAIR_EQ] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_INDEXED_DELTA;SOURCE_INDEXED_PUSH_ALL;SOURCE_INDEXED_PUSH_TABLES] THEN
    ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_VALUE_COMMIT;PAIR]]);;
let SOURCE_ACTUAL_CACHED_WORKER_COMMIT_ERROR = prove
 (`!B slots fe decl fuel mode exclusive key pins i pending err.
   source_indexedBelow fe /\ source_indexedViewAgrees B slots fe /\ source_andPinOk decl /\
   source_actualCachedWorkerInstall fuel mode exclusive key pins
    (source_indexedWorkerView B slots(source_indexedVisible fe))decl=INL err ==>
   source_actualCachedIndexedInstallDecl fuel mode exclusive key pins(i,fe,pending)decl=INL(err,i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_indexedTwin(source_indexedWorkerView B slots(source_indexedVisible fe))fe`
    ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_INDEXED_WORKER_TWIN];ALL_TAC] THEN
  UNDISCH_TAC `source_actualCachedWorkerInstall fuel mode exclusive key pins
    (source_indexedWorkerView B slots(source_indexedVisible fe))decl=INL err` THEN
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_WORKER_INSTALL] THEN
  STRUCT_CASES_TAC(ISPEC
   `source_actualCachedValueStep exclusive key(source_indexedWorkerView B slots(source_indexedVisible fe))decl`
    (cases "option")) THENL
   [STRUCT_CASES_TAC(ISPEC
     `source_actualCachedIndexedCheckDeclStep fuel mode exclusive key pins
       (source_indexedWorkerView B slots(source_indexedVisible fe))decl source_cachedEmpty`
      (cases "sum")) THEN
    REWRITE_TAC[SOURCE_BIND_INL;SOURCE_BIND_INR;distinctness "sum";injectivity "sum"] THEN DISCH_TAC THEN
    SUBGOAL_THEN `source_actualCachedIndexedCheckDeclStep fuel mode exclusive key pins fe decl source_cachedEmpty=INL err`
      ASSUME_TAC THENL
     [MP_TAC(SPECL[`decl:declaration`;`fuel:num`;`mode:source_mode`;`exclusive:kexpr->bool`;
       `key:kexpr->num->num`;`pins:nat_pin_set list`;
       `source_indexedWorkerView B slots(source_indexedVisible fe)`;`fe:source_indexed_env`]
       SOURCE_ACTUAL_CACHED_INDEXED_STEP_TWINS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP SOURCE_CACHED_REL_RESULT) THEN ASM_MESON_TAC[];ALL_TAC] THEN
    SUBGOAL_THEN
     `source_actualCachedIndexedInstallStep fuel mode exclusive key pins i fe pending decl=
      source_cachedBind(source_actualCachedIndexedCheckDeclStep fuel mode exclusive key pins fe decl)
       (\out.source_cachedPure(out,pending))` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_ACTUAL_CACHED_VALUE_NONE_ORDINARY THEN
      EXISTS_TAC `source_indexedWorkerView B slots(source_indexedVisible fe)` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    ASM_REWRITE_TAC[SOURCE_ACTUAL_CACHED_INDEXED_INSTALL_DECL;LET_DEF;LET_END_DEF;FST;SND;
      SOURCE_CACHED_BIND;SOURCE_BIND_INL];
    STRUCT_CASES_TAC(ISPEC `a:source_error+(constant_info#source_split_group)`(cases "sum")) THEN
    REWRITE_TAC[SOURCE_BIND_INL;SOURCE_BIND_INR;distinctness "sum";injectivity "sum"] THEN
    DISCH_TAC THEN ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_VALUE_COMMIT_ERROR;SOURCE_INDEXED_TWIN]]);;
let source_actual_cached_worker_commit_theorems=[
 "SOURCE_INDEXED_PUSH_ALL_LOCAL",SOURCE_INDEXED_PUSH_ALL_LOCAL;
 "SOURCE_INDEXED_PUSH_TABLES_LOCAL",SOURCE_INDEXED_PUSH_TABLES_LOCAL;
 "SOURCE_INDEXED_DELTA_LOCAL",SOURCE_INDEXED_DELTA_LOCAL;
 "SOURCE_INDEXED_WORKER_DELTA_EXACT",SOURCE_INDEXED_WORKER_DELTA_EXACT;
 "SOURCE_ACTUAL_CACHED_WORKER_ORDINARY_COMMIT",SOURCE_ACTUAL_CACHED_WORKER_ORDINARY_COMMIT;
 "SOURCE_ACTUAL_CACHED_WORKER_COMMIT",SOURCE_ACTUAL_CACHED_WORKER_COMMIT;
 "SOURCE_ACTUAL_CACHED_WORKER_COMMIT_ERROR",SOURCE_ACTUAL_CACHED_WORKER_COMMIT_ERROR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED WORKER COMMIT VERIFIED] %s\n%!" name)source_actual_cached_worker_commit_theorems;;
