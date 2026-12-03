(* The actual two-phase cached declaration checker at the indexed source
   representation. Each install and each pending check starts from an
   empty cache. Successful execution derives original declaration fuel
   witnesses; no uniform bound or semantic callback is an input. *)
open Con_leche;;
open Source_actual_cached_install_run;;
open Source_actual_cached_pending;;
open Source_cached_pending_composition;;
open Source_cached_calls;;
open Source_cached_control;;
open Source_indexed_env;;
open Source_split_install;;
open Source_table_records;;
let SOURCE_ACTUAL_CACHED_PENDING_UNIT = prove
 (`!fuel mode exclusive key fe pc st unit next.
   source_actualCachedCheckPending fuel mode exclusive key fe pc st=INR(unit,next) ==> unit=T`,
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_CHECK_PENDING;SOURCE_CACHED_PENDING_FLUSHED;
    SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PENDING_RUN;LET_DEF;LET_END_DEF] THEN MESON_TAC[]);;
let SOURCE_ACTUAL_CACHED_PENDING_LIST = new_recursive_definition list_RECURSION
 `(!fuel mode exclusive key fe.
    source_actualCachedPendingList [] fuel mode exclusive key fe=INR T) /\
  (!pc rest fuel mode exclusive key fe.
    source_actualCachedPendingList(CONS pc rest)fuel mode exclusive key fe=
     match source_actualCachedCheckPending fuel mode exclusive key fe pc source_cachedEmpty with
      INL err -> INL(err,source_splitPendingPos pc)
      | INR result -> source_actualCachedPendingList rest fuel mode exclusive key fe)`;;
let SOURCE_ACTUAL_CACHED_PENDING_LIST_RUN = prove
 (`!pcs fuel mode exclusive key fe.
   source_actualCachedPendingList pcs fuel mode exclusive key fe=INR T <=>
   ALL(source_actualGroupChecked fuel mode exclusive key fe)pcs`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_ACTUAL_CACHED_PENDING_LIST;ALL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_PENDING_LIST;ALL;
    SOURCE_ACTUAL_GROUP_CHECKED] THEN
  STRUCT_CASES_TAC(ISPEC
   `source_actualCachedCheckPending fuel mode exclusive key fe h source_cachedEmpty`(cases "sum")) THEN
  ASM_REWRITE_TAC[distinctness "sum";injectivity "sum"] THEN
  ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_PENDING_UNIT;PAIR]);;
let SOURCE_ACTUAL_CACHED_CHECK_DECLS = new_definition
 `source_actualCachedCheckDecls fuel mode exclusive key pins ds=
   source_splitTaggedBind
    (source_actualCachedInstallFold ds fuel mode exclusive key pins(0,source_indexedMake source_fullEmpty,[]))
    (\p.source_splitTaggedBind
      (source_actualCachedPendingList(SND(SND p))fuel mode exclusive key(FST(SND p)))
      (\unused.INR(source_indexedEnv(FST(SND p)))))`;;
let SOURCE_ACTUAL_CACHED_PENDING_LIST_UNIT = prove
 (`!pcs fuel mode exclusive key fe unit.
   source_actualCachedPendingList pcs fuel mode exclusive key fe=INR unit ==> unit=T`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_PENDING_LIST;injectivity "sum"] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_PENDING_LIST] THEN
  STRUCT_CASES_TAC(ISPEC
   `source_actualCachedCheckPending fuel mode exclusive key fe h source_cachedEmpty`(cases "sum")) THEN
  ASM_REWRITE_TAC[distinctness "sum"]);;
let SOURCE_ACTUAL_CACHED_CHECK_DECLS_RUN = prove
 (`!fuel mode exclusive key pins ds out.
   source_actualCachedCheckDecls fuel mode exclusive key pins ds=INR out <=>
   ?i final pending.
    source_actualCachedInstallRun fuel mode exclusive key pins ds
     (0,source_indexedMake source_fullEmpty,[])(i,final,pending) /\
    ALL(source_actualGroupChecked fuel mode exclusive key final)pending /\
    out=source_indexedEnv final`,
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_CHECK_DECLS;SOURCE_SPLIT_TAGGED_SUCCESS;
    GSYM SOURCE_ACTUAL_CACHED_INSTALL_RUN_FOLD;injectivity "sum"] THEN
  MESON_TAC[SOURCE_ACTUAL_CACHED_PENDING_LIST_UNIT;SOURCE_ACTUAL_CACHED_PENDING_LIST_RUN;PAIR;FST;SND]);;
let SOURCE_ACTUAL_CACHED_CHECK_DECLS_FUELED = prove
 (`!fuel mode exclusive key pins ds out.
   source_actualCachedCheckDecls fuel mode exclusive key pins ds=INR out ==>
   source_fueledRun mode pins ds source_fullEmpty out`,
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_CHECK_DECLS_RUN] THEN
  MESON_TAC[SOURCE_ACTUAL_CACHED_INSTALL_EMPTY_COMPLETE]);;
let source_actual_cached_production_theorems=[
 "SOURCE_ACTUAL_CACHED_PENDING_UNIT",SOURCE_ACTUAL_CACHED_PENDING_UNIT;
 "SOURCE_ACTUAL_CACHED_PENDING_LIST_RUN",SOURCE_ACTUAL_CACHED_PENDING_LIST_RUN;
 "SOURCE_ACTUAL_CACHED_PENDING_LIST_UNIT",SOURCE_ACTUAL_CACHED_PENDING_LIST_UNIT;
 "SOURCE_ACTUAL_CACHED_CHECK_DECLS_RUN",SOURCE_ACTUAL_CACHED_CHECK_DECLS_RUN;
 "SOURCE_ACTUAL_CACHED_CHECK_DECLS_FUELED",SOURCE_ACTUAL_CACHED_CHECK_DECLS_FUELED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED PRODUCTION VERIFIED] %s\n%!" name)source_actual_cached_production_theorems;;
