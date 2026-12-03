(* Exact common-delta correspondence for the separable installer arms.
   Both runs retain the raw value, pending visibility and all cache
   effects. NONE remains ordinary dispatch; errors remain identical. *)
open Con_leche;;
open Source_indexed_env;;
open Source_indexed_worker_twins;;
open Source_cached_index_congruence;;
open Source_cached_separable_install;;
open Source_cached_install_guards;;
open Source_cached_control;;
open Source_inference;;
let SOURCE_INDEXED_DELTA = new_definition
 `source_indexedDelta fe cs Q=source_indexedPushTables Q(source_indexedPushAll cs fe)`;;
let SOURCE_CACHED_TWIN_INSTALL = new_definition
 `source_cachedTwinInstall left right resultL resultR <=>
   (resultL=NONE /\ resultR=NONE) \/
   (?err.resultL=SOME(INL err) /\ resultR=SOME(INL err)) \/
   (?cs Q. ?pending:source_split_pending list. ?next:source_cached_state.
    resultL=SOME(INR((source_indexedDelta left cs Q,pending),next)) /\
    resultR=SOME(INR((source_indexedDelta right cs Q,pending),next)))`;;
let SOURCE_CACHED_TWIN_INSTALL_NONE = prove
 (`!left right.source_cachedTwinInstall left right NONE NONE`,
  REWRITE_TAC[SOURCE_CACHED_TWIN_INSTALL]);;
let SOURCE_CACHED_SINGLE_BIND_TWIN = prove
 (`!left right ci pending checked.
   source_cachedTwinInstall left right
    (SOME(source_bind (checked:source_error+(bool#source_cached_state))
      (\answer.INR((source_indexedPush left ci,pending),SND answer))))
    (SOME(source_bind checked(\answer.INR((source_indexedPush right ci,pending),SND answer))))`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `checked:source_error+(bool#source_cached_state)`(cases "sum")) THEN
  REWRITE_TAC[SOURCE_BIND_INL;SOURCE_BIND_INR;SOURCE_CACHED_TWIN_INSTALL] THENL
   [MESON_TAC[];
    DISJ2_TAC THEN DISJ2_TAC THEN MAP_EVERY EXISTS_TAC
     [`[ci:constant_info]`;`[]:source_proj_table list`;`pending:source_split_pending list`;
      `SND(a:bool#source_cached_state)`] THEN
    REWRITE_TAC[SOURCE_INDEXED_DELTA;SOURCE_INDEXED_PUSH_ALL;SOURCE_INDEXED_PUSH_TABLES]]);;
let SOURCE_CACHED_SEPARABLE_TWINS = prove
 (`!decl exclusive key i left right pending st.source_indexedTwin left right ==>
   source_cachedTwinInstall left right
    (source_cachedTrySeparable exclusive key i left pending decl st)
    (source_cachedTrySeparable exclusive key i right pending decl st)`,
  MATCH_MP_TAC declaration_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!cv next.source_cachedInstallHeader exclusive key left cv next=
      source_cachedInstallHeader exclusive key right cv next) /\
    (!cv value next.source_cachedInstallGuards exclusive key left cv value next=
      source_cachedInstallGuards exclusive key right cv value next) /\
    source_indexedVisible left=source_indexedVisible right` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_INDEXED_TWIN;SOURCE_CACHED_HEADER_CONGRUENCE;
      SOURCE_CACHED_GUARDS_CONGRUENCE];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_TRY_SEPARABLE;SOURCE_CACHED_FLUSH_RUN;SOURCE_BIND_INR;
    SND;SOURCE_CACHED_PENDING_RECORD;SOURCE_CACHED_TWIN_INSTALL_NONE] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_CACHED_TWIN_INSTALL_NONE]) THEN
  MATCH_MP_TAC SOURCE_CACHED_SINGLE_BIND_TWIN);;
let SOURCE_CACHED_TWIN_INSTALL_SUCCESS = prove
 (`!left right resultL resultR out pending next.
   source_indexedTwin left right /\ source_cachedTwinInstall left right resultL resultR /\
   resultL=SOME(INR((out,pending),next)) ==>
   ?cs Q other.out=source_indexedDelta left cs Q /\ other=source_indexedDelta right cs Q /\
    resultR=SOME(INR((other,pending),next)) /\ source_indexedTwin out other`,
  REWRITE_TAC[SOURCE_CACHED_TWIN_INSTALL;distinctness "option";injectivity "option";
    distinctness "sum";injectivity "sum";PAIR_EQ;SOURCE_INDEXED_DELTA] THEN
  MESON_TAC[SOURCE_INDEXED_TWIN_PUSHES]);;
let SOURCE_CACHED_TWIN_INSTALL_ERROR = prove
 (`!left right resultL resultR err.source_cachedTwinInstall left right resultL resultR /\
   resultL=SOME(INL err) ==> resultR=SOME(INL err)`,
  REWRITE_TAC[SOURCE_CACHED_TWIN_INSTALL;distinctness "option";injectivity "option";
    distinctness "sum";injectivity "sum"] THEN MESON_TAC[]);;
let SOURCE_CACHED_SEPARABLE_WORKER_TRANSFER = prove
 (`!B slots fe decl exclusive key i pending st workerOut pending' next.
   source_indexedBelow fe /\ source_indexedViewAgrees B slots fe /\
   source_cachedTrySeparable exclusive key i
    (source_indexedWorkerView B slots(source_indexedVisible fe))pending decl st=
     SOME(INR((workerOut,pending'),next)) ==>
   ?cs Q.source_cachedTrySeparable exclusive key i fe pending decl st=
     SOME(INR((source_indexedDelta fe cs Q,pending'),next)) /\
    workerOut=source_indexedDelta(source_indexedWorkerView B slots(source_indexedVisible fe))cs Q /\
    source_indexedTwin workerOut(source_indexedDelta fe cs Q)`,
  MESON_TAC[SOURCE_INDEXED_WORKER_TWIN;SOURCE_CACHED_SEPARABLE_TWINS;
    SOURCE_CACHED_TWIN_INSTALL_SUCCESS]);;
let source_cached_separable_twins_theorems=[
 "SOURCE_CACHED_TWIN_INSTALL_NONE",SOURCE_CACHED_TWIN_INSTALL_NONE;
 "SOURCE_CACHED_SINGLE_BIND_TWIN",SOURCE_CACHED_SINGLE_BIND_TWIN;
 "SOURCE_CACHED_SEPARABLE_TWINS",SOURCE_CACHED_SEPARABLE_TWINS;
 "SOURCE_CACHED_TWIN_INSTALL_SUCCESS",SOURCE_CACHED_TWIN_INSTALL_SUCCESS;
 "SOURCE_CACHED_TWIN_INSTALL_ERROR",SOURCE_CACHED_TWIN_INSTALL_ERROR;
 "SOURCE_CACHED_SEPARABLE_WORKER_TRANSFER",SOURCE_CACHED_SEPARABLE_WORKER_TRANSFER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED SEPARABLE TWINS VERIFIED] %s\n%!" name)source_cached_separable_twins_theorems;;
