(* The accepting record-at-a-time commit semantics. Its constructors
   contain only array bounds, actual worker execution, predicted-counter
   equality and the literal goodB slot checks. Serial-run/view invariants
   are conclusions, never premises of an operational trace constructor.
   This finite completed-slot trace does not model promise scheduling or
   physical array identity; those require the separate runtime refinement. *)
open Con_leche;;
open Source_actual_cached_worker_commit;;
open Source_actual_cached_worker_value;;
open Source_actual_cached_indexed_production;;
open Source_actual_cached_array_walk;;
open Source_actual_cached_production;;
open Source_actual_cached_install_run;;
open Source_cached_separable_twins;;
open Source_indexed_frozen_slots;;
open Source_indexed_frozen_commit;;
open Source_indexed_frozen_builder;;
open Source_indexed_worker_twins;;
open Source_indexed_env;;
open Source_split_install;;
open Source_table_records;;
open Source_fueled_run;;
let SOURCE_ACTUAL_CACHED_GOOD_B = new_definition
 `source_actualCachedGoodB ds B slots vis k result <=>
   k<LENGTH ds /\ k<LENGTH vis /\ source_andPinOk(EL k ds) /\
   (match result with INL err -> T
    | INR(cs,Q,group) -> source_frozenCommitOK B slots(EL k vis)cs Q)`;;
let SOURCE_ACTUAL_CACHED_GOOD_B_SUCCESS = prove
 (`!ds B slots vis k cs Q group.
   source_actualCachedGoodB ds B slots vis k(INR(cs,Q,group)) <=>
   k<LENGTH ds /\ k<LENGTH vis /\ source_andPinOk(EL k ds) /\
    source_frozenCommitOK B slots(EL k vis)cs Q`,
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_GOOD_B]);;
let SOURCE_ACTUAL_CACHED_GOOD_COMMIT = prove
 (`!fuel mode exclusive key pins ds B slots vis k i fe pending cs Q group.
   source_frozenBaseInj B /\ source_indexedBelow fe /\ source_indexedViewAgrees B slots fe /\
   EL k vis=source_indexedVisible fe /\
   source_actualCachedWorkerInstall fuel mode exclusive key pins
    (source_indexedWorkerView B slots(EL k vis))(EL k ds)=INR(cs,Q,group) /\
   source_actualCachedGoodB ds B slots vis k(INR(cs,Q,group)) ==>
   source_actualCachedIndexedInstallDecl fuel mode exclusive key pins(i,fe,pending)(EL k ds)=
    INR(SUC i,source_indexedDelta fe cs Q,source_indexedPushPending pending i(EL k vis)group) /\
   source_indexedBelow(source_indexedDelta fe cs Q) /\
   source_indexedViewAgrees B slots(source_indexedDelta fe cs Q) /\
   source_indexedVisible(source_indexedDelta fe cs Q)=source_indexedVisible fe+LENGTH cs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_GOOD_B_SUCCESS] THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_WORKER_COMMIT];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_INDEXED_DELTA] THEN
  ASM_MESON_TAC[SOURCE_INDEXED_FROZEN_COMMIT;SOURCE_INDEXED_PUSH_TABLES_READS;SOURCE_INDEXED_PUSH_ALL_VISIBLE]);;
let source_actual_cached_committed_rules,source_actual_cached_committed_induct,
 source_actual_cached_committed_cases = new_inductive_definition
 `(!fuel mode exclusive key pins ds B slots vis k i fe pending.
    source_actualCachedCommitted fuel mode exclusive key pins ds B slots vis 0 k
     (i,fe,pending)(i,fe,pending)) /\
  (!fuel mode exclusive key pins ds B slots vis n k i fe pending cs Q group out.
   k<LENGTH ds /\ k<LENGTH vis /\ EL k vis=source_indexedVisible fe /\
   source_actualCachedWorkerInstall fuel mode exclusive key pins
    (source_indexedWorkerView B slots(EL k vis))(EL k ds)=INR(cs,Q,group) /\
   source_actualCachedGoodB ds B slots vis k(INR(cs,Q,group)) /\
   source_actualCachedCommitted fuel mode exclusive key pins ds B slots vis n(SUC k)
    (SUC i,source_indexedDelta fe cs Q,source_indexedPushPending pending i(EL k vis)group)out ==>
   source_actualCachedCommitted fuel mode exclusive key pins ds B slots vis(SUC n)k(i,fe,pending)out)`;;
let SOURCE_ACTUAL_CACHED_COMMITTED_ZERO = prove
 (`!fuel mode exclusive key pins ds B slots vis k p out.
   source_actualCachedCommitted fuel mode exclusive key pins ds B slots vis 0 k p out <=> out=p`,
  REWRITE_TAC[source_actual_cached_committed_cases;NOT_SUC] THEN MESON_TAC[PAIR]);;
let SOURCE_ACTUAL_CACHED_COMMITTED_SUCCESSOR = prove
 (`!fuel mode exclusive key pins ds B slots vis n k i fe pending out.
   source_actualCachedCommitted fuel mode exclusive key pins ds B slots vis(SUC n)k(i,fe,pending)out <=>
   k<LENGTH ds /\ k<LENGTH vis /\ EL k vis=source_indexedVisible fe /\
   ?cs Q group.
    source_actualCachedWorkerInstall fuel mode exclusive key pins
     (source_indexedWorkerView B slots(EL k vis))(EL k ds)=INR(cs,Q,group) /\
    source_actualCachedGoodB ds B slots vis k(INR(cs,Q,group)) /\
    source_actualCachedCommitted fuel mode exclusive key pins ds B slots vis n(SUC k)
     (SUC i,source_indexedDelta fe cs Q,source_indexedPushPending pending i(EL k vis)group)out`,
  REWRITE_TAC[source_actual_cached_committed_cases;NOT_SUC;SUC_INJ;PAIR_EQ] THEN MESON_TAC[]);;
let SOURCE_ACTUAL_CACHED_COMMITTED_SERIAL = prove
 (`!n fuel mode exclusive key pins ds B slots vis k i fe pending j final pending'.
   source_frozenBaseInj B /\ source_indexedBelow fe /\ source_indexedViewAgrees B slots fe /\
   source_actualCachedCommitted fuel mode exclusive key pins ds B slots vis n k
    (i,fe,pending)(j,final,pending') ==>
   source_indexedTaggedFoldN n k(source_actualCachedIndexedInstallDecl fuel mode exclusive key pins)ds
    (i,fe,pending)=INR(j,final,pending') /\
   source_indexedBelow final /\ source_indexedViewAgrees B slots final`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_COMMITTED_ZERO;PAIR_EQ;SOURCE_INDEXED_TAGGED_FOLD_N] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_COMMITTED_SUCCESSOR] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `cs:constant_info list`(X_CHOOSE_THEN `Q:source_proj_table list`
       (X_CHOOSE_THEN `group:source_split_group option` STRIP_ASSUME_TAC))))))))) THEN
  SUBGOAL_THEN
   `source_actualCachedIndexedInstallDecl fuel mode exclusive key pins(i,fe,pending)(EL k ds)=
     INR(SUC i,source_indexedDelta fe cs Q,source_indexedPushPending pending i(EL k vis)group) /\
    source_indexedBelow(source_indexedDelta fe cs Q) /\
    source_indexedViewAgrees B slots(source_indexedDelta fe cs Q)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_GOOD_COMMIT];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_INDEXED_TAGGED_FOLD_N;SOURCE_SPLIT_TAGGED_INR] THEN
  ASM_MESON_TAC[]);;
let SOURCE_ACTUAL_CACHED_INDEXED_ARRAY_FOLD = prove
 (`!ds fuel mode exclusive key pins p.
   source_indexedTaggedFoldN(LENGTH ds)0(source_actualCachedIndexedInstallDecl fuel mode exclusive key pins)ds p=
    source_actualCachedIndexedInstallFold ds fuel mode exclusive key pins p`,
  REWRITE_TAC[SOURCE_INDEXED_TAGGED_FOLD_LIST] THEN
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_TAGGED_LIST_FOLD;SOURCE_ACTUAL_CACHED_INDEXED_INSTALL_FOLD]);;
let SOURCE_ACTUAL_CACHED_COMMITTED_EMPTY_RUN = prove
 (`!fuel mode exclusive key pins ds pred offs buckets shardIds pick slots vis j final pending.
   let B=source_frozenBaseGet pick(MAP(source_frozenBuildShard pred offs buckets)shardIds) in
   source_actualCachedCommitted fuel mode exclusive key pins ds B slots vis(LENGTH ds)0
    (0,source_indexedMake source_fullEmpty,[])(j,final,pending) ==>
   source_actualCachedInstallRun fuel mode exclusive key pins ds
    (0,source_indexedMake source_fullEmpty,[])(j,final,pending) /\
   source_indexedBelow final /\ source_indexedViewAgrees B slots final`,
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `source_indexedTaggedFoldN(LENGTH ds)0(source_actualCachedIndexedInstallDecl fuel mode exclusive key pins)ds
     (0,source_indexedMake source_fullEmpty,[])=INR(j,final,pending) /\
    source_indexedBelow final /\ source_indexedViewAgrees
     (source_frozenBaseGet pick(MAP(source_frozenBuildShard pred offs buckets)shardIds))slots final`
    STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_COMMITTED_SERIAL;SOURCE_FROZEN_BUILT_BASE_INJ;
      SOURCE_INDEXED_BELOW_EMPTY;SOURCE_INDEXED_VIEW_EMPTY];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_INSTALL_RUN_FOLD] THEN
  ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_INDEXED_ARRAY_FOLD;SOURCE_ACTUAL_CACHED_INDEXED_FOLD_CANONICAL]);;
let SOURCE_ACTUAL_CACHED_COMMITTED_FUELED = prove
 (`!fuel mode exclusive key pins ds pred offs buckets shardIds pick slots vis j final pending.
   let B=source_frozenBaseGet pick(MAP(source_frozenBuildShard pred offs buckets)shardIds) in
   source_actualCachedCommitted fuel mode exclusive key pins ds B slots vis(LENGTH ds)0
    (0,source_indexedMake source_fullEmpty,[])(j,final,pending) /\
   source_actualCachedPendingList pending fuel mode exclusive key final=INR T ==>
   source_fueledRun mode pins ds source_fullEmpty(source_indexedEnv final)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_ACTUAL_CACHED_CHECK_DECLS_FUELED THEN
  MAP_EVERY EXISTS_TAC[`fuel:num`;`exclusive:kexpr->bool`;`key:kexpr->num->num`] THEN
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_CHECK_DECLS_RUN] THEN
  MAP_EVERY EXISTS_TAC[`j:num`;`final:source_indexed_env`;`pending:source_split_pending list`] THEN
  ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_COMMITTED_EMPTY_RUN;SOURCE_ACTUAL_CACHED_PENDING_LIST_RUN]);;
let source_actual_cached_committed_trace_theorems=[
 "SOURCE_ACTUAL_CACHED_GOOD_B_SUCCESS",SOURCE_ACTUAL_CACHED_GOOD_B_SUCCESS;
 "SOURCE_ACTUAL_CACHED_GOOD_COMMIT",SOURCE_ACTUAL_CACHED_GOOD_COMMIT;
 "SOURCE_ACTUAL_CACHED_COMMITTED_ZERO",SOURCE_ACTUAL_CACHED_COMMITTED_ZERO;
 "SOURCE_ACTUAL_CACHED_COMMITTED_SUCCESSOR",SOURCE_ACTUAL_CACHED_COMMITTED_SUCCESSOR;
 "SOURCE_ACTUAL_CACHED_COMMITTED_SERIAL",SOURCE_ACTUAL_CACHED_COMMITTED_SERIAL;
 "SOURCE_ACTUAL_CACHED_INDEXED_ARRAY_FOLD",SOURCE_ACTUAL_CACHED_INDEXED_ARRAY_FOLD;
 "SOURCE_ACTUAL_CACHED_COMMITTED_EMPTY_RUN",SOURCE_ACTUAL_CACHED_COMMITTED_EMPTY_RUN;
 "SOURCE_ACTUAL_CACHED_COMMITTED_FUELED",SOURCE_ACTUAL_CACHED_COMMITTED_FUELED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED COMMITTED TRACE VERIFIED] %s\n%!" name)source_actual_cached_committed_trace_theorems;;
