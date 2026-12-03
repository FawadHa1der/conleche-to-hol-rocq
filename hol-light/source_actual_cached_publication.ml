(* Publication/value projection of the actual IO operations. Each claim,
   evaluation, mark, resolve, guard and done write is an individual event.
   Arbitrary done packets cannot enter the store. The slots parameter is
   the immutable denotation of the upstream thunks; the whole-run contract
   binds it to the resulting first-resolution promise snapshot. Dynamic
   force/readback and the other scheduler effects remain a separate IO
   refinement, not a semantic premise in these transition rules. *)
open Con_leche;;
open Source_actual_cached_committed_trace;;
open Source_actual_cached_worker_commit;;
open Source_indexed_env;;
open Source_split_install;;
open Source_table_records;;
let source_pub_result_INDUCT,source_pub_result_RECURSION = define_type
 "source_pub_result = SourcePubMissing | SourcePubResult (source_error+(constant_info list#source_proj_table list#source_split_group option))";;
new_type_abbrev("source_pub_packet",`:num#source_pub_result#bool`);;
let SOURCE_PUB_WORKER_RESULT = new_definition
 `source_pubWorkerResult fuel mode exclusive key pins ds B slots vis k=
   if k<LENGTH ds /\ k<LENGTH vis then
    SourcePubResult(source_actualCachedWorkerInstall fuel mode exclusive key pins
     (source_indexedWorkerView B slots(EL k vis))(EL k ds))
   else SourcePubMissing`;;
let SOURCE_PUB_SLOT_OF_RESULT = new_recursive_definition source_pub_result_RECURSION
 `source_pubSlotOfResult SourcePubMissing=([],[]) /\
  (!r.source_pubSlotOfResult(SourcePubResult r)=
    match r with INL err -> ([],[]) | INR(cs,Q,group) -> (cs,Q))`;;
let SOURCE_PUB_GOOD = new_recursive_definition source_pub_result_RECURSION
 `(!ds B slots vis k.source_pubGood ds B slots vis k SourcePubMissing=F) /\
  (!ds B slots vis k r.source_pubGood ds B slots vis k(SourcePubResult r)=
    source_actualCachedGoodB ds B slots vis k r)`;;
let SOURCE_PUB_PACKET = new_definition
 `source_pubPacket fuel mode exclusive key pins ds B slots vis k=
   let r=source_pubWorkerResult fuel mode exclusive key pins ds B slots vis k in
   (k,r,source_pubGood ds B slots vis k r)`;;
let source_pub_cell_INDUCT,source_pub_cell_RECURSION = define_type
 "source_pub_cell = SourcePubCell (num option) num (source_pub_result option) ((constant_info list#source_proj_table list)option) (source_pub_packet option)";;
let SOURCE_PUB_OWNER = new_recursive_definition source_pub_cell_RECURSION
 `!owner phase value promise saved.source_pubOwner(SourcePubCell owner phase value promise saved)=owner`;;
let SOURCE_PUB_PHASE = new_recursive_definition source_pub_cell_RECURSION
 `!owner phase value promise saved.source_pubPhase(SourcePubCell owner phase value promise saved)=phase`;;
let SOURCE_PUB_VALUE = new_recursive_definition source_pub_cell_RECURSION
 `!owner phase value promise saved.source_pubValue(SourcePubCell owner phase value promise saved)=value`;;
let SOURCE_PUB_PROMISE = new_recursive_definition source_pub_cell_RECURSION
 `!owner phase value promise saved.source_pubPromise(SourcePubCell owner phase value promise saved)=promise`;;
let SOURCE_PUB_SAVED = new_recursive_definition source_pub_cell_RECURSION
 `!owner phase value promise saved.source_pubSaved(SourcePubCell owner phase value promise saved)=saved`;;
let SOURCE_PUB_EMPTY = new_definition
 `source_pubEmpty=\k:num.SourcePubCell NONE 0 NONE NONE NONE`;;
let SOURCE_PUB_PUT = new_definition
 `source_pubPut h k cell=\j:num.if j=k then cell else h j`;;
let SOURCE_PUB_RESOLVE = new_definition
 `source_pubResolve old value=if old=NONE then SOME value else old`;;
let SOURCE_PUB_PEEK = new_definition
 `source_pubPeek n h k=if k<n /\ source_pubPhase(h k)=7 then source_pubSaved(h k) else NONE`;;
let SOURCE_PUB_SNAPSHOT = new_definition
 `source_pubSnapshot n h=list_of_seq
   (\k.match source_pubPromise(h k) with NONE -> ([],[]) | SOME value -> value)n`;;
let source_pub_event_INDUCT,source_pub_event_RECURSION = define_type
 "source_pub_event = SourcePubTake num num bool | SourcePubEvaluate num num | SourcePubMarkResult num num | SourcePubMarkSlot num num | SourcePubNoMark num num | SourcePubResolveSlot num num | SourcePubCheck num num | SourcePubStore num num | SourcePubRead num (source_pub_packet option) | SourcePubCancel num | SourcePubReturn num num source_pub_packet | SourcePubThrow num | SourcePubForce num (constant_info list#source_proj_table list)";;
let SOURCE_PUB_STEP = new_definition
 `source_pubStep fuel mode exclusive key pins ds B slots vis noMark n ev h h' <=>
   (?actor k.k<n /\ source_pubPhase(h k)=0 /\ ev=SourcePubTake actor k T /\
    h'=source_pubPut h k(SourcePubCell(SOME actor)1 NONE(source_pubPromise(h k))NONE)) \/
   (?actor k.(~(k<n) \/ ~(source_pubPhase(h k)=0)) /\ ev=SourcePubTake actor k F /\ h'=h) \/
   (?actor k.k<n /\ source_pubOwner(h k)=SOME actor /\ source_pubPhase(h k)=1 /\
    ev=SourcePubEvaluate actor k /\ h'=source_pubPut h k
     (SourcePubCell(SOME actor)2
      (SOME(source_pubWorkerResult fuel mode exclusive key pins ds B slots vis k))
      (source_pubPromise(h k))NONE)) \/
   (?actor k.k<n /\ source_pubOwner(h k)=SOME actor /\ source_pubPhase(h k)=2 /\ ~noMark /\
    ev=SourcePubMarkResult actor k /\ h'=source_pubPut h k
     (SourcePubCell(SOME actor)3(source_pubValue(h k))(source_pubPromise(h k))NONE)) \/
   (?actor k.k<n /\ source_pubOwner(h k)=SOME actor /\ source_pubPhase(h k)=3 /\ ~noMark /\
    ev=SourcePubMarkSlot actor k /\ h'=source_pubPut h k
     (SourcePubCell(SOME actor)4(source_pubValue(h k))(source_pubPromise(h k))NONE)) \/
   (?actor k.k<n /\ source_pubOwner(h k)=SOME actor /\ source_pubPhase(h k)=2 /\ noMark /\
    ev=SourcePubNoMark actor k /\ h'=source_pubPut h k
     (SourcePubCell(SOME actor)4(source_pubValue(h k))(source_pubPromise(h k))NONE)) \/
   (?actor k r.k<n /\ source_pubOwner(h k)=SOME actor /\ source_pubPhase(h k)=4 /\
    source_pubValue(h k)=SOME r /\ ev=SourcePubResolveSlot actor k /\
    h'=source_pubPut h k(SourcePubCell(SOME actor)5(SOME r)
     (source_pubResolve(source_pubPromise(h k))(source_pubSlotOfResult r))NONE)) \/
   (?actor k r.k<n /\ source_pubOwner(h k)=SOME actor /\ source_pubPhase(h k)=5 /\
    source_pubValue(h k)=SOME r /\ ev=SourcePubCheck actor k /\
    h'=source_pubPut h k(SourcePubCell(SOME actor)6(SOME r)(source_pubPromise(h k))
     (SOME(k,r,source_pubGood ds B slots vis k r)))) \/
   (?actor k.k<n /\ source_pubOwner(h k)=SOME actor /\ source_pubPhase(h k)=6 /\
    ev=SourcePubStore actor k /\ h'=source_pubPut h k
     (SourcePubCell(SOME actor)7(source_pubValue(h k))(source_pubPromise(h k))(source_pubSaved(h k)))) \/
   (?k.ev=SourcePubRead k(source_pubPeek n h k) /\ h'=h) \/
   (?k value.k<n /\ source_pubPromise(h k)=SOME value /\ ev=SourcePubForce k value /\ h'=h) \/
   (?actor k q.k<n /\ source_pubOwner(h k)=SOME actor /\ source_pubPhase(h k)=7 /\
    source_pubSaved(h k)=SOME q /\ ev=SourcePubReturn actor k q /\ h'=h) \/
   (?k.k<n /\ ev=SourcePubCancel k /\ h'=source_pubPut h k
     (SourcePubCell(source_pubOwner(h k))(source_pubPhase(h k))(source_pubValue(h k))
      (source_pubResolve(source_pubPromise(h k))([],[]))(source_pubSaved(h k))))`;;
let SOURCE_PUB_RUN = new_recursive_definition list_RECURSION
 `(!fuel mode exclusive key pins ds B slots vis noMark n h h'.
   source_pubRun fuel mode exclusive key pins ds B slots vis noMark n [] h h' <=> h'=h) /\
  (!ev es fuel mode exclusive key pins ds B slots vis noMark n h h'.
   source_pubRun fuel mode exclusive key pins ds B slots vis noMark n(CONS ev es)h h' <=>
   ?middle.source_pubStep fuel mode exclusive key pins ds B slots vis noMark n ev h middle /\
    source_pubRun fuel mode exclusive key pins ds B slots vis noMark n es middle h')`;;
let SOURCE_PUB_WELL = new_definition
 `source_pubWell fuel mode exclusive key pins ds B slots vis h <=>
   (!k r.source_pubValue(h k)=SOME r ==>
     r=source_pubWorkerResult fuel mode exclusive key pins ds B slots vis k) /\
   (!k q.source_pubSaved(h k)=SOME q ==>
     q=source_pubPacket fuel mode exclusive key pins ds B slots vis k)`;;
let SOURCE_PUB_EMPTY_WELL = prove
 (`!fuel mode exclusive key pins ds B slots vis.
   source_pubWell fuel mode exclusive key pins ds B slots vis source_pubEmpty`,
  REWRITE_TAC[SOURCE_PUB_WELL;SOURCE_PUB_EMPTY;SOURCE_PUB_VALUE;SOURCE_PUB_SAVED;distinctness "option"]);;
let SOURCE_PUB_STEP_WELL = prove
 (`!fuel mode exclusive key pins ds B slots vis noMark n ev h h'.
   source_pubWell fuel mode exclusive key pins ds B slots vis h /\
   source_pubStep fuel mode exclusive key pins ds B slots vis noMark n ev h h' ==>
   source_pubWell fuel mode exclusive key pins ds B slots vis h'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PUB_STEP;SOURCE_PUB_WELL] THEN
  STRIP_TAC THEN REPEAT(FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[SOURCE_PUB_WELL;SOURCE_PUB_PUT;SOURCE_PUB_VALUE;SOURCE_PUB_SAVED;
    SOURCE_PUB_PACKET;LET_DEF;LET_END_DEF;distinctness "option";injectivity "option"] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_PUB_VALUE;SOURCE_PUB_SAVED;
    SOURCE_PUB_PACKET;LET_DEF;LET_END_DEF;distinctness "option";injectivity "option"]) THEN
  ASM_MESON_TAC[]);;
let SOURCE_PUB_RUN_WELL = prove
 (`!es fuel mode exclusive key pins ds B slots vis noMark n h h'.
   source_pubWell fuel mode exclusive key pins ds B slots vis h /\
   source_pubRun fuel mode exclusive key pins ds B slots vis noMark n es h h' ==>
   source_pubWell fuel mode exclusive key pins ds B slots vis h'`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_PUB_RUN] THEN
  MESON_TAC[SOURCE_PUB_STEP_WELL]);;
let SOURCE_PUB_RUN_APPEND = prove
 (`!xs ys fuel mode exclusive key pins ds B slots vis noMark n h h'.
   source_pubRun fuel mode exclusive key pins ds B slots vis noMark n(APPEND xs ys)h h' <=>
   ?middle.source_pubRun fuel mode exclusive key pins ds B slots vis noMark n xs h middle /\
    source_pubRun fuel mode exclusive key pins ds B slots vis noMark n ys middle h'`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND;SOURCE_PUB_RUN] THEN MESON_TAC[]);;
let SOURCE_PUB_PEEK_PROVENANCE = prove
 (`!fuel mode exclusive key pins ds B slots vis n h k q.
   source_pubWell fuel mode exclusive key pins ds B slots vis h /\
   source_pubPeek n h k=SOME q ==>
   k<n /\ q=source_pubPacket fuel mode exclusive key pins ds B slots vis k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PUB_WELL;SOURCE_PUB_PEEK] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option"] THEN MESON_TAC[]);;
let SOURCE_PUB_RESOLVE_STABLE = prove
 (`!old value prior.source_pubResolve old value=SOME prior /\ ~(old=NONE) ==> old=SOME prior`,
  REWRITE_TAC[SOURCE_PUB_RESOLVE] THEN MESON_TAC[]);;
let SOURCE_PUB_STEP_PROMISE_STABLE = prove
 (`!fuel mode exclusive key pins ds B slots vis noMark n ev h h' k value.
   source_pubStep fuel mode exclusive key pins ds B slots vis noMark n ev h h' /\
   source_pubPromise(h k)=SOME value ==> source_pubPromise(h' k)=SOME value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PUB_STEP] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[SOURCE_PUB_PUT;SOURCE_PUB_PROMISE;SOURCE_PUB_RESOLVE] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_PUB_PROMISE;distinctness "option"]) THEN
  ASM_MESON_TAC[distinctness "option"]);;
let SOURCE_PUB_RUN_PROMISE_STABLE = prove
 (`!es fuel mode exclusive key pins ds B slots vis noMark n h h' k value.
   source_pubRun fuel mode exclusive key pins ds B slots vis noMark n es h h' /\
   source_pubPromise(h k)=SOME value ==> source_pubPromise(h' k)=SOME value`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_PUB_RUN] THEN
  MESON_TAC[SOURCE_PUB_STEP_PROMISE_STABLE]);;
let SOURCE_PUB_PACKET_SUCCESS = prove
 (`!fuel mode exclusive key pins ds B slots vis k cs Q group.
   source_pubPacket fuel mode exclusive key pins ds B slots vis k=
    (k,SourcePubResult(INR(cs,Q,group)),T) ==>
   k<LENGTH ds /\ k<LENGTH vis /\
   source_actualCachedWorkerInstall fuel mode exclusive key pins
    (source_indexedWorkerView B slots(EL k vis))(EL k ds)=INR(cs,Q,group) /\
   source_actualCachedGoodB ds B slots vis k(INR(cs,Q,group))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PUB_PACKET;LET_DEF;LET_END_DEF;
    SOURCE_PUB_WORKER_RESULT] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[PAIR_EQ;distinctness "source_pub_result";
    injectivity "source_pub_result";SOURCE_PUB_GOOD] THEN MESON_TAC[]);;
let SOURCE_PUB_SNAPSHOT_AT = prove
 (`!n h k value.k<n /\ source_pubPromise(h k)=SOME value ==>
   EL k(source_pubSnapshot n h)=value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_PUB_SNAPSHOT;EL_LIST_OF_SEQ]);;
let SOURCE_PUB_FORCE_OBSERVED = prove
 (`!fuel mode exclusive key pins ds B slots vis noMark n h h' k value.
   source_pubStep fuel mode exclusive key pins ds B slots vis noMark n(SourcePubForce k value)h h' ==>
   k<n /\ source_pubPromise(h k)=SOME value /\ h'=h`,
  REWRITE_TAC[SOURCE_PUB_STEP;distinctness "source_pub_event";injectivity "source_pub_event"] THEN
  MESON_TAC[]);;
let SOURCE_PUB_FORCE_FINAL = prove
 (`!fuel mode exclusive key pins ds B slots vis noMark n h middle final k value rest.
   source_pubStep fuel mode exclusive key pins ds B slots vis noMark n(SourcePubForce k value)h middle /\
   source_pubRun fuel mode exclusive key pins ds B slots vis noMark n rest middle final ==>
   EL k(source_pubSnapshot n final)=value`,
  MESON_TAC[SOURCE_PUB_FORCE_OBSERVED;SOURCE_PUB_RUN_PROMISE_STABLE;SOURCE_PUB_SNAPSHOT_AT]);;
let SOURCE_PUB_THROW_NOT_STEP = prove
 (`!fuel mode exclusive key pins ds B slots vis noMark n h h' ioError.
   ~source_pubStep fuel mode exclusive key pins ds B slots vis noMark n(SourcePubThrow ioError)h h'`,
  REWRITE_TAC[SOURCE_PUB_STEP;distinctness "source_pub_event"]);;
let source_actual_cached_publication_theorems=[
 "SOURCE_PUB_EMPTY_WELL",SOURCE_PUB_EMPTY_WELL;
 "SOURCE_PUB_STEP_WELL",SOURCE_PUB_STEP_WELL;
 "SOURCE_PUB_RUN_WELL",SOURCE_PUB_RUN_WELL;
 "SOURCE_PUB_RUN_APPEND",SOURCE_PUB_RUN_APPEND;
 "SOURCE_PUB_PEEK_PROVENANCE",SOURCE_PUB_PEEK_PROVENANCE;
 "SOURCE_PUB_RESOLVE_STABLE",SOURCE_PUB_RESOLVE_STABLE;
 "SOURCE_PUB_STEP_PROMISE_STABLE",SOURCE_PUB_STEP_PROMISE_STABLE;
 "SOURCE_PUB_RUN_PROMISE_STABLE",SOURCE_PUB_RUN_PROMISE_STABLE;
 "SOURCE_PUB_PACKET_SUCCESS",SOURCE_PUB_PACKET_SUCCESS;
 "SOURCE_PUB_SNAPSHOT_AT",SOURCE_PUB_SNAPSHOT_AT;
 "SOURCE_PUB_FORCE_OBSERVED",SOURCE_PUB_FORCE_OBSERVED;
 "SOURCE_PUB_FORCE_FINAL",SOURCE_PUB_FORCE_FINAL;
 "SOURCE_PUB_THROW_NOT_STEP",SOURCE_PUB_THROW_NOT_STEP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED PUBLICATION VERIFIED] %s\n%!" name)source_actual_cached_publication_theorems;;
