(* The result-relevant projection of commitLoop control. The acquired
   packet is read from the operational publication store, or returned by
   the unique claimant after its evaluated/checked done write. This is
   not the complete scheduler: clocks, reports, locks, notifications and
   release/defer have their own pending literal IO refinement. Exceptional
   outcomes remain exceptional; they are not successful empty installs. *)
open Con_leche;;
open Source_actual_cached_publication;;
open Source_actual_cached_committed_trace;;
open Source_actual_cached_indexed_production;;
open Source_actual_cached_worker_value;;
open Source_indexed_frozen_builder;;
open Source_indexed_env;;
open Source_cached_separable_twins;;
open Source_split_install;;
open Source_table_records;;
open Source_fueled_run;;
let SOURCE_PUB_ACQUIRE = new_definition
 `source_pubAcquire fuel mode exclusive key pins ds B slots vis noMark n actor k h es answer h' <=>
   (?q.source_pubPeek n h k=SOME q /\ es=[SourcePubRead k(SOME q)] /\ answer=INR(SOME q) /\ h'=h) \/
   (?before after h1 h2 q.source_pubPeek n h k=NONE /\
    source_pubRun fuel mode exclusive key pins ds B slots vis noMark n before h h1 /\
    source_pubStep fuel mode exclusive key pins ds B slots vis noMark n(SourcePubTake actor k T)h1 h2 /\
    source_pubRun fuel mode exclusive key pins ds B slots vis noMark n after h2 h' /\
    source_pubOwner(h' k)=SOME actor /\ source_pubPeek n h' k=SOME q /\
    es=CONS(SourcePubRead k NONE)(APPEND before(CONS(SourcePubTake actor k T)
     (APPEND after[SourcePubReturn actor k q]))) /\
    answer=INR(SOME q)) \/
   (?before after h1 h2 q.source_pubPeek n h k=NONE /\
    source_pubRun fuel mode exclusive key pins ds B slots vis noMark n before h h1 /\
    source_pubStep fuel mode exclusive key pins ds B slots vis noMark n(SourcePubTake actor k F)h1 h2 /\
    source_pubRun fuel mode exclusive key pins ds B slots vis noMark n after h2 h' /\
    source_pubPeek n h' k=SOME q /\
    es=CONS(SourcePubRead k NONE)(APPEND before
     (CONS(SourcePubTake actor k F)(APPEND after[SourcePubRead k(SOME q)]))) /\
    answer=INR(SOME q)) \/
   (~(k<n) /\ es=[SourcePubRead k NONE;SourcePubTake actor k F] /\ answer=INR NONE /\ h'=h) \/
   (?prefix ioError.source_pubRun fuel mode exclusive key pins ds B slots vis noMark n prefix h h' /\
    es=APPEND prefix[SourcePubThrow ioError] /\ answer=INL ioError)`;;
let SOURCE_PUB_ACQUIRE_RUN = prove
 (`!fuel mode exclusive key pins ds B slots vis noMark n actor k h es answer h'.
   source_pubAcquire fuel mode exclusive key pins ds B slots vis noMark n actor k h es(INR answer)h' ==>
   source_pubRun fuel mode exclusive key pins ds B slots vis noMark n es h h'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PUB_ACQUIRE;distinctness "sum";injectivity "sum"] THEN
  STRIP_TAC THEN REPEAT(FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[SOURCE_PUB_RUN_APPEND;SOURCE_PUB_RUN] THEN
  ASM_MESON_TAC[SOURCE_PUB_STEP;SOURCE_PUB_PEEK]);;
let SOURCE_PUB_ACQUIRE_WELL = prove
 (`!fuel mode exclusive key pins ds B slots vis noMark n actor k h es answer h'.
   source_pubWell fuel mode exclusive key pins ds B slots vis h /\
   source_pubAcquire fuel mode exclusive key pins ds B slots vis noMark n actor k h es answer h' ==>
   source_pubWell fuel mode exclusive key pins ds B slots vis h'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PUB_ACQUIRE] THEN
  MESON_TAC[SOURCE_PUB_STEP_WELL;SOURCE_PUB_RUN_WELL]);;
let SOURCE_PUB_ACQUIRE_PACKET = prove
 (`!fuel mode exclusive key pins ds B slots vis noMark n actor k h es q h'.
   source_pubWell fuel mode exclusive key pins ds B slots vis h /\
   source_pubAcquire fuel mode exclusive key pins ds B slots vis noMark n actor k h es(INR(SOME q))h' ==>
   q=source_pubPacket fuel mode exclusive key pins ds B slots vis k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PUB_ACQUIRE;injectivity "sum";
    injectivity "option";distinctness "sum";distinctness "option"] THEN
  MESON_TAC[SOURCE_PUB_STEP_WELL;SOURCE_PUB_RUN_WELL;SOURCE_PUB_PEEK_PROVENANCE]);;
let source_pub_commit_failure_INDUCT,source_pub_commit_failure_RECURSION = define_type
 "source_pub_commit_failure = SourceCommitWorker source_error num | SourceCommitCounter num num | SourceCommitNoResult num num | SourceCommitWrongKey num num num | SourceCommitSlots num num | SourceCommitPin num num | SourceCommitMissingRecord num num | SourceCommitIO num";;
let SOURCE_PUB_DECIDE = new_definition
 `source_pubDecide fuel mode exclusive key pins ds k(i,fe,pending)answer=
   match answer with
    NONE -> INL(SourceCommitNoResult k i)
    | SOME(k',result,good) ->
     if ~(k'=k) then INL(SourceCommitWrongKey k k' i)
     else if good then
      (match result with SourcePubMissing -> INL(SourceCommitMissingRecord k i)
       | SourcePubResult(INL err) -> INL(SourceCommitWorker err i)
       | SourcePubResult(INR(cs,Q,group)) ->
        INR(SUC i,source_indexedDelta fe cs Q,
         source_indexedPushPending pending i(source_indexedVisible fe)group))
     else if source_andPinOk(EL k ds) then INL(SourceCommitSlots k i)
     else match source_actualCachedIndexedInstallDecl fuel mode exclusive key pins(i,fe,pending)(EL k ds) with
      INL(err,pos) -> INL(SourceCommitWorker err pos)
      | INR out -> INL(SourceCommitPin k i)`;;
let SOURCE_PUB_DECIDE_SUCCESS = prove
 (`!fuel mode exclusive key pins ds k i fe pending answer out.
   source_pubDecide fuel mode exclusive key pins ds k(i,fe,pending)answer=INR out <=>
   ?cs Q group.answer=SOME(k,SourcePubResult(INR(cs,Q,group)),T) /\
    out=(SUC i,source_indexedDelta fe cs Q,
      source_indexedPushPending pending i(source_indexedVisible fe)group)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PUB_DECIDE] THEN
  STRUCT_CASES_TAC(ISPEC `answer:source_pub_packet option`(cases "option")) THEN
  REWRITE_TAC[distinctness "sum";distinctness "option"] THEN
  MP_TAC(ISPEC `a:source_pub_packet`PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `k':num`(X_CHOOSE_THEN `rb:source_pub_result#bool` SUBST_ALL_TAC)) THEN
  MP_TAC(ISPEC `rb:source_pub_result#bool`PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `result:source_pub_result`(X_CHOOSE_THEN `good:bool` SUBST_ALL_TAC)) THEN
  REWRITE_TAC[] THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "sum";
    injectivity "option";PAIR_EQ]) THEN
  TRY(STRUCT_CASES_TAC(ISPEC `result:source_pub_result`(cases "source_pub_result")) THEN
    REWRITE_TAC[distinctness "source_pub_result";injectivity "source_pub_result"]) THEN
  TRY(STRUCT_CASES_TAC(ISPEC
    `source_actualCachedIndexedInstallDecl fuel mode exclusive key pins(i,fe,pending)(EL k ds)`(cases "sum")) THEN
    REWRITE_TAC[distinctness "sum"] THEN MESON_TAC[PAIR]) THEN
  TRY(STRUCT_CASES_TAC(ISPEC
    `a:source_error+(constant_info list#source_proj_table list#source_split_group option)`(cases "sum")) THEN
    REWRITE_TAC[distinctness "sum";injectivity "sum"] THEN MESON_TAC[PAIR]) THEN
  ASM_MESON_TAC[PAIR]);;
let source_pub_control_rules,source_pub_control_induct,source_pub_control_cases = new_inductive_definition
 `(!fuel mode exclusive key pins ds B slots vis noMark size actor k p h.
   LENGTH ds<=k ==>
   source_pubControl fuel mode exclusive key pins ds B slots vis noMark size actor 0 k p h [] (INR p) h) /\
  (!fuel mode exclusive key pins ds B slots vis noMark size actor k i fe pending h.
   k<LENGTH ds /\ ~(k<LENGTH vis /\ EL k vis=source_indexedVisible fe) ==>
   source_pubControl fuel mode exclusive key pins ds B slots vis noMark size actor 0 k
    (i,fe,pending)h[](INL(SourceCommitCounter k i))h) /\
  (!fuel mode exclusive key pins ds B slots vis noMark size actor k i fe pending h es ioError h'.
   k<LENGTH ds /\ k<LENGTH vis /\ EL k vis=source_indexedVisible fe /\
   source_pubAcquire fuel mode exclusive key pins ds B slots vis noMark size actor k h es(INL ioError)h' ==>
   source_pubControl fuel mode exclusive key pins ds B slots vis noMark size actor 0 k
    (i,fe,pending)h es(INL(SourceCommitIO ioError))h') /\
  (!fuel mode exclusive key pins ds B slots vis noMark size actor k i fe pending h es q h' err.
   k<LENGTH ds /\ k<LENGTH vis /\ EL k vis=source_indexedVisible fe /\
   source_pubAcquire fuel mode exclusive key pins ds B slots vis noMark size actor k h es(INR q)h' /\
   source_pubDecide fuel mode exclusive key pins ds k(i,fe,pending)q=INL err ==>
   source_pubControl fuel mode exclusive key pins ds B slots vis noMark size actor 0 k
    (i,fe,pending)h es(INL err)h') /\
  (!fuel mode exclusive key pins ds B slots vis noMark size actor count k i fe pending h es q mid next rest out h'.
   k<LENGTH ds /\ k<LENGTH vis /\ EL k vis=source_indexedVisible fe /\
   source_pubAcquire fuel mode exclusive key pins ds B slots vis noMark size actor k h es(INR q)mid /\
   source_pubDecide fuel mode exclusive key pins ds k(i,fe,pending)q=INR next /\
   source_pubControl fuel mode exclusive key pins ds B slots vis noMark size actor count(SUC k)
    next mid rest out h' ==>
   source_pubControl fuel mode exclusive key pins ds B slots vis noMark size actor(SUC count)k
    (i,fe,pending)h(APPEND es rest)out h')`;;
let SOURCE_PUB_CONTROL_ZERO_OK = prove
 (`!fuel mode exclusive key pins ds B slots vis noMark size actor k p h es out h'.
   source_pubControl fuel mode exclusive key pins ds B slots vis noMark size actor 0 k p h es(INR out)h' <=>
   LENGTH ds<=k /\ out=p /\ es=[] /\ h'=h`,
  REWRITE_TAC[source_pub_control_cases;NOT_SUC;distinctness "sum";injectivity "sum"] THEN MESON_TAC[]);;
let SOURCE_PUB_CONTROL_SUC_OK = prove
 (`!fuel mode exclusive key pins ds B slots vis noMark size actor count k i fe pending h es out h'.
   source_pubControl fuel mode exclusive key pins ds B slots vis noMark size actor(SUC count)k
    (i,fe,pending)h es(INR out)h' <=>
   k<LENGTH ds /\ k<LENGTH vis /\ EL k vis=source_indexedVisible fe /\
   ?front q mid next rest.
    source_pubAcquire fuel mode exclusive key pins ds B slots vis noMark size actor k h front(INR q)mid /\
    source_pubDecide fuel mode exclusive key pins ds k(i,fe,pending)q=INR next /\
    source_pubControl fuel mode exclusive key pins ds B slots vis noMark size actor count(SUC k)
     next mid rest(INR out)h' /\ es=APPEND front rest`,
  REWRITE_TAC[source_pub_control_cases;NOT_SUC;SUC_INJ;PAIR_EQ;distinctness "sum";injectivity "sum"] THEN
  MESON_TAC[]);;
let SOURCE_PUB_CONTROL_COMMITTED = prove
 (`!count fuel mode exclusive key pins ds B slots vis noMark size actor k i fe pending h es out h'.
   source_pubWell fuel mode exclusive key pins ds B slots vis h /\
   source_pubControl fuel mode exclusive key pins ds B slots vis noMark size actor count k
    (i,fe,pending)h es(INR out)h' ==>
   source_actualCachedCommitted fuel mode exclusive key pins ds B slots vis count k(i,fe,pending)out`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_PUB_CONTROL_ZERO_OK;SOURCE_ACTUAL_CACHED_COMMITTED_ZERO] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PUB_CONTROL_SUC_OK] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `front:source_pub_event list`(X_CHOOSE_THEN `q:source_pub_packet option`
     (X_CHOOSE_THEN `mid:num->source_pub_cell`
      (X_CHOOSE_THEN `next:num#source_indexed_env#source_split_pending list`
       (X_CHOOSE_THEN `rest:source_pub_event list` STRIP_ASSUME_TAC))))))))) THEN
  UNDISCH_TAC `source_pubDecide fuel mode exclusive key pins ds k(i,fe,pending)q=INR next` THEN
  REWRITE_TAC[SOURCE_PUB_DECIDE_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `cs:constant_info list`(X_CHOOSE_THEN `Q:source_proj_table list`
    (X_CHOOSE_THEN `group:source_split_group option` STRIP_ASSUME_TAC))) THEN
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_COMMITTED_SUCCESSOR] THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC
   [`cs:constant_info list`;`Q:source_proj_table list`;`group:source_split_group option`] THEN
  ASM_MESON_TAC[SOURCE_PUB_ACQUIRE_WELL;SOURCE_PUB_ACQUIRE_PACKET;SOURCE_PUB_PACKET_SUCCESS]);;
let SOURCE_PUB_CONTROL_RUN = prove
 (`!count fuel mode exclusive key pins ds B slots vis noMark size actor k p h es out h'.
   source_pubControl fuel mode exclusive key pins ds B slots vis noMark size actor count k p h es(INR out)h' ==>
   source_pubRun fuel mode exclusive key pins ds B slots vis noMark size es h h'`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_PUB_CONTROL_ZERO_OK;SOURCE_PUB_RUN] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `?i fe pending.p=(i,fe,pending)` STRIP_ASSUME_TAC THENL
   [MESON_TAC[PAIR];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_PUB_CONTROL_SUC_OK] THEN
  MESON_TAC[SOURCE_PUB_ACQUIRE_RUN;SOURCE_PUB_RUN_APPEND]);;
let SOURCE_PUB_CONTROL_FUELED = prove
 (`!fuel mode exclusive key pins ds pred offs buckets shardIds pick vis noMark size actor es h j final pending.
   let B=source_frozenBaseGet pick(MAP(source_frozenBuildShard pred offs buckets)shardIds) in
   let slots=source_pubSnapshot size h in
   source_pubControl fuel mode exclusive key pins ds B slots vis noMark size actor(LENGTH ds)0
    (0,source_indexedMake source_fullEmpty,[])source_pubEmpty es(INR(j,final,pending))h /\
   source_actualCachedPendingList pending fuel mode exclusive key final=INR T ==>
   source_fueledRun mode pins ds source_fullEmpty(source_indexedEnv final)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`fuel:num`;`mode:source_mode`;`exclusive:kexpr->bool`;`key:kexpr->num->num`;`pins:nat_pin_set list`;
    `ds:kdeclaration list`;`pred:(kname#num#num)list`;`offs:num list`;`buckets:num list list list`;
    `shardIds:num list`;`pick:kname->num`;`source_pubSnapshot size h`;`vis:num list`;
    `j:num`;`final:source_indexed_env`;`pending:source_split_pending list`]
   (REWRITE_RULE[LET_DEF;LET_END_DEF]SOURCE_ACTUAL_CACHED_COMMITTED_FUELED)) THEN
  ASM_MESON_TAC[SOURCE_PUB_CONTROL_COMMITTED;SOURCE_PUB_EMPTY_WELL]);;
let source_actual_cached_publication_control_theorems=[
 "SOURCE_PUB_ACQUIRE_RUN",SOURCE_PUB_ACQUIRE_RUN;
 "SOURCE_PUB_ACQUIRE_WELL",SOURCE_PUB_ACQUIRE_WELL;
 "SOURCE_PUB_ACQUIRE_PACKET",SOURCE_PUB_ACQUIRE_PACKET;
 "SOURCE_PUB_DECIDE_SUCCESS",SOURCE_PUB_DECIDE_SUCCESS;
 "SOURCE_PUB_CONTROL_ZERO_OK",SOURCE_PUB_CONTROL_ZERO_OK;
 "SOURCE_PUB_CONTROL_SUC_OK",SOURCE_PUB_CONTROL_SUC_OK;
 "SOURCE_PUB_CONTROL_COMMITTED",SOURCE_PUB_CONTROL_COMMITTED;
 "SOURCE_PUB_CONTROL_RUN",SOURCE_PUB_CONTROL_RUN;
 "SOURCE_PUB_CONTROL_FUELED",SOURCE_PUB_CONTROL_FUELED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED PUBLICATION CONTROL VERIFIED] %s\n%!" name)source_actual_cached_publication_control_theorems;;
