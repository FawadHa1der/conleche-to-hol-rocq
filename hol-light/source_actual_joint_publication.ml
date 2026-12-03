(* Joint packet/promise control. Normal installers and cleanup invoke
   the same concrete resolver machine. Publication occurs at its actual
   first store; goodB remains blocked until that resolve call returns.
   The worker evaluator still uses the immutable slot denotation: its
   complete dynamic cached-body translation is a separate next obligation. *)
open Con_leche;;
open Source_actual_cached_publication;;
open Source_actual_cached_publication_control;;
open Source_indexed_frozen_builder;;
open Source_indexed_env;;
open Source_fueled_run;;
open Source_actual_promise_protocol;;
open Source_actual_promise_force;;
open Source_actual_promise_base_reads;;
let source_joint_job_INDUCT,source_joint_job_RECURSION = define_type
 "source_joint_job = SourceJointInstall num source_pub_result | SourceJointCleanup num (source_promise_payload option)";;
let source_joint_state_INDUCT,source_joint_state_RECURSION = define_type
 "source_joint_state = SourceJointState (num->source_pub_cell) source_force_state (num->source_joint_job option)";;
let SOURCE_JOINT_HEAP = new_recursive_definition source_joint_state_RECURSION
 `!heap forces jobs.source_jointHeap(SourceJointState heap forces jobs)=heap`;;
let SOURCE_JOINT_FORCES = new_recursive_definition source_joint_state_RECURSION
 `!heap forces jobs.source_jointForces(SourceJointState heap forces jobs)=forces`;;
let SOURCE_JOINT_JOBS = new_recursive_definition source_joint_state_RECURSION
 `!heap forces jobs.source_jointJobs(SourceJointState heap forces jobs)=jobs`;;
let SOURCE_JOINT_INITIAL = new_definition
 `source_jointInitial=SourceJointState source_pubEmpty source_forceInitial(\actor.NONE)`;;
let SOURCE_JOINT_DATA_ALLOWED = new_recursive_definition source_pub_event_RECURSION
 `(!jobs actor k answer.source_jointDataAllowed jobs(SourcePubTake actor k answer) <=> jobs actor=NONE) /\
  (!jobs actor k.source_jointDataAllowed jobs(SourcePubEvaluate actor k) <=> jobs actor=NONE) /\
  (!jobs actor k.source_jointDataAllowed jobs(SourcePubMarkResult actor k) <=> jobs actor=NONE) /\
  (!jobs actor k.source_jointDataAllowed jobs(SourcePubMarkSlot actor k) <=> jobs actor=NONE) /\
  (!jobs actor k.source_jointDataAllowed jobs(SourcePubNoMark actor k) <=> jobs actor=NONE) /\
  (!jobs actor k.source_jointDataAllowed jobs(SourcePubCheck actor k) <=> jobs actor=NONE) /\
  (!jobs actor k.source_jointDataAllowed jobs(SourcePubStore actor k) <=> jobs actor=NONE) /\
  (!jobs actor k q.source_jointDataAllowed jobs(SourcePubReturn actor k q) <=> jobs actor=NONE) /\
  (!jobs k q.source_jointDataAllowed jobs(SourcePubRead k q) <=> T) /\
  (!jobs actor k.source_jointDataAllowed jobs(SourcePubResolveSlot actor k) <=> F) /\
  (!jobs k.source_jointDataAllowed jobs(SourcePubCancel k) <=> F) /\
  (!jobs k value.source_jointDataAllowed jobs(SourcePubForce k value) <=> F) /\
  (!jobs err.source_jointDataAllowed jobs(SourcePubThrow err) <=> F)`;;
let SOURCE_JOINT_FORCE_ACTOR = new_recursive_definition source_force_command_RECURSION
 `(!pc.source_jointForceActor(SourceForcePromise pc)=NONE) /\
  (!actor k.source_jointForceActor(SourceForceInvoke actor k)=SOME actor) /\
  (!actor k answer.source_jointForceActor(SourceForceClaim actor k answer)=SOME actor) /\
  (!actor k value.source_jointForceActor(SourceForceGet actor k value)=SOME actor) /\
  (!actor k.source_jointForceActor(SourceForceTaskWait actor k)=SOME actor) /\
  (!actor k.source_jointForceActor(SourceForceSyncPanic actor k)=SOME actor) /\
  (!actor k value.source_jointForceActor(SourceForceMarkValue actor k value)=SOME actor) /\
  (!actor k value.source_jointForceActor(SourceForceCacheStore actor k value)=SOME actor) /\
  (!actor k.source_jointForceActor(SourceForceYield actor k)=SOME actor) /\
  (!actor k value.source_jointForceActor(SourceForceCached actor k value)=SOME actor) /\
  (!actor k value.source_jointForceActor(SourceForceReturned actor k value)=SOME actor)`;;
let source_joint_command_INDUCT,source_joint_command_RECURSION = define_type
 "source_joint_command = SourceJointData source_pub_event | SourceJointBeginInstall num num | SourceJointBeginCleanup num num (source_promise_payload option) | SourceJointAdvance num source_promise_event | SourceJointFinish num | SourceJointForce source_force_command";;
let SOURCE_JOINT_STEP = new_definition
 `source_jointStep fuel mode exclusive key pins ds B slots vis noMark n sync command s emitted out <=>
  (?event h.source_jointDataAllowed(source_jointJobs s)event /\ command=SourceJointData event /\
   source_pubStep fuel mode exclusive key pins ds B slots vis noMark n event(source_jointHeap s)h /\
   emitted=[event] /\ out=SourceJointState h(source_jointForces s)(source_jointJobs s)) \/
  (?actor k r forces.k<n /\ source_jointJobs s actor=NONE /\ command=SourceJointBeginInstall actor k /\
   source_pubOwner(source_jointHeap s k)=SOME actor /\ source_pubPhase(source_jointHeap s k)=4 /\
   source_pubValue(source_jointHeap s k)=SOME r /\
   source_forceStep n sync(SourceForcePromise(SourcePromiseInvoke actor k(SOME(source_pubSlotOfResult r))))
    (source_jointForces s)forces /\ emitted=[] /\
   out=SourceJointState(source_jointHeap s)forces
    (source_promiseReplace(source_jointJobs s)actor(SOME(SourceJointInstall k r)))) \/
  (?actor k value forces.k<n /\ source_jointJobs s actor=NONE /\
   (value=NONE \/ value=SOME([],[])) /\ command=SourceJointBeginCleanup actor k value /\
   source_forceStep n sync(SourceForcePromise(SourcePromiseInvoke actor k value))(source_jointForces s)forces /\
   emitted=[] /\ out=SourceJointState(source_jointHeap s)forces
    (source_promiseReplace(source_jointJobs s)actor(SOME(SourceJointCleanup k value)))) \/
  (?actor event job forces h.command=SourceJointAdvance actor event /\ source_jointJobs s actor=SOME job /\
   source_forceStep n sync(SourceForcePromise(SourcePromiseTick actor event))(source_jointForces s)forces /\
   ((event=SourcePromiseSilent /\ h=source_jointHeap s /\ emitted=[]) \/
    (?k value.event=SourcePromiseIgnored k value /\ h=source_jointHeap s /\ emitted=[]) \/
    (?k r.job=SourceJointInstall k r /\ event=SourcePromisePublished k(SOME(source_pubSlotOfResult r)) /\
     source_pubStep fuel mode exclusive key pins ds B slots vis noMark n
      (SourcePubResolveSlot actor k)(source_jointHeap s)h /\ emitted=[SourcePubResolveSlot actor k]) \/
    (?k value.job=SourceJointCleanup k value /\ (value=NONE \/ value=SOME([],[])) /\
     event=SourcePromisePublished k value /\
     source_pubStep fuel mode exclusive key pins ds B slots vis noMark n
      (SourcePubCancel k)(source_jointHeap s)h /\ emitted=[SourcePubCancel k])) /\
   out=SourceJointState h forces(source_jointJobs s)) \/
  (?actor job h.command=SourceJointFinish actor /\ source_jointJobs s actor=SOME job /\
   source_promiseThreads(source_forcePromises(source_jointForces s))actor=SourcePromiseDone /\
   ((?k r.job=SourceJointInstall k r /\
     ((source_pubPhase(source_jointHeap s k)=4 /\
       source_pubStep fuel mode exclusive key pins ds B slots vis noMark n
        (SourcePubResolveSlot actor k)(source_jointHeap s)h /\ emitted=[SourcePubResolveSlot actor k]) \/
      (source_pubPhase(source_jointHeap s k)=5 /\ h=source_jointHeap s /\ emitted=[]))) \/
    (?k value.job=SourceJointCleanup k value /\ h=source_jointHeap s /\ emitted=[])) /\
   out=SourceJointState h(source_jointForces s)(source_promiseReplace(source_jointJobs s)actor NONE)) \/
  (?fc actor forces h.command=SourceJointForce fc /\ source_jointForceActor fc=SOME actor /\
   source_jointJobs s actor=NONE /\ source_forceStep n sync fc(source_jointForces s)forces /\
   ((?k value.fc=SourceForceReturned actor k value /\
      source_pubStep fuel mode exclusive key pins ds B slots vis noMark n
       (SourcePubForce k value)(source_jointHeap s)h /\ emitted=[SourcePubForce k value]) \/
    ((~(?k value.fc=SourceForceReturned actor k value)) /\ h=source_jointHeap s /\ emitted=[])) /\
   out=SourceJointState h forces(source_jointJobs s))`;;
let SOURCE_JOINT_RUN = new_recursive_definition list_RECURSION
 `(!fuel mode exclusive key pins ds B slots vis noMark n sync s emitted out.
   source_jointRun fuel mode exclusive key pins ds B slots vis noMark n sync [] s emitted out <=>
   emitted=[] /\ out=s) /\
  (!command rest fuel mode exclusive key pins ds B slots vis noMark n sync s emitted out.
   source_jointRun fuel mode exclusive key pins ds B slots vis noMark n sync(CONS command rest)s emitted out <=>
   ?first tail mid.source_jointStep fuel mode exclusive key pins ds B slots vis noMark n sync command s first mid /\
    source_jointRun fuel mode exclusive key pins ds B slots vis noMark n sync rest mid tail out /\
    emitted=APPEND first tail)`;;
let SOURCE_JOINT_VIEW = new_definition
 `source_jointView s <=> !k.source_pubPromise(source_jointHeap s k)=
   source_promiseRead(source_forcePromises(source_jointForces s))k`;;
let SOURCE_PROMISE_ACTIVE_CALL = new_definition
 `source_promiseActiveCall promise actor k value <=>
   source_promiseThreads promise actor=SourcePromiseFast k value \/
   source_promiseThreads promise actor=SourcePromiseWaiting k value \/
   source_promiseThreads promise actor=SourcePromiseChecking k value \/
   source_promiseThreads promise actor=SourcePromisePublishing k value \/
   ((source_promiseThreads promise actor=SourcePromiseUnlocking \/
     source_promiseThreads promise actor=SourcePromiseDone) /\ ~(source_promiseCells promise k=NONE))`;;
let SOURCE_JOINT_JOB_CALL = new_recursive_definition source_joint_job_RECURSION
 `(!promise actor k r.source_jointJobCall promise actor(SourceJointInstall k r) <=>
    source_promiseActiveCall promise actor k(SOME(source_pubSlotOfResult r))) /\
  (!promise actor k value.source_jointJobCall promise actor(SourceJointCleanup k value) <=>
    source_promiseActiveCall promise actor k value)`;;
let SOURCE_JOINT_NATIVE_JOBS = new_definition
 `source_jointNativeJobs s <=> !actor job.source_jointJobs s actor=SOME job ==>
   source_jointJobCall(source_forcePromises(source_jointForces s))actor job /\
   (match job with SourceJointCleanup k value -> T | SourceJointInstall k r ->
    source_pubOwner(source_jointHeap s k)=SOME actor /\ source_pubValue(source_jointHeap s k)=SOME r /\
    (source_pubPhase(source_jointHeap s k)=4 \/ source_pubPhase(source_jointHeap s k)=5))`;;
let SOURCE_JOINT_GOOD = new_definition
 `source_jointGood fuel mode exclusive key pins ds B slots vis s <=>
   source_forceGood(source_jointForces s) /\
   source_pubWell fuel mode exclusive key pins ds B slots vis(source_jointHeap s) /\
   source_jointView s /\ source_jointNativeJobs s`;;
let SOURCE_JOINT_INITIAL_GOOD = prove
 (`!fuel mode exclusive key pins ds B slots vis.
   source_jointGood fuel mode exclusive key pins ds B slots vis source_jointInitial`,
  REWRITE_TAC[SOURCE_JOINT_GOOD;SOURCE_JOINT_INITIAL;SOURCE_JOINT_FORCES;SOURCE_JOINT_HEAP;
   SOURCE_FORCE_INITIAL_GOOD;SOURCE_PUB_EMPTY_WELL;SOURCE_JOINT_VIEW;SOURCE_PUB_EMPTY;
   SOURCE_PUB_PROMISE;SOURCE_FORCE_INITIAL;SOURCE_FORCE_PROMISES;SOURCE_PROMISE_READ;
   SOURCE_PROMISE_INITIAL;SOURCE_PROMISE_CELLS;SOURCE_JOINT_NATIVE_JOBS;
   SOURCE_JOINT_JOBS;distinctness "option"]);;
let SOURCE_JOINT_STEP_PROJECTION = prove
 (`!fuel mode exclusive key pins ds B slots vis noMark n sync command s emitted out.
   source_jointStep fuel mode exclusive key pins ds B slots vis noMark n sync command s emitted out ==>
   source_pubRun fuel mode exclusive key pins ds B slots vis noMark n emitted
    (source_jointHeap s)(source_jointHeap out)`,
  REWRITE_TAC[SOURCE_JOINT_STEP] THEN
  MESON_TAC[SOURCE_JOINT_HEAP;SOURCE_PUB_RUN]);;
let SOURCE_JOINT_RUN_PROJECTION = prove
 (`!commands fuel mode exclusive key pins ds B slots vis noMark n sync s emitted out.
   source_jointRun fuel mode exclusive key pins ds B slots vis noMark n sync commands s emitted out ==>
   source_pubRun fuel mode exclusive key pins ds B slots vis noMark n emitted
    (source_jointHeap s)(source_jointHeap out)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_JOINT_RUN] THEN
  ASM_MESON_TAC[SOURCE_JOINT_STEP_PROJECTION;SOURCE_PUB_RUN;SOURCE_PUB_RUN_APPEND]);;
let SOURCE_JOINT_RUNNING_BLOCKS_CHECK = prove
 (`!fuel mode exclusive key pins ds B slots vis noMark n sync actor k s emitted out job.
   source_jointJobs s actor=SOME job ==>
   ~source_jointStep fuel mode exclusive key pins ds B slots vis noMark n sync
    (SourceJointData(SourcePubCheck actor k))s emitted out`,
  REWRITE_TAC[SOURCE_JOINT_STEP;distinctness "source_joint_command";injectivity "source_joint_command";
   SOURCE_JOINT_DATA_ALLOWED] THEN MESON_TAC[distinctness "option"]);;
let SOURCE_PROMISE_INVOKE_ACTIVE = prove
 (`!before actor k value after.source_promiseInvoke actor k value before=SOME after ==>
   source_promiseActiveCall after actor k value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROMISE_INVOKE] THEN
  COND_CASES_TAC THEN REWRITE_TAC[distinctness "option";injectivity "option"] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[SOURCE_PROMISE_ACTIVE_CALL;SOURCE_PROMISE_UPDATE;
   SOURCE_PROMISE_CHANGE;SOURCE_PROMISE_THREADS;SOURCE_PROMISE_REPLACE]);;
let SOURCE_PROMISE_TICK_ACTIVE = prove
 (`!before actor k value after event.source_promiseGood before /\
   source_promiseActiveCall before actor k value /\ source_promiseTick actor before=SOME(after,event) ==>
   source_promiseActiveCall after actor k value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROMISE_ACTIVE_CALL;SOURCE_PROMISE_TICK] THEN
  STRIP_TAC THEN REPEAT(FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  ASM_MESON_TAC[SOURCE_PROMISE_ACTIVE_CALL;SOURCE_PROMISE_UPDATE;SOURCE_PROMISE_CHANGE;
   SOURCE_PROMISE_THREADS;SOURCE_PROMISE_CELLS;SOURCE_PROMISE_REPLACE;SOURCE_PROMISE_GOOD;
   distinctness "option";injectivity "option";PAIR_EQ;distinctness "source_promise_phase"]);;
let SOURCE_PROMISE_FOREIGN_ACTIVE = prove
 (`!before actor other k value after command.
   source_promiseGood before /\ source_promiseActiveCall before other k value /\ ~(other=actor) /\
   ((?key raw.command=SourcePromiseInvoke actor key raw) \/
    (?event.command=SourcePromiseTick actor event)) /\ source_promiseStep command before after ==>
   source_promiseActiveCall after other k value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROMISE_STEP;SOURCE_PROMISE_ACTIVE_CALL] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC)) THEN
  ASM_MESON_TAC[SOURCE_PROMISE_INVOKE;SOURCE_PROMISE_TICK;SOURCE_PROMISE_UPDATE;SOURCE_PROMISE_CHANGE;
   SOURCE_PROMISE_THREADS;SOURCE_PROMISE_REPLACE;SOURCE_PROMISE_STEP_GOOD;
   distinctness "source_promise_command";injectivity "source_promise_command";
   distinctness "option";injectivity "option";PAIR_EQ]);;
let SOURCE_JOINT_NONPROMISE_FRAME = prove
 (`!n sync command before after actor.source_jointForceActor command=SOME actor /\
   source_forceStep n sync command before after ==>
   source_forcePromises after=source_forcePromises before`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FORCE_STEP] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[SOURCE_JOINT_FORCE_ACTOR;distinctness "option";
   SOURCE_FORCE_UPDATE;SOURCE_FORCE_PROMISES] THEN ASM_MESON_TAC[distinctness "option"]);;
let SOURCE_JOINT_FINISH_RESOLVED = prove
 (`!s actor k r.source_jointNativeJobs s /\ source_jointJobs s actor=SOME(SourceJointInstall k r) /\
   source_promiseThreads(source_forcePromises(source_jointForces s))actor=SourcePromiseDone ==>
   ?value.source_promiseRead(source_forcePromises(source_jointForces s))k=SOME value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_JOINT_NATIVE_JOBS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(source_promiseCells(source_forcePromises(source_jointForces s))k=NONE)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_JOINT_JOB_CALL;SOURCE_PROMISE_ACTIVE_CALL;distinctness "source_promise_phase"];
    REWRITE_TAC[SOURCE_PROMISE_READ_RESOLVED] THEN ASM_MESON_TAC[cases "option"]]);;
let SOURCE_JOINT_DATA_PROMISE_FRAME = prove
 (`!fuel mode exclusive key pins ds B slots vis noMark n jobs event h out.
   source_jointDataAllowed jobs event /\
   source_pubStep fuel mode exclusive key pins ds B slots vis noMark n event h out ==>
   !index.source_pubPromise(out index)=source_pubPromise(h index)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PUB_STEP] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[SOURCE_JOINT_DATA_ALLOWED;SOURCE_PUB_PUT;SOURCE_PUB_PROMISE] THEN
  REPEAT GEN_TAC THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_PUB_PROMISE]) THEN
  ASM_MESON_TAC[SOURCE_JOINT_DATA_ALLOWED]);;
let SOURCE_JOINT_STEP_NATIVE_JOBS = prove
 (`!fuel mode exclusive key pins ds B slots vis noMark n sync command s emitted out.
   source_forceGood(source_jointForces s) /\ source_jointNativeJobs s /\
   source_jointStep fuel mode exclusive key pins ds B slots vis noMark n sync command s emitted out ==>
   source_jointNativeJobs out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_JOINT_STEP] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[SOURCE_JOINT_NATIVE_JOBS;SOURCE_JOINT_JOBS;SOURCE_JOINT_HEAP;
   SOURCE_JOINT_FORCES;SOURCE_PROMISE_REPLACE] THEN
  REPEAT GEN_TAC THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option";
   injectivity "option"]) THEN
  ASM_MESON_TAC[SOURCE_JOINT_NATIVE_JOBS;SOURCE_JOINT_JOB_CALL;SOURCE_FORCE_STEP;
   SOURCE_JOINT_NONPROMISE_FRAME;SOURCE_PROMISE_INVOKE_ACTIVE;SOURCE_PROMISE_TICK_ACTIVE;
   SOURCE_PROMISE_FOREIGN_ACTIVE;SOURCE_PROMISE_STEP;SOURCE_FORCE_GOOD;SOURCE_FORCE_PROMISES;
   SOURCE_JOINT_DATA_ALLOWED;SOURCE_PUB_STEP;SOURCE_PUB_OWNER;SOURCE_PUB_PHASE;SOURCE_PUB_VALUE;
   SOURCE_PUB_PUT;SOURCE_PROMISE_REPLACE;distinctness "option";injectivity "option"]);;
let SOURCE_JOINT_STEP_VIEW = prove
 (`!fuel mode exclusive key pins ds B slots vis noMark n sync command s emitted out.
   source_forceGood(source_jointForces s) /\ source_jointNativeJobs s /\ source_jointView s /\
   source_jointStep fuel mode exclusive key pins ds B slots vis noMark n sync command s emitted out ==>
   source_jointView out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_JOINT_STEP] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[SOURCE_JOINT_VIEW;SOURCE_JOINT_HEAP;SOURCE_JOINT_FORCES] THEN
  REPEAT GEN_TAC THEN
  ASM_MESON_TAC[SOURCE_JOINT_VIEW;SOURCE_JOINT_NATIVE_JOBS;SOURCE_JOINT_JOB_CALL;
   SOURCE_JOINT_DATA_PROMISE_FRAME;SOURCE_JOINT_NONPROMISE_FRAME;SOURCE_JOINT_FINISH_RESOLVED;
   SOURCE_FORCE_STEP;SOURCE_FORCE_PROMISES;SOURCE_FORCE_GOOD;SOURCE_PROMISE_STEP;
   SOURCE_PROMISE_TICK_PUBLICATION_VIEW;SOURCE_PROMISE_INVOKE_PUBLICATION_VIEW;
   SOURCE_PUB_STEP;SOURCE_PUB_PUT;SOURCE_PUB_PROMISE;SOURCE_PUB_RESOLVE;
   distinctness "option";injectivity "option";distinctness "source_pub_event";
   injectivity "source_pub_event";distinctness "source_promise_command";
   injectivity "source_promise_command";PAIR_EQ]);;
let SOURCE_JOINT_STEP_GOOD = prove
 (`!fuel mode exclusive key pins ds B slots vis noMark n sync command s emitted out.
   source_jointGood fuel mode exclusive key pins ds B slots vis s /\
   source_jointStep fuel mode exclusive key pins ds B slots vis noMark n sync command s emitted out ==>
   source_jointGood fuel mode exclusive key pins ds B slots vis out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_JOINT_GOOD] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_forceGood(source_jointForces out)` ASSUME_TAC THENL
   [UNDISCH_TAC `source_jointStep fuel mode exclusive key pins ds B slots vis noMark n sync command s emitted out` THEN
    REWRITE_TAC[SOURCE_JOINT_STEP] THEN
    ASM_MESON_TAC[SOURCE_JOINT_FORCES;SOURCE_FORCE_STEP_GOOD];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_JOINT_STEP_PROJECTION;SOURCE_PUB_RUN_WELL;
   SOURCE_JOINT_STEP_NATIVE_JOBS;SOURCE_JOINT_STEP_VIEW]);;
let SOURCE_JOINT_RUN_GOOD = prove
 (`!commands fuel mode exclusive key pins ds B slots vis noMark n sync s emitted out.
   source_jointGood fuel mode exclusive key pins ds B slots vis s /\
   source_jointRun fuel mode exclusive key pins ds B slots vis noMark n sync commands s emitted out ==>
   source_jointGood fuel mode exclusive key pins ds B slots vis out`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_JOINT_RUN] THEN ASM_MESON_TAC[SOURCE_JOINT_STEP_GOOD]);;
let SOURCE_JOINT_SNAPSHOT_EQ = prove
 (`!n s.source_jointView s ==>
   source_pubSnapshot n(source_jointHeap s)=source_promiseSnapshot n(source_forcePromises(source_jointForces s))`,
  REWRITE_TAC[SOURCE_JOINT_VIEW;SOURCE_PUB_SNAPSHOT;SOURCE_PROMISE_SNAPSHOT] THEN
  REPEAT STRIP_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN ASM_REWRITE_TAC[]);;
let SOURCE_JOINT_INITIAL_SNAPSHOT = prove
 (`!fuel mode exclusive key pins ds B slots vis noMark n sync commands emitted out.
   source_jointRun fuel mode exclusive key pins ds B slots vis noMark n sync commands source_jointInitial emitted out ==>
   source_pubSnapshot n(source_jointHeap out)=source_promiseSnapshot n(source_forcePromises(source_jointForces out))`,
  MESON_TAC[SOURCE_JOINT_RUN_GOOD;SOURCE_JOINT_INITIAL_GOOD;SOURCE_JOINT_GOOD;SOURCE_JOINT_SNAPSHOT_EQ]);;
let SOURCE_JOINT_CONTROL_FUELED = prove
 (`!fuel mode exclusive key pins ds pred offs buckets shardIds pick vis noMark n sync actor commands emitted out j final pending.
   let B=source_frozenBaseGet pick(MAP(source_frozenBuildShard pred offs buckets)shardIds) in
   let slots=source_promiseSnapshot n(source_forcePromises(source_jointForces out)) in
   source_jointRun fuel mode exclusive key pins ds B slots vis noMark n sync commands source_jointInitial emitted out /\
   source_pubControl fuel mode exclusive key pins ds B slots vis noMark n actor(LENGTH ds)0
    (0,source_indexedMake source_fullEmpty,[])source_pubEmpty emitted(INR(j,final,pending))(source_jointHeap out) /\
   source_actualCachedPendingList pending fuel mode exclusive key final=INR T ==>
   source_fueledRun mode pins ds source_fullEmpty(source_indexedEnv final)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_pubSnapshot n(source_jointHeap out)=
    source_promiseSnapshot n(source_forcePromises(source_jointForces out))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_JOINT_INITIAL_SNAPSHOT];ALL_TAC] THEN
  MP_TAC(ISPECL[`fuel:num`;`mode:source_mode`;`exclusive:kexpr->bool`;`key:kexpr->num->num`;
   `pins:nat_pin_set list`;`ds:kdeclaration list`;`pred:(kname#num#num)list`;`offs:num list`;
   `buckets:num list list list`;`shardIds:num list`;`pick:kname->num`;`vis:num list`;`noMark:bool`;
   `n:num`;`actor:num`;`emitted:source_pub_event list`;`source_jointHeap out`;`j:num`;
   `final:source_indexed_env`;`pending:source_split_pending list`]
   (REWRITE_RULE[LET_DEF;LET_END_DEF]SOURCE_PUB_CONTROL_FUELED)) THEN ASM_REWRITE_TAC[]);;
let source_actual_joint_publication_theorems=[
 "SOURCE_JOINT_INITIAL_GOOD",SOURCE_JOINT_INITIAL_GOOD;
 "SOURCE_JOINT_STEP_PROJECTION",SOURCE_JOINT_STEP_PROJECTION;
 "SOURCE_JOINT_RUN_PROJECTION",SOURCE_JOINT_RUN_PROJECTION;
 "SOURCE_JOINT_RUNNING_BLOCKS_CHECK",SOURCE_JOINT_RUNNING_BLOCKS_CHECK;
 "SOURCE_PROMISE_INVOKE_ACTIVE",SOURCE_PROMISE_INVOKE_ACTIVE;
 "SOURCE_PROMISE_TICK_ACTIVE",SOURCE_PROMISE_TICK_ACTIVE;
 "SOURCE_PROMISE_FOREIGN_ACTIVE",SOURCE_PROMISE_FOREIGN_ACTIVE;
 "SOURCE_JOINT_NONPROMISE_FRAME",SOURCE_JOINT_NONPROMISE_FRAME;
 "SOURCE_JOINT_FINISH_RESOLVED",SOURCE_JOINT_FINISH_RESOLVED;
 "SOURCE_JOINT_DATA_PROMISE_FRAME",SOURCE_JOINT_DATA_PROMISE_FRAME;
 "SOURCE_JOINT_STEP_NATIVE_JOBS",SOURCE_JOINT_STEP_NATIVE_JOBS;
 "SOURCE_JOINT_STEP_VIEW",SOURCE_JOINT_STEP_VIEW;
 "SOURCE_JOINT_STEP_GOOD",SOURCE_JOINT_STEP_GOOD;
 "SOURCE_JOINT_RUN_GOOD",SOURCE_JOINT_RUN_GOOD;
 "SOURCE_JOINT_SNAPSHOT_EQ",SOURCE_JOINT_SNAPSHOT_EQ;
 "SOURCE_JOINT_INITIAL_SNAPSHOT",SOURCE_JOINT_INITIAL_SNAPSHOT;
 "SOURCE_JOINT_CONTROL_FUELED",SOURCE_JOINT_CONTROL_FUELED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL JOINT PUBLICATION VERIFIED] %s\n%!" name)source_actual_joint_publication_theorems;;
