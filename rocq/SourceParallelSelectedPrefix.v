(** Recover Main's actual spawn/commit entry projection with interleaved
    workers. All worker scheduler actions and stop reads are retained.
    The last three refined steps are exactly wait, request and acquire,
    ending before the worker's locked stop read. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceDeferredBase SourceStats
 SourceParallelRefinedNotificationTransport SourceParallelWorkerClaimMachine
 SourceParallelWorkerRefinedFoundation SourceParallelWorkerClaimAllocation
 SourceParallelWorkerStopReachable SourceParallelInstallSpawnPrefix
 SourceParallelInstallTaskOrigins SourceParallelCallerMachine SourceTypedRefHistory
 SourceSchedulerIdleMutexActions SourceSchedulerQueueActorAmbientExecution
 SourceSchedulerQueueActorState SourceParallelInstallBody SourceDeferredCallerProgram
 SourceSchedulerQueueActorIdleMutex SourcePromiseCallerAmbient
 SourcePromiseCallerScheduler SourceParallelWorkerWaitEntryPhases
 SourceParallelWorkerStopCleanup SourceParallelWorkerStopSuffix
 SourceParallelWorkerStopStored SourceParallelMainStoredDrain
 SourceParallelTaskReport SourceTypedRefOccupiedGet SourceTypedRefGetCall.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelSelectedPrefix.
Import SourceParallelRefinedNotificationTransport SourceParallelWorkerStopCleanup.
Local Notation project := SourceParallelWorkerStopReachable.projected.
Definition view s:=SourceParallelInstallSpawnPrefix.state (R.common s) (R.origins s) (R.drainRef s) (R.mainPC s).

Section Program.
Variables (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate jobs sharedId:nat)
 (noMark:bool).
Local Notation steps := (SourceParallelInstallSpawnPrefix.Runs mode fuel pins ds hash parts base gate jobs 0 sharedId noMark).
Local Notation shared := (SourceParallelInstallSpawnPrefix.SharedStep mode fuel pins ds hash parts base gate jobs).
Local Notation history := (W.Runs ds hash base gate jobs sharedId noMark).
Local Notation ordered := (SourceParallelWorkerClaimAllocation.Ordered sharedId noMark).
Local Notation caller := (C.caller W.Value).
Local Notation primitive := (PS.Step mode fuel pins ds hash parts base gate jobs).

Lemma silent s : exists events,steps s events s.
Proof. exists [];constructor. Qed.

Lemma interleave runtime births drain phase next :
 shared runtime next ->
 exists events,steps (SourceParallelInstallSpawnPrefix.state runtime births drain phase) events
   (SourceParallelInstallSpawnPrefix.state next births drain phase).
Proof.
 intro Progress. exists [SourceParallelInstallSpawnPrefix.Shared runtime next].
 eapply SourceParallelInstallSpawnPrefix.more;[apply SourceParallelInstallSpawnPrefix.interleaved;exact Progress|constructor].
Qed.

Lemma scheduler runtime births drain phase next :
 next=caller runtime \/ primitive (caller runtime) next ->
 exists events,steps (SourceParallelInstallSpawnPrefix.state runtime births drain phase) events
   (SourceParallelInstallSpawnPrefix.state (C.scheduled W.Value runtime next) births drain phase).
Proof.
 intros [Same|Step].
 - rewrite Same,C.same. apply silent.
 - apply interleave. apply SourceParallelInstallSpawnPrefix.caller_step. exact Step.
Qed.

Lemma old_step s actor after :
 W.Step ds hash base gate jobs sharedId noMark s actor after -> ordered s ->
 exists events,steps (project s) events (project after).
Proof.
 intros Run Ordered.
 pose proof (W.caller_projection mode fuel pins ds hash parts base gate jobs sharedId
   noMark s actor after Run) as Projected.
 unfold SourceParallelWorkerStopReachable.projected. destruct Run;
   cbn [W.common W.origins W.drainRef W.mainPC W.updated W.recorded W.resumed W.ticked W.queued];
   try solve [apply silent];
   try solve [apply scheduler;exact Projected].
 - rewrite H. eexists. eapply SourceParallelInstallSpawnPrefix.more;[eapply SourceParallelInstallSpawnPrefix.clock with (t:=time)|constructor].
 - unfold SourceParallelWorkerClaimAllocation.Ordered in Ordered. rewrite H in Ordered.
   destruct Ordered as [Origins Handles].
   assert (Fresh:SourceParallelInstallTaskOrigins.Fresh lane (W.origins s)).
   { unfold SourceParallelInstallTaskOrigins.Fresh. rewrite Origins,SourceParallelInstallTaskOrigins.ordered_handles.
     cbn [SourceParallelInstallSpawnPrefix.taskList]. rewrite Handles. intro Present. apply in_seq in Present. lia. }
   rewrite H. eexists. eapply SourceParallelInstallSpawnPrefix.more;[eapply SourceParallelInstallSpawnPrefix.spawn with (h:=lane);assumption|constructor].
 - rewrite H. eexists. eapply SourceParallelInstallSpawnPrefix.more;[apply SourceParallelInstallSpawnPrefix.spawn_done|constructor].
 - apply interleave. eapply SourceParallelInstallSpawnPrefix.stop_step. eapply SourceTypedRefHistory.call. exact H0.
 - apply interleave. eapply SourceParallelInstallSpawnPrefix.stop_step. eapply SourceTypedRefHistory.advance. exact H0.
Qed.

Lemma old_history s actors after : history s actors after -> ordered s ->
 exists events,steps (project s) events (project after).
Proof.
 intro Run. induction Run as [s|s actor middle actors after Step Tail IH];intro Ordered.
 - apply silent.
 - destruct (old_step _ _ _ Step Ordered) as [first First].
   destruct (IH (SourceParallelWorkerClaimAllocation.ordered_step ds hash base gate jobs sharedId noMark _ _ _ Step Ordered))
     as [last Last].
   exists (first++last). eapply SourceParallelWorkerStopReachable.append;[exact First|exact Last].
Qed.

Lemma mutex_step s actor operation answer next :
 SourceSchedulerQueueActorState.actors Body.Packet (R.queue s) actor=
   SourceSchedulerQueueActorState.Ready (SourceDeferredCallerProgram.Return answer) ->
 SourceSchedulerIdleMutexActions.Allowed operation (X.raw Body.Packet (R.queue s)) ->
 SourceSchedulerIdleMutexActions.run operation actor (R.mutex s)=Some next ->
 shared (R.common s) (R.mutex_common s next).
Proof.
 intros At Allow Update. apply SourceParallelInstallSpawnPrefix.caller_step.
 eapply SourcePromiseCallerAmbient.one.
 - eapply SourceSchedulerQueueActorAmbientExecution.idle with (who:=actor) (answer:=answer) (operation:=operation).
   + exact At.
   + exact Allow.
   + exact Update.
 - reflexivity.
 - reflexivity.
Qed.

Lemma wait_one s actor after birth timing low high :
 R.Step s actor after ->
 R.tasks s actor=Some (R.task birth (R.Legacy (W.WaitBoundary timing low high))) ->
 (exists events,steps (view s) events (view after)) /\
 R.tasks after actor=Some (R.task birth (R.Idle timing low high R.LockBegin)).
Proof.
 intro Step. destruct Step;intro Waiting;rewrite Waiting in H;
   try discriminate;try solve [injection H as Equal;subst t;exact (False_rect _ H0)].
 inversion H;subst.
 split;[apply silent|apply R.updated_same].
Qed.

Lemma request_one s actor after birth timing low high :
 R.Step s actor after ->
 R.tasks s actor=Some (R.task birth (R.Idle timing low high R.LockBegin)) ->
 (exists events,steps (view s) events (view after)) /\
 R.tasks after actor=Some (R.task birth (R.Idle timing low high R.LockPending)).
Proof.
 intro Step. destruct Step;intro Waiting;rewrite Waiting in H;
   try discriminate;try solve [injection H as Equal;subst t;exact (False_rect _ H0)].
 inversion H;subst. split;[|apply R.updated_same].
 apply interleave. eapply mutex_step with (operation:=SourceSchedulerIdleMutexActions.Request);
   [exact H0|exact I|exact H1].
Qed.

Lemma acquire_one s actor after birth timing low high :
 R.Step s actor after ->
 R.tasks s actor=Some (R.task birth (R.Idle timing low high R.LockPending)) ->
 exists events,steps (view s) events (view after).
Proof.
 intro Step. destruct Step;intro Waiting;rewrite Waiting in H;
   try discriminate;try solve [injection H as Equal;subst t;exact (False_rect _ H0)].
 apply interleave. eapply mutex_step with (operation:=SourceSchedulerIdleMutexActions.Acquire);
   [exact H0|exact I|exact H1].
Qed.

Lemma three s actor after birth timing low high :
 R.Runs s [actor;actor;actor] after ->
 R.tasks s actor=Some (R.task birth (R.Legacy (W.WaitBoundary timing low high))) ->
 exists events,steps (view s) events (view after).
Proof.
 intros Run Waiting.
 inversion Run as [|s1 i a firstActors end1 Wait Tail];subst.
 inversion Tail as [|s2 j b nextActors end2 Request Rest];subst.
 inversion Rest as [|s3 l c lastActors end3 Acquire Empty];subst.
 inversion Empty;subst.
 destruct (wait_one _ _ _ _ _ _ _ Wait Waiting) as [[first First] Ready].
 destruct (request_one _ _ _ _ _ _ _ Request Ready) as [[second Second] Pending].
 destruct (acquire_one _ _ _ _ _ _ _ Acquire Pending) as [last Last].
 exists (first++second++last). eapply SourceParallelWorkerStopReachable.append;[exact First|].
 eapply SourceParallelWorkerStopReachable.append;[exact Second|exact Last].
Qed.

Definition registered start entry tStart handles written :=
 exists events,
 steps (SourceParallelInstallSpawnPrefix.initial start [] SourceParallelMainStoredDrain.emptyDrain) events
   (SourceParallelInstallSpawnPrefix.atEntry (SourceParallelInstallSpawnPrefix.entry tStart handles (SourceParallelInstallSpawnPrefix.countersNew (R.common entry))
     (R.origins entry) written)) /\
 (exists writes,SourceParallelInstallSpawnPrefix.own events=SourceParallelInstallSpawnPrefix.Nanos tStart::
   SourceParallelInstallSpawnPrefix.created sharedId noMark handles++
   [SourceParallelInstallSpawnPrefix.SpawnLoopEnded;SourceParallelInstallSpawnPrefix.DrainStored handles writes;SourceParallelInstallSpawnPrefix.CountersAllocated]) /\
 R.origins entry=SourceParallelInstallTaskOrigins.ordered sharedId noMark 0 handles /\
 exists ticks reference,G.Call SourceParallelMainStoredDrain.Drain unit 0 written ticks reference (SourceParallelTaskReport.drain handles) /\
   length ticks<=3.

Theorem register stride programs actors old actor birth timing low high entry tStart
 handles writes written :
 history (W.initial ds hash base gate jobs stride programs) actors old ->
 W.workers old actor=Some (W.task birth (W.WaitBoundary timing low high)) ->
 R.Runs (R.embed old) [actor;actor;actor] entry ->
 steps (view entry) [SourceParallelInstallSpawnPrefix.DrainStored handles writes;SourceParallelInstallSpawnPrefix.CountersAllocated]
   (SourceParallelInstallSpawnPrefix.state (SourceParallelInstallSpawnPrefix.countersNew (R.common entry)) (R.origins entry) written
     (SourceParallelInstallSpawnPrefix.CommitReady tStart handles)) ->
 registered (C.initial W.Value ds hash base gate jobs stride programs)
   entry tStart handles written.
Proof.
 intros Prefix Task Lock Register.
 destruct (old_history _ _ _ Prefix (conj eq_refl I)) as [events First].
 destruct (three _ _ _ _ _ _ _ Lock (R.embedded_task_at old actor _ Task))
   as [waiting Second].
 pose proof (SourceParallelWorkerStopReachable.append mode fuel pins ds hash parts base gate jobs sharedId noMark
   _ _ _ First _ _ Second) as BodyRun.
 pose proof (SourceParallelWorkerStopReachable.append mode fuel pins ds hash parts base gate jobs sharedId noMark
   _ _ _ BodyRun _ _ Register) as Actual.
 set (start:=C.initial W.Value ds hash base gate jobs stride programs).
 set (e:=SourceParallelInstallSpawnPrefix.entry tStart handles (SourceParallelInstallSpawnPrefix.countersNew (R.common entry)) (R.origins entry) written).
 destruct (SourceParallelInstallSpawnPrefix.ready mode fuel pins ds hash parts base gate jobs 0 sharedId noMark
   start [] SourceParallelMainStoredDrain.emptyDrain _ e ltac:(constructor) Actual) as (Ordered & _ & _ & Cell & _).
 destruct (SourceParallelMainStoredDrain.prefix_history mode fuel pins ds hash parts base gate jobs 0 sharedId noMark
   (SourceParallelInstallSpawnPrefix.initial start [] SourceParallelMainStoredDrain.emptyDrain) _ (SourceParallelInstallSpawnPrefix.atEntry e) Actual eq_refl) as [Good Available].
 destruct (SourceTypedRefOccupiedGet.complete SourceParallelMainStoredDrain.Drain unit 0 written (SourceParallelTaskReport.drain handles)
   Good Cell (Available 0)) as (ticks & reference & Read & Short & Rest).
 eexists. split;[exact Actual|split].
 - exact (SourceParallelInstallSpawnPrefix.ready_order mode fuel pins ds hash parts base gate jobs 0 sharedId noMark
     start [] SourceParallelMainStoredDrain.emptyDrain _ e ltac:(constructor) Actual).
 - split;[exact Ordered|]. exists ticks,reference. exact (conj Read Short).
Qed.
End Program.
End SourceParallelSelectedPrefix.
Print Assumptions SourceParallelSelectedPrefix.register.
