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
Module SP:=SourceParallelInstallSpawnPrefix.
Module Order:=SourceParallelWorkerClaimAllocation.
Module SR:=SourceParallelWorkerStopReachable.
Module O:=SourceParallelInstallTaskOrigins.
Module H:=SourceTypedRefHistory.
Module Lock:=SourceSchedulerIdleMutexActions.
Module AX:=SourceSchedulerQueueActorAmbientExecution.
Module Ambient:=SourcePromiseCallerAmbient.
Module MS:=SourceParallelMainStoredDrain.
Module Dn:=SourceParallelTaskReport.
Local Notation project := SR.projected.
Definition view s:=SP.state (R.common s) (R.origins s) (R.drainRef s) (R.mainPC s).

Section Program.
Variables (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate jobs sharedId:nat)
 (noMark:bool).
Local Notation steps := (SP.Runs mode fuel pins ds hash parts base gate jobs 0 sharedId noMark).
Local Notation shared := (SP.SharedStep mode fuel pins ds hash parts base gate jobs).
Local Notation history := (W.Runs ds hash base gate jobs sharedId noMark).
Local Notation ordered := (Order.Ordered sharedId noMark).
Local Notation caller := (C.caller W.Value).
Local Notation primitive := (PS.Step mode fuel pins ds hash parts base gate jobs).

Lemma silent s : exists events,steps s events s.
Proof. exists [];constructor. Qed.

Lemma interleave runtime births drain phase next :
 shared runtime next ->
 exists events,steps (SP.state runtime births drain phase) events
   (SP.state next births drain phase).
Proof.
 intro Progress. exists [SP.Shared runtime next].
 eapply SP.more;[apply SP.interleaved;exact Progress|constructor].
Qed.

Lemma scheduler runtime births drain phase next :
 next=caller runtime \/ primitive (caller runtime) next ->
 exists events,steps (SP.state runtime births drain phase) events
   (SP.state (C.scheduled W.Value runtime next) births drain phase).
Proof.
 intros [Same|Step].
 - rewrite Same,C.same. apply silent.
 - apply interleave. apply SP.caller_step. exact Step.
Qed.

Lemma old_step s actor after :
 W.Step ds hash base gate jobs sharedId noMark s actor after -> ordered s ->
 exists events,steps (project s) events (project after).
Proof.
 intros Run Ordered.
 pose proof (W.caller_projection mode fuel pins ds hash parts base gate jobs sharedId
   noMark s actor after Run) as Projected.
 unfold SR.projected. destruct Run;
   cbn [W.common W.origins W.drainRef W.mainPC W.updated W.recorded W.resumed W.ticked W.queued];
   try solve [apply silent];
   try solve [apply scheduler;exact Projected].
 - rewrite H. eexists. eapply SP.more;[eapply SP.clock with (t:=time)|constructor].
 - unfold Order.Ordered in Ordered. rewrite H in Ordered.
   destruct Ordered as [Origins Handles].
   assert (Fresh:O.Fresh lane (W.origins s)).
   { unfold O.Fresh. rewrite Origins,O.ordered_handles.
     cbn [SP.taskList]. rewrite Handles. intro Present. apply in_seq in Present. lia. }
   rewrite H. eexists. eapply SP.more;[eapply SP.spawn with (h:=lane);assumption|constructor].
 - rewrite H. eexists. eapply SP.more;[apply SP.spawn_done|constructor].
 - apply interleave. eapply SP.stop_step. eapply H.call. exact H0.
 - apply interleave. eapply SP.stop_step. eapply H.advance. exact H0.
Qed.

Lemma old_history s actors after : history s actors after -> ordered s ->
 exists events,steps (project s) events (project after).
Proof.
 intro Run. induction Run as [s|s actor middle actors after Step Tail IH];intro Ordered.
 - apply silent.
 - destruct (old_step _ _ _ Step Ordered) as [first First].
   destruct (IH (Order.ordered_step ds hash base gate jobs sharedId noMark _ _ _ Step Ordered))
     as [last Last].
   exists (first++last). eapply SR.append;[exact First|exact Last].
Qed.

Lemma mutex_step s actor operation answer next :
 SourceSchedulerQueueActorState.actors Body.Packet (R.queue s) actor=
   SourceSchedulerQueueActorState.Ready (SourceDeferredCallerProgram.Return answer) ->
 Lock.Allowed operation (X.raw Body.Packet (R.queue s)) ->
 Lock.run operation actor (R.mutex s)=Some next ->
 shared (R.common s) (R.mutex_common s next).
Proof.
 intros At Allow Update. apply SP.caller_step.
 eapply Ambient.one.
 - eapply AX.idle with (who:=actor) (answer:=answer) (operation:=operation).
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
 apply interleave. eapply mutex_step with (operation:=Lock.Request);
   [exact H0|exact I|exact H1].
Qed.

Lemma acquire_one s actor after birth timing low high :
 R.Step s actor after ->
 R.tasks s actor=Some (R.task birth (R.Idle timing low high R.LockPending)) ->
 exists events,steps (view s) events (view after).
Proof.
 intro Step. destruct Step;intro Waiting;rewrite Waiting in H;
   try discriminate;try solve [injection H as Equal;subst t;exact (False_rect _ H0)].
 apply interleave. eapply mutex_step with (operation:=Lock.Acquire);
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
 exists (first++second++last). eapply SR.append;[exact First|].
 eapply SR.append;[exact Second|exact Last].
Qed.

Definition registered start entry tStart handles written :=
 exists events,
 steps (SP.initial start [] MS.emptyDrain) events
   (SP.atEntry (SP.entry tStart handles (SP.countersNew (R.common entry))
     (R.origins entry) written)) /\
 (exists writes,SP.own events=SP.Nanos tStart::
   SP.created sharedId noMark handles++
   [SP.SpawnLoopEnded;SP.DrainStored handles writes;SP.CountersAllocated]) /\
 R.origins entry=O.ordered sharedId noMark 0 handles /\
 exists ticks reference,G.Call MS.Drain unit 0 written ticks reference (Dn.drain handles) /\
   length ticks<=3.

Theorem register stride programs actors old actor birth timing low high entry tStart
 handles writes written :
 history (W.initial ds hash base gate jobs stride programs) actors old ->
 W.workers old actor=Some (W.task birth (W.WaitBoundary timing low high)) ->
 R.Runs (R.embed old) [actor;actor;actor] entry ->
 steps (view entry) [SP.DrainStored handles writes;SP.CountersAllocated]
   (SP.state (SP.countersNew (R.common entry)) (R.origins entry) written
     (SP.CommitReady tStart handles)) ->
 registered (C.initial W.Value ds hash base gate jobs stride programs)
   entry tStart handles written.
Proof.
 intros Prefix Task Lock Register.
 destruct (old_history _ _ _ Prefix (conj eq_refl I)) as [events First].
 destruct (three _ _ _ _ _ _ _ Lock (R.embedded_task_at old actor _ Task))
   as [waiting Second].
 pose proof (SR.append mode fuel pins ds hash parts base gate jobs sharedId noMark
   _ _ _ First _ _ Second) as BodyRun.
 pose proof (SR.append mode fuel pins ds hash parts base gate jobs sharedId noMark
   _ _ _ BodyRun _ _ Register) as Actual.
 set (start:=C.initial W.Value ds hash base gate jobs stride programs).
 set (e:=SP.entry tStart handles (SP.countersNew (R.common entry)) (R.origins entry) written).
 destruct (SP.ready mode fuel pins ds hash parts base gate jobs 0 sharedId noMark
   start [] MS.emptyDrain _ e ltac:(constructor) Actual) as (Ordered & _ & _ & Cell & _).
 destruct (MS.prefix_history mode fuel pins ds hash parts base gate jobs 0 sharedId noMark
   (SP.initial start [] MS.emptyDrain) _ (SP.atEntry e) Actual eq_refl) as [Good Available].
 destruct (SourceTypedRefOccupiedGet.complete MS.Drain unit 0 written (Dn.drain handles)
   Good Cell (Available 0)) as (ticks & reference & Read & Short & Rest).
 eexists. split;[exact Actual|split].
 - exact (SP.ready_order mode fuel pins ds hash parts base gate jobs 0 sharedId noMark
     start [] MS.emptyDrain _ e ltac:(constructor) Actual).
 - split;[exact Ordered|]. exists ticks,reference. exact (conj Read Short).
Qed.
End Program.
End SourceParallelSelectedPrefix.
Print Assumptions SourceParallelSelectedPrefix.register.
