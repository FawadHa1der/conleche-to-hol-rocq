(** A selected worker publishes its own packet even if Main has already
    resolved the worker's promise to empty. Replay both record actions
    on the queue reached by the exceptional stop, retaining its actual
    scheduler transition and release activation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceDeferredBase SourceIOEffects
 SourceParallelSelectedClaim SourceParallelSelectedStopped SourceParallelSelectedResolve
 SourceParallelRefinedNotificationTransport SourceParallelWorkerClaimMachine
 SourceParallelWorkerStopCleanup SourceParallelWorkerStopReachable
 SourceParallelWorkerStopCaller SourceParallelWorkerStopSuffixInvariant
 SourceParallelWorkerStopSuffix SourceParallelCallerMachine SourceParallelInstallBody
 SourceParallelPostCommitIO SourceParallelRuntimeCleanupTrace
 SourcePromiseCallerScheduler SourcePromiseFinePhase SourcePromiseFineSchedulerExecution
 SourcePromiseFineRecordAction SourcePromisePublishCall SourcePromiseCallerForeign
 SourcePromiseClaimAcquired SourceInstallPublicationControl SourceInstallPublicationArray
 SourceInstallCallerControl SourceInstallRecordState SourceTypedRefProtocol
 SourceSchedulerQueueActorExecution SourceSchedulerQueueActorState
 SourceSchedulerQueueActorPublicationStep SourceSchedulerQueueActorPacketOrigin
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorMutexProtocol
 SourceSchedulerQueueActorAmbientCalls SourceSchedulerQueueActorCounterTicks
 SourceParallelRefinedQueueCountInvariant SourceSchedulerGlobalState SourceSchedulerGlobalSteps
 SourceSchedulerQueueActorRouting SourceSchedulerPublicationActivation
 SourcePublicationFrameHistory SourceDependencyGraph SourceReleaseFrameLifecycle
 SourceSchedulerReleaseTraversal SourceDeferredCallerProgram SourcePromiseConcreteRecordStep
 SourcePromiseSignalInstruction ExportRoundsSet.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceParallelSelectedPublish.
Import SourceParallelRefinedNotificationTransport SourceParallelWorkerStopCleanup.

Definition scheduler s:=Body.scheduler (Fine.body (PS.shared s)).
Definition publishing packet:=
 SourceInstallPublicationControl.mkState Body.Packet
   (P.update (SourceInstallPublicationControl.reference Body.Packet SourceParallelSelectedClaim.held) 1 (P.WaitingSwap (SourceInstallRecordState.Done Body.Packet packet)))
   (SourceInstallPublicationControl.Publishing 1) [].
Definition published packet:=
 SourceInstallPublicationControl.mkState Body.Packet
   (P.mkState (Some (SourceInstallRecordState.Done Body.Packet packet))
     (P.replace (P.threads (SourceInstallPublicationControl.reference Body.Packet (publishing packet))) 1
       (P.Returned (inl (SourceInstallRecordState.Taken Body.Packet)))))
   SourceInstallPublicationControl.Spent [1].
Definition swap packet : P.Event (SourceInstallRecordState.RecordState Body.Packet) bool :=
 P.Swapped 1 (SourceInstallRecordState.Taken Body.Packet) (SourceInstallRecordState.Done Body.Packet packet).

Lemma actions packet :
 SourcePromiseFineRecordAction.run (SourcePromiseFineRecordAction.Publish 1 packet) SourceParallelSelectedClaim.held=Some (publishing packet,P.Silent) /\
 SourcePromiseFineRecordAction.run (SourcePromiseFineRecordAction.Tick 1) (publishing packet)=Some (published packet,swap packet) /\
 SourceInstallPublicationControl.ticket Body.Packet (published packet)=SourceInstallPublicationControl.Spent /\
 SourceInstallPublicationControl.completed Body.Packet (published packet)=[1] /\
 P.cell (SourceInstallPublicationControl.reference Body.Packet (published packet))=Some (SourceInstallRecordState.Done Body.Packet packet).
Proof. repeat split;reflexivity. Qed.

Definition frames q:=SourceSchedulerGlobalState.frames Body.Packet (SourceSchedulerQueueActorCounterTicks.scheduler Body.Packet q).
Definition activated q:=nth_error (frames q) 0=
 Some (SourceReleaseFrameLifecycle.mkSlot (SourceSchedulerReleaseTraversal.initial []) true).
Definition returned q:=
 (exists answer,SourceSchedulerQueueActorState.actors Body.Packet q 1=SourceSchedulerQueueActorState.Ready (SourceDeferredCallerProgram.Return answer)) /\
 SourceSchedulerQueueActorAmbientCalls.Free Body.Packet 1 q.

Section Program.
Variables (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (d:Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate:nat).
Local Notation ds := (d::[]).
Local Notation caller := (C.caller W.Value).
Local Notation records := SourceParallelSelectedResolve.records.
Local Notation history := (PS.Runs mode fuel pins ds hash parts base gate 2).
Local Notation good := (SourceSchedulerQueueActorState.Valid Body.Packet hash base gate ds 2).
Local Notation quiet := (SourceSchedulerQueueActorState.Quiet Body.Packet).
Local Notation physical := (X.Step Body.Packet hash base gate ds 2).
Local Notation publish := (SourcePromisePublishCall.Runs mode fuel pins ds hash parts base gate 2 1 0).

Lemma fit sharedId noMark tStart k total times ms ns flush error out :
 SourceParallelSelectedStopped.Interrupted mode fuel pins d hash parts base gate sharedId noMark tStart k total
   times ms ns flush error out ->
 good (scheduler (caller out)) /\ quiet (scheduler (caller out)) /\ returned (scheduler (caller out)).
Proof.
 intros (old & entry & failed & text & Run & Main & Task & Wait & Lock & Entry &
   Report & Loop & Caught & written & actors & mid & Stop & First & Second & Walk & EffectsNow).
 pose proof (SI.initialized_entry_fit mode fuel pins ds hash parts base gate 2 sharedId
   noMark (Datatypes.S k) SourceParallelWorkerStopReachable.idle_programs _ old [2;2;2] entry true SS.ExceptionalStop
   Run Lock) as Valid.
 pose proof (SourceParallelWorkerStopCaller.loop_frame mode fuel pins ds hash parts base gate 2 (Datatypes.S k) total
   0 _ _ _ _ _ _ _ Loop eq_refl) as Frame.
 destruct (SourceParallelWorkerStopCaller.transport hash base gate ds 2 entry tStart [0;1] written failed true
   SS.ExceptionalStop Frame Valid) as [Start _].
 pose proof (SI.preserved hash base gate ds 2 _ _ _ Stop Start) as EndState.
 rewrite (CT.frame W.Value _ _ (proj1 EffectsNow)).
 destruct EndState as [[Absent [[ValidNow [QuietNow _]] [Workers _]]] _].
 split;[exact ValidNow|split;[exact QuietNow|]].
 exact (SourceParallelRefinedQueueCountInvariant.task_at (SS.view mid) 1 _ First (Workers 1 ltac:(discriminate))).
Qed.

Lemma row :
 nth_error (SourceDependencyGraph.run hash base gate ds 2) 0=Some [].
Proof.
 destruct (SourceDependencyGraph.source hash base gate ds 2 0 (Nat.le_refl 1))
   as (deps & At & Unique & Sorted & Bounds & _).
 destruct deps as [|key tail];[exact At|].
 inversion Bounds as [|? ? [Positive Inside] _];subst. cbn in Inside. lia.
Qed.

Lemma release_active q prior packet :
 SourcePublicationFrameHistory.activate Body.Packet (SourceDependencyGraph.run hash base gate ds 2) 0
   (swap packet) prior=Some (frames q) -> activated q.
Proof.
 unfold swap,SourcePublicationFrameHistory.activate,SourceReleaseFrameLifecycle.activate. rewrite row.
 destruct prior as [|slot rest];[discriminate|].
 intro Update. injection Update as Eq. unfold activated. rewrite <-Eq. reflexivity.
Qed.

Lemma move s cell action next event :
 good (scheduler s) -> quiet (scheduler s) -> records s=[cell] ->
 SourcePromiseFineRecordAction.run action cell=Some (next,event) ->
 exists q, physical (scheduler s) q /\
 SourceSchedulerQueueActorPacketOrigin.records Body.Packet q=ExportRoundsSet.set (SourceInstallPublicationControl.State Body.Packet) (records s) 0 next /\
 good q /\ quiet q /\
 (returned (scheduler s)->returned q) /\
 SourceParallelSelectedClaim.buffer q=SourceParallelSelectedClaim.buffer (scheduler s) /\
 SourcePublicationFrameHistory.activate Body.Packet (SourceDependencyGraph.run hash base gate ds 2) 0 event
   (frames (scheduler s))=Some (frames q).
Proof.
 intros Valid Quiet Cells Action.
 assert (Array:SourceInstallPublicationArray.Step Body.Packet (records s) (0,event)
   (ExportRoundsSet.set (SourceInstallPublicationControl.State Body.Packet) (records s) 0 next)).
 { eapply SourceInstallPublicationArray.indexed with (before:=cell);[rewrite Cells;reflexivity|].
   eapply SourcePromiseFineRecordAction.actual;exact Action. }
 destruct (SourceSchedulerPublicationActivation.available Body.Packet hash base gate
   ds 2 (scheduler s) 0 event _ Valid Array) as (slots & Activate).
 set (q:=SourcePromiseConcreteRecordStep.installed (scheduler s) 0 next event slots).
 assert (Transition:physical (scheduler s) q).
 { unfold q,SourcePromiseConcreteRecordStep.installed. apply X.routing.
   apply SourceSchedulerQueueActorRouting.scheduler.
   eapply SourceSchedulerGlobalSteps.publication;[exact Array|exact Activate]. }
 destruct (X.one Body.Packet hash base gate ds 2 _ _ Transition Valid Quiet)
   as (FitNow & Ready & _).
 exists q. split;[exact Transition|split;[reflexivity|split;[exact FitNow|split;[exact Ready|]]]].
 split;[intro Prev;exact Prev|split;[reflexivity|exact Activate]].
Qed.

Theorem issue before packet :
 good (scheduler before) -> quiet (scheduler before) ->
 returned (scheduler before) -> SourceParallelSelectedClaim.Unused before -> records before=[SourceParallelSelectedClaim.held] ->
 SourceParallelSelectedResolve.phase before=SourcePromiseFinePhase.Ready 0 packet -> PS.pending before 1=None ->
 exists after,
 publish packet (SourcePromisePublishCall.state before SourcePromisePublishCall.Begin) (SourcePromisePublishCall.state after SourcePromisePublishCall.Done) /\
 records after=[published packet] /\ SourceParallelSelectedResolve.phase after=SourcePromiseFinePhase.Idle /\
 PS.pending after 1=None /\ SourceParallelSelectedResolve.array after=SourceParallelSelectedResolve.array before /\
 Body.waiting (Fine.body (PS.shared after))=Body.waiting (Fine.body (PS.shared before)) /\
 good (scheduler after) /\ quiet (scheduler after) /\
 returned (scheduler after) /\ SourceParallelSelectedClaim.Unused after /\ activated (scheduler after).
Proof.
 intros Valid Quiet Returning [Wait Empty] Cells Ready Free.
 destruct (actions packet) as (Start & Exchange & _).
 destruct (move before SourceParallelSelectedClaim.held (SourcePromiseFineRecordAction.Publish 1 packet) _ _ Valid Quiet Cells Start)
   as (a & Invoke & Invoked & AValid & AQuiet & AReturn & AEmpty & AFrames).
 set (mid:=PS.recorded before (SourcePromiseFineRecordAction.Publish 1 packet) a
   (SourceInstallCallerControl.replace (PS.pending before) 1 (Some 0))).
 assert (Issued:records mid=[publishing packet]).
 { change (SourceSchedulerQueueActorPacketOrigin.records Body.Packet a=[publishing packet]). rewrite Invoked,Cells. reflexivity. }
 destruct (move mid (publishing packet) (SourcePromiseFineRecordAction.Tick 1) _ _ AValid AQuiet Issued Exchange)
   as (b & Tick & Ticked & BValid & BQuiet & BReturn & BEmpty & BFrames).
 set (done:=PS.recorded mid (SourcePromiseFineRecordAction.Tick 1) b (PS.pending mid)).
 assert (Written:records done=[published packet]).
 { change (SourceSchedulerQueueActorPacketOrigin.records Body.Packet b=[published packet]). rewrite Ticked,Issued. reflexivity. }
 exists (PS.resumed done 1). split.
 - eapply SourcePromisePublishCall.more with (mid:=SourcePromisePublishCall.state mid SourcePromisePublishCall.Waiting).
   + unfold mid. eapply SourcePromisePublishCall.invoke with (cell:=SourceParallelSelectedClaim.held) (next:=publishing packet)
       (event:=P.Silent).
     * exact Free.
     * exact Ready.
     * change (nth_error (records before) 0=Some SourceParallelSelectedClaim.held). rewrite Cells. reflexivity.
     * exact Start.
     * apply SourceSchedulerQueueActorAmbientExecution.primitive. exact Invoke.
     * exact Invoked.
   + eapply SourcePromisePublishCall.more with (mid:=SourcePromisePublishCall.state done SourcePromisePublishCall.Waiting).
     * apply SourcePromisePublishCall.interleave. unfold done.
       eapply SourcePromiseCallerForeign.tick with (key:=0) (cell:=publishing packet) (next:=published packet)
         (event:=swap packet).
       -- change (nth_error (records mid) 0=Some (publishing packet)). rewrite Issued. reflexivity.
       -- exact Exchange.
       -- apply SourceSchedulerQueueActorAmbientExecution.primitive. exact Tick.
       -- exact Ticked.
     * eapply SourcePromisePublishCall.more;[|constructor].
       eapply SourcePromisePublishCall.returned with (cell:=published packet) (old:=SourceInstallRecordState.Taken Body.Packet).
       -- reflexivity.
       -- change (nth_error (records done) 0=Some (published packet)). rewrite Written. reflexivity.
       -- reflexivity.
 - split;[exact Written|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
   split;[reflexivity|split;[exact BValid|split;[exact BQuiet|]]].
   split;[exact (BReturn (AReturn Returning))|split].
   + split;[exact Wait|exact (eq_trans BEmpty (eq_trans AEmpty Empty))].
   + exact (release_active b _ packet BFrames).
Qed.

Definition Published before result after :=
 exists ready,
 SourceParallelSelectedResolve.AfterStop mode fuel pins d hash parts base gate before result ready /\
 publish (SourceParallelSelectedResolve.packet d hash parts result) (SourcePromisePublishCall.state ready SourcePromisePublishCall.Begin) (SourcePromisePublishCall.state after SourcePromisePublishCall.Done) /\
 history before after /\
 records after=[published (SourceParallelSelectedResolve.packet d hash parts result)] /\
 SourceParallelSelectedResolve.phase after=SourcePromiseFinePhase.Idle /\ PS.pending after 1=None /\
 SourceParallelSelectedResolve.array after=[SourceParallelSelectedResolve.ignored result] /\
 good (scheduler after) /\ quiet (scheduler after) /\
 returned (scheduler after) /\ SourceParallelSelectedClaim.Unused after /\ activated (scheduler after).

Theorem published_fault sharedId tStart k total times ms ns flush error :
 0<parts -> exists stopped result after,
 SourceParallelSelectedStopped.Interrupted mode fuel pins d hash parts base gate sharedId true tStart k total
   times ms ns flush error stopped /\
 CT.stopped W.Value stopped /\
 Published (caller stopped) result after /\
 Q.stored D.Slot (SourceParallelSelectedResolve.ignored result)=Some (Some D.empty).
Proof.
 intro Positive.
 destruct (SourceParallelSelectedResolve.resumed_fault mode fuel pins d hash parts base gate sharedId
   tStart k total times ms ns flush error Positive)
   as (stopped & result & ready & RaceRun & Stopped & Finished & Tick & Stored).
 destruct (fit _ _ _ _ _ _ _ _ _ _ _ RaceRun) as (Valid & Quiet & Returning).
 pose proof Finished as Prior.
 destruct Prior as (computed & resolved & Check & Phase1 & Resolve & Phase2 & Read &
   Path & Ready & Filled & Cells & Free & Unused & Frame).
 change (scheduler ready=scheduler (caller stopped)) in Frame.
 rewrite <-Frame in Valid,Quiet,Returning.
 destruct (issue ready _ Valid Quiet Returning Unused Cells Ready Free)
   as (after & Run & Written & Idle & Pending & Array & Wait & Post).
 exists stopped,result,after. split;[exact RaceRun|split;[exact Stopped|split;[|exact Stored]]].
 exists ready. split;[exact Finished|split;[exact Run|split]].
 - eapply SourcePromiseClaimAcquired.append;[exact Path|].
   exact (SourcePromisePublishCall.actual mode fuel pins ds hash parts base gate 2 1 0 _ _ _ Run).
 - exact (conj Written (conj Idle (conj Pending (conj (eq_trans Array Filled) Post)))).
Qed.
End Program.
End SourceParallelSelectedPublish.
Print Assumptions SourceParallelSelectedPublish.published_fault.
