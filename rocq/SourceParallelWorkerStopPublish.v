(** The selected publication of record key can run through activation,
    signal and release without writing any other record. A suspended
    general PublishCall allows competing invocations, so its mere
    completion would not suffice. Here the intervening ticks are on the
    reference at key, including any ticks to finish its current holder.
    The dependency frame and the optional queue head are outputs. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceDeferredBase SourceDependencyGraph
 SourceParallelWorkerStopNextClaim SourceParallelRefinedNotificationTransport
 SourceParallelWorkerStopCleanup SourceParallelInstallBody
 SourcePromiseCallerScheduler SourcePromiseCallerPhysical SourcePromiseCallerForeign
 SourcePromiseFineSchedulerExecution SourcePromiseFineRecordAction SourcePromiseFinePhase
 SourcePromisePublishCall SourcePromisePublishInvokeFrame SourcePromisePublishFinishFrame
 SourcePromisePublishFootprint SourcePromiseClaimAcquired SourcePromiseSignalInstruction
 SourcePromiseSignalFinish SourcePromiseInstallerResources SourcePromiseInstallerRetainedResources
 SourcePromiseCallerReleaseControlled SourcePromiseInstallerControlledTail
 SourcePromiseCallerControlledDefer SourceSchedulerControlledDefer SourceSchedulerRecordTrace
 SourceSchedulerQueueActorPublishedCursor SourceSchedulerQueueActorCounterTicks
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorPacketOrigin
 SourceSchedulerPublicationReleaseReady SourceSchedulerPublicationRetained
 SourceSchedulerGlobalState SourceSchedulerReleaseTraversal SourceSchedulerReadyRecords
 SourceReleaseFrameLifecycle SourceTypedRefProtocol SourceTypedRefTickRuns
 SourceTypedRefAnySwapProgress SourceInstallPublicationControl SourceInstallRecordState
 SourceInstallPublicationArray ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelWorkerStopPublish.
Import SourceParallelRefinedNotificationTransport SourceParallelWorkerStopCleanup.
Local Notation records := SourceParallelWorkerStopNextClaim.records.
Local Notation RecordValue := (SourceInstallRecordState.RecordState Body.Packet).
Local Notation ref := (SourceInstallPublicationControl.reference Body.Packet).
Local Notation scheduler := SourcePromiseCallerPhysical.scheduler.
Local Notation frame := SourcePromisePublishFootprint.Frame.
Local Notation ready := (SourcePromiseInstallerResources.Ready 0).
Local Notation retained := (SourcePromiseInstallerRetainedResources.Ready 0).
Local Notation state := SourcePromisePublishCall.state.
Local Notation begin := SourcePromisePublishCall.Begin.
Local Notation waiting := SourcePromisePublishCall.Waiting.
Local Notation done := SourcePromisePublishCall.Done.

Section Program.
Variables (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs key:nat) (packet:Body.Packet).
Local Notation history := (PS.Runs mode fuel pins ds hash parts base gate jobs).
Local Notation prefix := (history (PS.initial ds hash base gate jobs)).
Local Notation valid := (SourcePromiseCallerPhysical.Valid ds hash base gate jobs).
Local Notation call := (SourcePromisePublishCall.Runs mode fuel pins ds hash parts base
 gate jobs 0 key packet).
Local Notation foreign := (SourcePromiseCallerForeign.Step mode fuel pins ds hash parts base
 gate jobs 0).
Local Notation other := (SourceParallelWorkerStopNextClaim.OtherRecords key).
Local Notation value := (SourceInstallRecordState.Done Body.Packet packet).
Local Notation runnable := (SourcePromiseFinePhase.Ready key packet).
Local Notation graph := (SourceDependencyGraph.run hash base gate ds jobs).

Definition Activated s deps :=
 nth_error (SourceSchedulerGlobalState.frames Body.Packet
   (SourceSchedulerQueueActorCounterTicks.scheduler Body.Packet (scheduler s))) key=
 Some (SourceReleaseFrameLifecycle.mkSlot (SourceSchedulerReleaseTraversal.initial deps) true).

Lemma begin_frame a b :
 SourcePromisePublishCall.Step mode fuel pins ds hash parts base gate jobs 0 key packet a b ->
 SourcePromisePublishCall.control a=begin ->
 other (SourcePromisePublishCall.machine a) (SourcePromisePublishCall.machine b).
Proof.
 intro Run. destruct Run as [s Missing|s cell next event queue Free Ready At Call Physical Records|
   s out Foreign|s cell old Pending At Reply]; intro AtBegin.
 - intros i Ne. reflexivity.
 - apply SourceParallelWorkerStopNextClaim.changed with (next:=next). exact Records.
 - discriminate.
 - discriminate.
Qed.

Lemma wait_ticks raw events last :
 SourceTypedRefTickRuns.Runs RecordValue bool raw events last ->
 forall s cell, valid s -> nth_error (records s) key=Some cell -> ref cell=raw ->
 exists out after,
 call (state s waiting) (state out waiting) /\
 nth_error (records out) key=Some after /\ ref after=last /\
 PS.pending out=PS.pending s /\ frame s out /\ other s out.
Proof.
 intro Run. induction Run as [raw|raw actor event mid events last Tick Tail IH];
   intros s cell Valid At Reference.
 - exists s,cell. split; [constructor|split; [exact At|split; [exact Reference|]]].
   split; [reflexivity|split; [apply SourcePromisePublishFootprint.same|]].
   intros i Ne. reflexivity.
 - rewrite <-Reference in Tick.
   destruct (SourceParallelWorkerStopNextClaim.one mode fuel pins ds hash parts base gate jobs
     key s cell actor mid event Valid At Tick)
     as (next & saved & First & Found & Ref & Same & Frame & Others).
   assert (Physical : valid next).
   { eapply SourcePromiseCallerPhysical.step;
       [eapply SourcePromiseCallerForeign.actual;exact First|exact Valid]. }
   destruct (IH next saved Physical Found Ref)
     as (out & after & Rest & Final & Value & Unchanged & Stable & Kept).
   exists out,after. split.
   + eapply SourcePromisePublishCall.more;
       [apply SourcePromisePublishCall.interleave;exact First|exact Rest].
   + split; [exact Final|split; [exact Value|split; [exact (eq_trans Unchanged Same)|]]].
     split.
     * eapply SourcePromisePublishFootprint.append; [exact Frame|exact Stable].
     * eapply SourceParallelWorkerStopNextClaim.other_append; [exact Others|exact Kept].
Qed.

(** A generic publication tick loses the identity of the activated
    release frame. The cursor transition exposes that frame as well as
    the exact array update, so we use it for the final swap. *)
Lemma final_swap s cell raw old :
 valid s -> nth_error (records s) key=Some cell ->
 P.tick 0 (ref cell)=Some (raw,P.Swapped 0 old value) ->
 exists out after deps, foreign s out /\
 nth_error (records out) key=Some after /\ ref after=raw /\
 PS.pending out=PS.pending s /\
 SourceInstallPublicationControl.ticket Body.Packet after=SourceInstallPublicationControl.Spent /\
 nth_error graph key=Some deps /\ Activated out deps /\ frame s out /\ other s out.
Proof.
 intros Valid At Tick.
 set (after:=SourceInstallPublicationControl.observed Body.Packet cell raw
   (P.Swapped 0 old value)).
 assert (Call : SourceInstallPublicationControl.advance Body.Packet 0 cell=
   Some (after,P.Swapped 0 old value)).
 { unfold SourceInstallPublicationControl.advance. rewrite Tick. reflexivity. }
 assert (Actual : SourceInstallPublicationArray.Step Body.Packet (records s)
   (key,P.Swapped 0 old value)
   (ExportRoundsSet.set (SourceInstallPublicationControl.State Body.Packet)
     (records s) key after)).
 { eapply SourceInstallPublicationArray.indexed; [exact At|].
   eapply SourceInstallPublicationControl.tick. exact Call. }
 destruct (SourceSchedulerQueueActorPublishedCursor.published Body.Packet hash base gate
   ds jobs (scheduler s) key 0 old packet _ (proj1 Valid) Actual)
   as (queue & deps & Physical & Row & Frame & Records & Counts & Buffers & Locals &
       Raw & Receipts & Cursor).
 set (out:=PS.recorded s (SourcePromiseFineRecordAction.Tick 0) queue (PS.pending s)).
 exists out,after,deps. split.
 - eapply SourcePromiseCallerForeign.tick; [exact At|exact Call| |exact Records].
   apply SourceSchedulerQueueActorAmbientExecution.primitive. exact Physical.
 - split.
   + change (nth_error (SourceSchedulerQueueActorPacketOrigin.records Body.Packet queue)
       key=Some after).
     unfold SourceSchedulerQueueActorPacketOrigin.records. rewrite Records.
     eapply SourceInstallPublicationArray.same. exact At.
   + split; [reflexivity|split; [reflexivity|split; [reflexivity|]]].
     split; [exact Row|split; [exact Frame|split]].
     * apply SourcePromisePublishFootprint.recorded.
       exact (conj Counts (conj Buffers (conj Locals (conj Raw Receipts)))).
     * apply SourceParallelWorkerStopNextClaim.changed with (next:=after). exact Records.
Qed.

(** No partition or semantic packet hypothesis is needed to execute
    publication of an already reached Ready packet. *)
Theorem published before :
 prefix before -> PS.pending before 0=None ->
 Fine.workers (PS.shared before) 0=runnable ->
 exists after cell deps,
 call (state before begin) (state after done) /\
 prefix after /\ PS.pending after 0=None /\
 nth_error (records after) key=Some cell /\ P.cell (ref cell)=Some value /\
 SourceInstallPublicationControl.ticket Body.Packet cell=SourceInstallPublicationControl.Spent /\
 nth_error graph key=Some deps /\ Activated after deps /\ frame before after /\
 other before after.
Proof.
 intros Prefix Free Ready.
 destruct (SourcePromisePublishInvokeFrame.complete mode fuel pins ds hash parts base gate jobs
   0 key packet before Prefix Free Ready)
   as (invoked & first & Invoke & Invoked & At & Pending & Waiting &
       [actualValue [Good ValidRest]] & Frame1).
 pose proof (begin_frame _ _ Invoke eq_refl) as Keep1.
 destruct (SourceTypedRefAnySwapProgress.acquire RecordValue bool (ref first) 0 value
   actualValue Good Waiting) as (events & raw & old & Ticks & Bound & Full & Still).
 destruct (wait_ticks _ _ _ Ticks invoked first
   (SourcePromiseCallerPhysical.initialized mode fuel pins ds hash parts base gate jobs
      invoked Invoked) At eq_refl)
   as (middle & item & BeforeSwap & Found & Reference & PendingSame & Frame2 & Keep2).
 assert (Middle : prefix middle).
 { eapply SourcePromiseClaimAcquired.append; [exact Invoked|].
   exact (SourcePromisePublishCall.actual mode fuel pins ds hash parts base gate jobs
     0 key packet _ _ BeforeSwap). }
 set (rawOut:=P.mkState (Some value) (P.replace (P.threads raw) 0 (P.Returned (inl old)))).
 assert (Swap : P.tick 0 (ref item)=Some (rawOut,P.Swapped 0 old value)).
 { rewrite Reference. unfold P.tick. rewrite Still,Full. reflexivity. }
 destruct (final_swap middle item rawOut old
   (SourcePromiseCallerPhysical.initialized mode fuel pins ds hash parts base gate jobs
     middle Middle) Found Swap)
   as (swapped & record & deps & Swapped & Stored & Ref & PendingLast & Spent & Row &
       Active & Frame3 & Keep3).
 assert (Busy : PS.pending swapped 0=Some key).
 { rewrite PendingLast,PendingSame. exact Pending. }
 assert (Reply : P.threads (ref record) 0=P.Returned (inl old)).
 { rewrite Ref. reflexivity. }
 set (after:=PS.resumed swapped 0).
 assert (Call : call (state before begin) (state after done)).
 { eapply SourcePromisePublishCall.more; [exact Invoke|].
   eapply SourcePromisePublishFinishFrame.append; [exact BeforeSwap|].
   eapply SourcePromisePublishCall.more;
     [apply SourcePromisePublishCall.interleave;exact Swapped|].
   eapply SourcePromisePublishCall.more; [|constructor].
   eapply SourcePromisePublishCall.returned; [exact Busy|exact Stored|exact Reply]. }
 exists after,record,deps. split; [exact Call|split].
 - eapply SourcePromiseClaimAcquired.append; [exact Prefix|].
   exact (SourcePromisePublishCall.actual mode fuel pins ds hash parts base gate jobs
     0 key packet _ _ Call).
 - split; [eapply SourcePromisePublishCall.resumed; [exact Call|exact Free]|].
   split; [exact Stored|split; [rewrite Ref;reflexivity|]].
   split; [exact Spent|split; [exact Row|split; [exact Active|split]]].
   + eapply SourcePromisePublishFootprint.append; [exact Frame1|].
     eapply SourcePromisePublishFootprint.append; [exact Frame2|].
     eapply SourcePromisePublishFootprint.append;
       [exact Frame3|apply SourcePromisePublishFootprint.resumed].
   + eapply SourceParallelWorkerStopNextClaim.other_append; [exact Keep1|].
     eapply SourceParallelWorkerStopNextClaim.other_append; [exact Keep2|exact Keep3].
Qed.

(** Release is the real queue traversal from the activated row. The
    installer retains the returned head until the outer defer call. *)
Theorem released before :
 prefix before -> PS.pending before 0=None ->
 Fine.workers (PS.shared before) 0=runnable -> ready before ->
 exists after next cell,
 SourcePromiseInstallerControlledTail.Executed mode fuel pins ds hash parts base gate jobs
   0 key packet before after next /\
 history before after /\ prefix after /\ PS.pending after 0=None /\ retained next after /\
 nth_error (records after) key=Some cell /\ P.cell (ref cell)=Some value /\
 other before after.
Proof.
 intros Prefix Free Ready Resources.
 destruct (published before Prefix Free Ready)
   as (pub & cell & deps & Publish & Published & PubFree & Stored & Value & Spent & Row &
       Active & Footprint & Others).
 destruct (SourcePromiseInstallerResources.publication 0 before pub Footprint Resources)
   as [Release [Wait [Mutex Unowned]]].
 destruct (SourcePromiseSignalFinish.complete mode fuel pins ds hash parts base gate jobs 0
   key pub Published Wait Mutex Unowned)
   as (signalled & Signal & Signalled & Pending & Scheduler & Promises & WaitAfter &
       MutexAfter & UnownedAfter).
 change (scheduler signalled=scheduler pub) in Scheduler.
 assert (SignalFree : PS.pending signalled 0=None) by (rewrite Pending;exact PubFree).
 assert (SignalFrame : Activated signalled deps).
 { unfold Activated. rewrite Scheduler. exact Active. }
 assert (SignalResources : SourceSchedulerPublicationReleaseReady.Ready Body.Packet 0
   (scheduler signalled)) by (rewrite Scheduler;exact Release).
 destruct SignalResources as [Counters [answer At] Phase Empty QueueUnowned].
 destruct (SourcePromiseCallerReleaseControlled.complete mode fuel pins ds hash parts base
    gate jobs 0 key signalled deps answer Signalled SignalFree Counters At Phase SignalFrame
    Empty QueueUnowned)
   as (after & replies & Run & Final & OutFree & OutAt & Keys & Receipts & Kept &
       OutCounters & OutRecords & OutPhase & OutMutex & PromiseFrame & WaitFrame &
       MutexFrame & RecordFrame & Physical).
 assert (Same : records after=records pub).
 { unfold SourceParallelWorkerStopNextClaim.records. rewrite RecordFrame.
   change (SourceSchedulerQueueActorPacketOrigin.records Body.Packet (scheduler signalled)=
     SourceSchedulerQueueActorPacketOrigin.records Body.Packet (scheduler pub)).
   rewrite Scheduler. reflexivity. }
 exists after,(hd_error (SourceSchedulerReadyRecords.ready replies)),cell. split.
 - exists pub,signalled. exact (conj Publish (conj Signal Physical)).
 - split.
   + eapply SourcePromiseClaimAcquired.append.
     * exact (SourcePromisePublishCall.actual mode fuel pins ds hash parts base gate jobs
         0 key packet _ _ Publish).
     * eapply SourcePromiseClaimAcquired.append; [|exact Run].
       exact (SourcePromiseSignalInstruction.actual mode fuel pins ds hash parts base gate jobs
         0 key _ _ Signal).
   + split; [exact Final|split; [exact OutFree|split]].
     * split.
       -- constructor; [exact OutCounters|exact OutAt|exact OutPhase|exact Kept|exact OutMutex].
       -- change (SourcePromiseSignalInstruction.wait after=
            SourcePromiseSignalInstruction.wait signalled) in WaitFrame.
          change (SourcePromiseSignalInstruction.mutex after=
            SourcePromiseSignalInstruction.mutex signalled) in MutexFrame.
          rewrite WaitFrame,MutexFrame. exact (conj WaitAfter (conj MutexAfter UnownedAfter)).
     * split; [rewrite Same;exact Stored|split; [exact Value|]].
       intros i Ne. rewrite Same. exact (Others i Ne).
Qed.

Lemma deferred before after next :
 SourcePromiseCallerControlledDefer.Call ds hash base gate jobs 0 before after next ->
 records after=records before.
Proof.
 intros [Defer _].
 exact (SourceSchedulerRecordTrace.ambient_frame Body.Packet hash base gate ds jobs _ _
   (SourceSchedulerControlledDefer.records Body.Packet hash base gate ds jobs 0 next _ _
     Defer)).
Qed.
End Program.
End SourceParallelWorkerStopPublish.
Print Assumptions SourceParallelWorkerStopPublish.published.
Print Assumptions SourceParallelWorkerStopPublish.released.
Print Assumptions SourceParallelWorkerStopPublish.deferred.
