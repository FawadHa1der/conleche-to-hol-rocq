(** Exact retained publication tail with the concrete worker re-entry
    state. The constructed physical release preserves the Idle phase set
    by actual publication; no unrelated worker steps are inserted. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseCallerPhysical SourcePromiseClaimAcquired
 SourcePromisePublishCall SourcePromisePublishFinishFrame SourcePromisePublishFootprint SourcePromiseSignalInstruction SourcePromiseSignalFinish
 SourcePromiseInstallerResources SourcePromiseCallerReleaseRetained SourcePromiseFineSchedulerExecution SourcePromiseFinePhase
 SourcePromiseFineHistory SourceParallelInstallBody SourceSchedulerRecordTrace SourceSchedulerPublicationReleaseReady
 SourceSchedulerQueueActorCounterTicks SourceSchedulerQueueActorState SourceSchedulerGlobalState SourceSchedulerReadyRecords
 SourceDeferredCallerProgram SourceDependencyGraph SourceReleaseFrameLifecycle SourceSchedulerReleaseTraversal
 SourceInstallPublicationControl SourceInstallRecordState SourceTypedRefProtocol.
From ConLeche Require Import SourceSchedulerQueueActorPacketOrigin SourcePromiseInstallerRetainedResources SourceSchedulerPublicationRetained.
From ConLeche Require Import SourcePromiseInstallerRetainedTail SourcePromiseCallerReleaseState SourcePromisePublishPhase SourcePromiseCallerPhaseFrame.
Unset Implicit Arguments.
Module SourcePromiseInstallerRetainedTailState.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat)(packet:SourceParallelInstallBody.Packet).
Theorem complete before:
 0<parts->SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)before->
 SourcePromiseCallerScheduler.pending before owner=None->SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared before)owner=SourcePromiseFinePhase.Ready key packet->SourcePromiseInstallerResources.Ready owner before->
 exists after deps replies cell,SourcePromiseInstallerRetainedTail.Executed mode fuel pins ds hash parts base gate jobs owner key packet before after /\
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs before after /\
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)after /\
 SourcePromiseCallerScheduler.pending after owner=None /\ SourcePromiseInstallerRetainedResources.Ready owner(hd_error(SourceSchedulerReadyRecords.ready replies))after /\
 nth_error(SourceDependencyGraph.run hash base gate ds jobs)key=Some deps /\ map fst replies=deps /\
 nth_error(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared after))key=Some cell /\
 SourceTypedRefProtocol.cell(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell)=Some(SourceInstallRecordState.Done SourceParallelInstallBody.Packet packet) /\
 packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared after)))key /\
 SourceSchedulerQueueActorState.actors SourceParallelInstallBody.Packet(SourcePromiseCallerPhysical.scheduler after)owner=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return(hd_error(SourceSchedulerReadyRecords.ready replies))) /\
 SourceSchedulerQueueActorCounterTicks.receipts SourceParallelInstallBody.Packet(SourcePromiseCallerPhysical.scheduler after)=SourceSchedulerQueueActorCounterTicks.receipts SourceParallelInstallBody.Packet(SourcePromiseCallerPhysical.scheduler before)++replies /\
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared after)owner=SourcePromiseFinePhase.Idle.
Proof.
 intros Parts Prefix Free Ready Resources.
 destruct(SourcePromisePublishFinishFrame.complete mode fuel pins ds hash parts base gate jobs owner key packet before Parts Prefix Free Ready)
 as(published & cell & deps & old & Publish & Published & PubFree & Stored & Value & Reply & Spent & Row & Frame & Meaning & Available & Footprint).
 pose proof(SourcePromiseInstallerResources.publication owner before published Footprint Resources)as PubResources.
 destruct PubResources as[Release[Wait[Mutex Unowned]]].
 destruct(SourcePromiseSignalFinish.complete mode fuel pins ds hash parts base gate jobs owner key published Published Wait Mutex Unowned)
 as(signalled & Signal & Signalled & Pending & Scheduler & Promises & WaitAfter & MutexAfter & UnownedAfter).
 change(SourcePromiseCallerPhysical.scheduler signalled=SourcePromiseCallerPhysical.scheduler published)in Scheduler.
 assert(SignalFree:SourcePromiseCallerScheduler.pending signalled owner=None)by(rewrite Pending;exact PubFree).
 assert(SignalFrame:nth_error(SourceSchedulerGlobalState.frames SourceParallelInstallBody.Packet(SourceSchedulerQueueActorCounterTicks.scheduler SourceParallelInstallBody.Packet(SourcePromiseCallerPhysical.scheduler signalled)))key=
 Some(SourceReleaseFrameLifecycle.mkSlot(SourceSchedulerReleaseTraversal.initial deps)true))by(rewrite Scheduler;exact Frame).
 assert(SignalResources:SourceSchedulerPublicationReleaseReady.Ready SourceParallelInstallBody.Packet owner(SourcePromiseCallerPhysical.scheduler signalled))by(rewrite Scheduler;exact Release).
 destruct SignalResources as[Counters[answer At]Phase Empty QueueUnowned].
 destruct(SourcePromiseCallerReleaseState.complete mode fuel pins ds hash parts base gate jobs owner key signalled deps answer
 Signalled SignalFree Counters At Phase SignalFrame Empty QueueUnowned)
 as(after & replies & Run & Final & OutFree & OutAt & Keys & Receipts & Kept & OutCounters & OutRecords & OutPhase & OutMutex & PromiseFrame & WaitFrame & MutexFrame & RecordFrame & Physical & WorkerFrame & PendingFrame).
 assert(Tail:SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs published after).
 { eapply SourcePromiseClaimAcquired.append;[exact(SourcePromiseSignalInstruction.actual mode fuel pins ds hash parts base gate jobs owner key _ _ Signal)|exact Run]. }
 assert(Whole:SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs before after).
 { eapply SourcePromiseClaimAcquired.append;[exact(SourcePromisePublishCall.actual mode fuel pins ds hash parts base gate jobs owner key packet _ _ Publish)|exact Tail]. }
 assert(AfterReady:SourcePromiseInstallerRetainedResources.Ready owner(hd_error(SourceSchedulerReadyRecords.ready replies))after).
 { split.
   - constructor;[exact OutCounters|exact OutAt|exact OutPhase|exact Kept|exact OutMutex].
   - change(SourcePromiseSignalInstruction.wait after=SourcePromiseSignalInstruction.wait signalled)in WaitFrame.
     change(SourcePromiseSignalInstruction.mutex after=SourcePromiseSignalInstruction.mutex signalled)in MutexFrame.
     rewrite WaitFrame,MutexFrame;split;[exact WaitAfter|split;assumption]. }
 assert(SameRecords:SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared after)=SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared published)).
 { rewrite RecordFrame;change(SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet(SourcePromiseCallerPhysical.scheduler signalled)=SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet(SourcePromiseCallerPhysical.scheduler published));rewrite Scheduler;reflexivity. }
 assert(Idle:SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared after)owner=SourcePromiseFinePhase.Idle).
 { rewrite WorkerFrame.
   pose proof(SourcePromiseCallerPhaseFrame.signal owner key _ _ Signal)as SignalWorkers.
   change(SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared signalled)=SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared published))in SignalWorkers.
   rewrite SignalWorkers;exact(SourcePromisePublishPhase.finished mode fuel pins ds hash parts base gate jobs owner key packet before published Prefix Ready Publish). }
 exists after,deps,replies,cell;split.
 - exists published,signalled;split;[exact Publish|split;[exact Signal|split;assumption]].
 - split;[exact Whole|split;[exact Final|split;[exact OutFree|split;[exact AfterReady|split;[exact Row|split;[exact Keys|split]]]]]].
   + rewrite SameRecords;exact Stored.
   + split;[exact Value|split].
     * exact(SourcePromisePublishCall.packet_exact mode fuel pins ds hash parts base gate jobs owner key packet before published after Parts Prefix Ready Publish Tail).
     * split;[exact OutAt|split;[|exact Idle]].
       rewrite Receipts,Scheduler.
       destruct Footprint as[[Counts[Buffers[Locals[Raw Ledger]]]]Rest];rewrite Ledger;reflexivity.
Qed.
End Program.
End SourcePromiseInstallerRetainedTailState.
Print Assumptions SourcePromiseInstallerRetainedTailState.complete.
