(** Actual publication, commit handshake and literal release, retaining
    the optional first ready item for the enclosing caller. In particular,
    no continuation-consumption step is hidden inside installAndPublish. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseCallerPhysical SourcePromiseClaimAcquired
 SourcePromisePublishCall SourcePromisePublishOrigin SourcePromisePublishFinishFrame SourcePromisePublishFootprint SourcePromiseSignalInstruction SourcePromiseSignalFinish
 SourcePromiseInstallerResources SourcePromiseCallerReleaseControlled SourcePromiseFineSchedulerExecution SourcePromiseFinePhase
 SourcePromiseFineHistory SourceParallelInstallBody SourceSchedulerRecordTrace SourceSchedulerPublicationReleaseReady
 SourceSchedulerQueueActorCounterTicks SourceSchedulerQueueActorState SourceSchedulerGlobalState SourceSchedulerReadyRecords
 SourceDeferredCallerProgram SourceDependencyGraph SourceReleaseFrameLifecycle SourceSchedulerReleaseTraversal
 SourceInstallPublicationControl SourceInstallRecordState SourceTypedRefProtocol.
From ConLeche Require Import SourceSchedulerQueueActorPacketOrigin SourcePromiseInstallerRetainedResources SourceSchedulerPublicationRetained.
Unset Implicit Arguments.
Module SourcePromiseInstallerControlledTail.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat)(packet:SourceParallelInstallBody.Packet).
Definition Executed before after continuation:=exists published signalled,
 SourcePromisePublishCall.Runs mode fuel pins ds hash parts base gate jobs owner key packet(SourcePromisePublishCall.state before SourcePromisePublishCall.Begin)(SourcePromisePublishCall.state published SourcePromisePublishCall.Done) /\
 SourcePromiseSignalInstruction.Runs owner key(SourcePromiseSignalInstruction.state published SourcePromiseSignalInstruction.Begin)(SourcePromiseSignalInstruction.state signalled SourcePromiseSignalInstruction.Done) /\
 SourcePromiseCallerReleaseControlled.Executed ds hash base gate jobs owner key signalled after continuation.
Theorem actual before after continuation:Executed before after continuation->
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs before after.
Proof.
 intros(published & signalled & Publish & Signal & Release).
 eapply SourcePromiseClaimAcquired.append;[exact(SourcePromisePublishCall.actual mode fuel pins ds hash parts base gate jobs owner key packet _ _ Publish)|].
 eapply SourcePromiseClaimAcquired.append;[exact(SourcePromiseSignalInstruction.actual mode fuel pins ds hash parts base gate jobs owner key _ _ Signal)|].
 exact(SourcePromiseCallerReleaseControlled.actual mode fuel pins ds hash parts base gate jobs owner key signalled after continuation Release).
Qed.
Theorem packet_exact before after continuation final:
 0<parts->SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)before->
 key<length ds->Executed before after continuation->
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs after final->
 packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared final)))key.
Proof.
 intros Parts Prefix Bound(published & signalled & Publish & Signal & Release)Later.
 eapply SourcePromisePublishOrigin.packet_exact;[exact Parts|exact Prefix|exact Bound|exact Publish|].
 eapply SourcePromiseClaimAcquired.append;[exact(SourcePromiseSignalInstruction.actual mode fuel pins ds hash parts base gate jobs owner key _ _ Signal)|].
 eapply SourcePromiseClaimAcquired.append;[exact(SourcePromiseCallerReleaseControlled.actual mode fuel pins ds hash parts base gate jobs owner key signalled after continuation Release)|exact Later].
Qed.
Theorem complete before:
 0<parts->SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)before->
 SourcePromiseCallerScheduler.pending before owner=None->SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared before)owner=SourcePromiseFinePhase.Ready key packet->SourcePromiseInstallerResources.Ready owner before->
 exists after deps replies cell,Executed before after(hd_error(SourceSchedulerReadyRecords.ready replies)) /\
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs before after /\
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)after /\
 SourcePromiseCallerScheduler.pending after owner=None /\ SourcePromiseInstallerRetainedResources.Ready owner(hd_error(SourceSchedulerReadyRecords.ready replies))after /\
 nth_error(SourceDependencyGraph.run hash base gate ds jobs)key=Some deps /\ map fst replies=deps /\
 nth_error(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared after))key=Some cell /\
 SourceTypedRefProtocol.cell(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell)=Some(SourceInstallRecordState.Done SourceParallelInstallBody.Packet packet) /\
 packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared after)))key /\
 SourceSchedulerQueueActorState.actors SourceParallelInstallBody.Packet(SourcePromiseCallerPhysical.scheduler after)owner=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return(hd_error(SourceSchedulerReadyRecords.ready replies))) /\
 SourceSchedulerQueueActorCounterTicks.receipts SourceParallelInstallBody.Packet(SourcePromiseCallerPhysical.scheduler after)=SourceSchedulerQueueActorCounterTicks.receipts SourceParallelInstallBody.Packet(SourcePromiseCallerPhysical.scheduler before)++replies.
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
 destruct(SourcePromiseCallerReleaseControlled.complete mode fuel pins ds hash parts base gate jobs owner key signalled deps answer
 Signalled SignalFree Counters At Phase SignalFrame Empty QueueUnowned)
 as(after & replies & Run & Final & OutFree & OutAt & Keys & Receipts & Kept & OutCounters & OutRecords & OutPhase & OutMutex & PromiseFrame & WaitFrame & MutexFrame & RecordFrame & Physical).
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
 exists after,deps,replies,cell;split.
 - exists published,signalled;split;[exact Publish|split;[exact Signal|exact Physical]].
 - split;[exact Whole|split;[exact Final|split;[exact OutFree|split;[exact AfterReady|split;[exact Row|split;[exact Keys|split]]]]]].
   + rewrite SameRecords;exact Stored.
   + split;[exact Value|split].
     * exact(SourcePromisePublishCall.packet_exact mode fuel pins ds hash parts base gate jobs owner key packet before published after Parts Prefix Ready Publish Tail).
     * split;[exact OutAt|].
       rewrite Receipts,Scheduler.
       destruct Footprint as[[Counts[Buffers[Locals[Raw Ledger]]]]Rest];rewrite Ledger;reflexivity.
Qed.
End Program.
End SourcePromiseInstallerControlledTail.
Print Assumptions SourcePromiseInstallerControlledTail.actual.
Print Assumptions SourcePromiseInstallerControlledTail.packet_exact.
Print Assumptions SourcePromiseInstallerControlledTail.complete.
