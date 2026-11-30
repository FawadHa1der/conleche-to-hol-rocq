(** Actual computed publication and waiting return retain the installer
    resources and active release frame for its pending dependency suffix.
    The actual computed installer publication preserves a sleeping
    commit reader's resources. Its actual notification/reacquisition
    path then returns that publication's exact expected packet. Reader
    eligibility after publication is derived, not supplied separately. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelInstallBody SourceParallelWaitResources SourceParallelWaitResume
 SourceDiagnosticPublicationObservers SourceDiagnosticSharedPublication SourceDiagnosticInstallPublication
 SourceDiagnosticPromiseView SourceDiagnosticConstructedInstall SourceWorkerSlotPrefix SourcePromiseProtocol
 SourceSchedulerQueueActorRecordReady SourceSchedulerPublicationReleaseReady SourceSchedulerQueueActorPublish
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerDonePackets SourceInstallDoneArray
 SourceInstallPublicationControl SourceTypedRefProtocol SourceTypedRefGetCall SourceCommitSignalMutex SourceSchedulerMutex
 SourceParallelInstallTiming SourceParallelPublicationHandoff SourceParallelWaitResumeWorker SourceParallelWaitResumeExecution
 SourceDependencyGraph SourceSchedulerGlobalState SourceSchedulerQueueActorCounterTicks SourceReleaseFrameLifecycle SourceSchedulerReleaseTraversal.
Unset Implicit Arguments.
Module SourceParallelPublicationWaitReady.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem complete worker reader key s cell countersBefore counterValue t0 t1:
 0<parts->key<length ds->
 nth_error(SourceParallelInstallBody.promises s)key=Some(SourcePromiseProtocol.initial SourceDiagnosticPromiseView.Slot)->
 SourceWorkerSlotPrefix.EqualBefore key(SourceDiagnosticPromiseView.snapshot(SourceParallelInstallBody.promises s))(SourceDiagnosticConstructedInstall.slots mode fuel pins ds hash parts)->
 SourceParallelWaitResources.Ready ds hash base gate jobs reader s->
 SourceSchedulerQueueActorRecordReady.Ready SourceParallelInstallBody.Packet worker(SourceParallelInstallBody.scheduler s)->
 SourceSchedulerPublicationReleaseReady.Ready SourceParallelInstallBody.Packet worker(SourceParallelInstallBody.scheduler s)->
 nth_error(SourceSchedulerQueueActorPublish.records SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler s))key=Some cell->
 SourceInstallPublicationControl.ticket SourceParallelInstallBody.Packet cell=SourceInstallPublicationControl.Held worker->
 SourceTypedRefProtocol.cell(SourceParallelInstallBody.waiting s)=Some(S key)->
 SourceTypedRefGetCall.Available nat unit worker(SourceParallelInstallBody.waiting s)->
 SourceCommitSignalMutex.Free worker(SourceParallelInstallBody.mutex s)->
 SourceSchedulerMutex.owner(SourceParallelInstallBody.mutex s)=None->
 SourceSchedulerMutex.threads(SourceParallelInstallBody.mutex s)reader=SourceSchedulerMutex.Sleeping->
 @SourceTypedRefProtocol.Good(list nat)unit counterValue countersBefore->SourceTypedRefGetCall.Available(list nat)unit reader countersBefore->
 SourceParallelInstallTiming.Clock t1->exists out countersAfter deps,
 SourceParallelPublicationHandoff.Run mode fuel pins ds hash parts base gate jobs worker reader key s countersBefore t0 t1 out countersAfter /\
 SourceParallelInstallBody.Resources ds hash base gate jobs reader out /\ SourceParallelInstallBody.Resources ds hash base gate jobs worker out /\
 nth_error(SourceDependencyGraph.run hash base gate ds jobs)key=Some deps /\
 nth_error(SourceSchedulerGlobalState.frames SourceParallelInstallBody.Packet(SourceSchedulerQueueActorCounterTicks.scheduler SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler out)))key=Some(SourceReleaseFrameLifecycle.mkSlot(SourceSchedulerReleaseTraversal.initial deps)true) /\
 SourceSchedulerDonePackets.Holds SourceParallelInstallBody.Packet key(SourceDiagnosticInstallPublication.expected mode fuel pins ds hash parts key)(SourceParallelInstallBody.scheduler out) /\
 SourceSchedulerQueueActorAmbientExecution.Runs SourceParallelInstallBody.Packet hash base gate ds jobs(SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.scheduler out) /\
 SourceTypedRefGetCall.Available(list nat)unit reader countersAfter /\ (exists value,SourceTypedRefProtocol.Good value countersAfter).
Proof.
 intros Parts Inside Initial Prefix ReaderReady WorkerRecords WorkerRelease At Ticket Cell WorkerWait Free Owner Sleeping CounterGood CounterReady Clock.
 pose proof ReaderReady as Details;destruct Details as(Valid & ReaderRecords & ReaderRelease & ReaderWait & WaitGood & MutexValid & Finite).
 destruct(SourceDiagnosticPublicationObservers.complete mode fuel pins ds hash parts base gate jobs(SourceParallelInstallBody.promises s)(SourceParallelInstallBody.scheduler s)worker key cell
 Parts Inside Initial Prefix Valid WorkerRecords WorkerRelease At Ticket)
 as(next & shared & deps & Published & Exact & AfterPrefix & AfterValid & AfterWorkerRecords & AfterWorkerRelease & Stable & Observers).
 set(published:=SourceParallelInstallBody.mkState next shared(SourceParallelInstallBody.waiting s)(SourceParallelInstallBody.mutex s)).
 assert(PublishedReady:SourceParallelWaitResources.Ready ds hash base gate jobs reader published).
 { split;[exact AfterValid|split;[apply Observers;exact ReaderRecords|split;[eapply SourceSchedulerPublicationReleaseReady.stable;[exact Stable|exact ReaderRelease]|split;[exact ReaderWait|split;[exact WaitGood|split;assumption]]]]]. }
 assert(Packet:SourceSchedulerDonePackets.Holds SourceParallelInstallBody.Packet key(SourceDiagnosticInstallPublication.expected mode fuel pins ds hash parts key)shared).
 { destruct(SourceDiagnosticSharedPublication.stored mode fuel pins ds hash parts base gate jobs _ _ worker key next shared deps Published)as(stored & Lookup & Stored & Spent).
   rewrite Exact in Stored;eapply SourceInstallDoneArray.stored;[exact Lookup| |exact Stored|exact Spent].
   eapply SourceSchedulerQueueActorRecordReady.valid_at;[exact(proj1 AfterValid)|exact Lookup]. }
 destruct(SourceParallelWaitResumeWorker.complete ds hash base gate jobs worker reader key(SourceDiagnosticInstallPublication.expected mode fuel pins ds hash parts key)published countersBefore counterValue t0 t1
 PublishedReady AfterWorkerRecords AfterWorkerRelease Cell WorkerWait Free Owner Sleeping Packet CounterGood CounterReady Clock)
 as(out & countersAfter & Resumed & Resources & WorkerResources & ReleaseFrames & OutPacket & Available & Good).
 pose proof(SourceParallelWaitResumeExecution.actual ds hash base gate jobs worker reader key(SourceDiagnosticInstallPublication.expected mode fuel pins ds hash parts key)published countersBefore t0 t1 out countersAfter Resumed)as Actual.
 exists out,countersAfter,deps;split.
 - exists published,deps;split;[exact Published|split;[reflexivity|split;[reflexivity|exact Resumed]]].
 - split;[exact Resources|split;[exact WorkerResources|split]].
   + exact(SourceDiagnosticSharedPublication.dependencies mode fuel pins ds hash parts base gate jobs _ _ worker key next shared deps Published).
   + split.
     * unfold SourceSchedulerQueueActorCounterTicks.Frames in ReleaseFrames;rewrite ReleaseFrames.
       exact(SourceDiagnosticSharedPublication.frame mode fuel pins ds hash parts base gate jobs _ _ worker key next shared deps Published).
     * split;[exact OutPacket|split].
       -- eapply SourceSchedulerQueueActorAmbientExecution.append;[exact(SourceDiagnosticSharedPublication.executed mode fuel pins ds hash parts base gate jobs _ _ worker key next shared deps Published)|exact Actual].
       -- split;assumption.
Qed.
End Program.
End SourceParallelPublicationWaitReady.
Print Assumptions SourceParallelPublicationWaitReady.complete.
