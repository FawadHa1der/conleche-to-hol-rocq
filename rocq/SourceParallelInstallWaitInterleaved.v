(** A concrete source-order interleaving: computed publication and real
    installer notification wake the commit reader; it reacquires, returns
    the exact packet and accounts; the installer then releases all real
    dependents and returns its continuation. This is a finite path, not
    a fairness or all-source-interleavings theorem. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelInstallBody SourceParallelWaitResources SourceParallelWaitResume
 SourceDiagnosticPublicationObservers SourceDiagnosticSharedPublication SourceDiagnosticInstallPublication
 SourceDiagnosticPromiseView SourceDiagnosticConstructedInstall SourceWorkerSlotPrefix SourcePromiseProtocol
 SourceSchedulerQueueActorRecordReady SourceSchedulerPublicationReleaseReady SourceSchedulerQueueActorPublish
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerDonePackets SourceInstallDoneArray
 SourceInstallPublicationControl SourceTypedRefProtocol SourceTypedRefGetCall SourceCommitSignalMutex SourceSchedulerMutex
 SourceParallelInstallTiming SourceParallelPublicationHandoff SourceParallelWaitResumeWorker SourceParallelWaitResumeExecution
 SourceDependencyGraph SourceSchedulerGlobalState SourceSchedulerQueueActorCounterTicks SourceReleaseFrameLifecycle SourceSchedulerReleaseTraversal.
From ConLeche Require Import SourceParallelPublicationWaitReady SourceParallelReleaseAfterWait.
Unset Implicit Arguments.
Module SourceParallelInstallWaitInterleaved.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Run worker reader key s countersBefore t0 t1 out countersAfter replies:=exists waited deps,
 SourceParallelPublicationHandoff.Run mode fuel pins ds hash parts base gate jobs worker reader key s countersBefore t0 t1 waited countersAfter /\
 nth_error(SourceDependencyGraph.run hash base gate ds jobs)key=Some deps /\
 SourceParallelReleaseAfterWait.Run ds hash base gate jobs worker key deps waited out replies.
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
 SourceParallelInstallTiming.Clock t1->exists out countersAfter replies,
 Run worker reader key s countersBefore t0 t1 out countersAfter replies /\
 SourceParallelInstallBody.Resources ds hash base gate jobs worker out /\
 SourceSchedulerDonePackets.Holds SourceParallelInstallBody.Packet key(SourceDiagnosticInstallPublication.expected mode fuel pins ds hash parts key)(SourceParallelInstallBody.scheduler out) /\
 SourceSchedulerQueueActorAmbientExecution.Runs SourceParallelInstallBody.Packet hash base gate ds jobs(SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.scheduler out) /\
 SourceTypedRefGetCall.Available(list nat)unit reader countersAfter /\ (exists value,SourceTypedRefProtocol.Good value countersAfter).
Proof.
 intros Parts Inside Initial Prefix ReaderReady WorkerRecords WorkerRelease At Ticket Cell WorkerWait Free Owner Sleeping CounterGood CounterReady Clock.
 destruct(SourceParallelPublicationWaitReady.complete mode fuel pins ds hash parts base gate jobs worker reader key s cell countersBefore counterValue t0 t1
 Parts Inside Initial Prefix ReaderReady WorkerRecords WorkerRelease At Ticket Cell WorkerWait Free Owner Sleeping CounterGood CounterReady Clock)
 as(waited & countersAfter & deps & Handoff & ReaderResources & WorkerResources & Row & Frame & Packet & PrefixRun & Available & Good).
 destruct(SourceParallelReleaseAfterWait.complete ds hash base gate jobs worker key deps waited WorkerResources Frame)
 as(out & replies & Released & OutResources & Cursor).
 pose proof Released as Details;destruct Details as(Actual & Keys & Receipts & Actor & Promises & Waiting & Mutex).
 exists out,countersAfter,replies;split.
 - exists waited,deps;split;[exact Handoff|split;assumption].
 - split;[exact OutResources|split].
   + eapply SourceSchedulerDonePackets.history;[exact Actual|exact(proj1 WorkerResources)|exact Packet].
   + split;[eapply SourceSchedulerQueueActorAmbientExecution.append;[exact PrefixRun|exact Actual]|split;assumption].
Qed.
End Program.
End SourceParallelInstallWaitInterleaved.
Print Assumptions SourceParallelInstallWaitInterleaved.complete.
