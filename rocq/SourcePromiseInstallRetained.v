(** Concrete installer return with its ready head retained for the
    commit thread. Promise, record, wait and mutex effects are the actual
    noMark=true body; deferRecord is a subsequent caller action. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceDiagnosticSharedInstallResources SourceDiagnosticSharedInstallNoMark
 SourceDiagnosticInstallPacket SourceDiagnosticPromiseView SourcePromiseProtocol SourceSchedulerQueueActorState
 SourceTypedRefProtocol SourceSchedulerMutex SourceSchedulerMutexFinite SourceCommitSignalMutex SourceTypedRefGetCall
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorRecordReady SourceSchedulerPublicationReleaseReady
 SourceSchedulerQueueActorPublish SourceInstallPublicationControl.
Unset Implicit Arguments.
From ConLeche Require Import SourceParallelInstallBody SourcePromiseInstallBody SourceParallelInstallRetained SourcePromiseSharedRetained SourcePromiseWorkerExecution SourceSchedulerQueueActorCursorEntry.
Module SourcePromiseInstallRetained.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem complete who key s checked packet cell:
 SourcePromiseWorkerExecution.Run mode fuel pins ds hash parts(SourceParallelInstallBody.promises s)who key checked packet->
 SourceParallelInstallBody.Resources ds hash base gate jobs who s->nth_error(SourceSchedulerQueueActorPublish.records SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler s))key=Some cell->SourceInstallPublicationControl.ticket SourceParallelInstallBody.Packet cell=SourceInstallPublicationControl.Held who->
 exists out continuation,SourcePromiseInstallBody.Run mode fuel pins ds hash parts base gate jobs who key s out packet continuation /\ SourceParallelInstallRetained.Retained ds hash base gate jobs who continuation out /\
 SourceParallelInstallBody.promises out=checked /\ SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler out)=SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler s).
Proof.
 intros Computed [Valid[RecordReady[ReleaseReady[WaitReady[[value WaitGood][MutexValid[Finite[Free Owner]]]]]]]]At Ticket.
 destruct(SourcePromiseSharedRetained.complete mode fuel pins ds hash parts base gate jobs(SourceParallelInstallBody.promises s)(SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.waiting s)(SourceParallelInstallBody.mutex s)who key checked packet cell value
 Computed Valid RecordReady ReleaseReady At Ticket WaitGood WaitReady MutexValid Finite Free Owner)
 as(out & waitOut & mutexOut & continuation & Run & Actual & OutValid & Phase & WaitAfter & WaitLast & MutexAfter & FiniteAfter & FreeAfter & OwnerAfter & RecordsAfter & ReleaseAfter & Cursor).
 exists(SourceParallelInstallBody.mkState checked out waitOut mutexOut),continuation;split;[exact Run|split;[|split;[reflexivity|exact Cursor]]].
 split;[exact OutValid|split;[exact RecordsAfter|split;[exact ReleaseAfter|split;[exact WaitAfter|split;[exact WaitLast|split;[exact MutexAfter|split;[exact FiniteAfter|split;assumption]]]]]]].
Qed.
End Program.
End SourcePromiseInstallRetained.
