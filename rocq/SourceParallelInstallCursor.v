(** Concrete installAndPublish state and repeatable call resources.
    The no-mark branch executes the computed installer, promise resolve,
    real record store, commit handshake and dependency release. Logical
    prefix/fresh-promise conditions remain explicit until the enclosing
    asynchronous promise invariant is discharged. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceDiagnosticSharedInstallResources SourceDiagnosticSharedInstallNoMark
 SourceDiagnosticInstallPacket SourceDiagnosticPromiseView SourcePromiseProtocol SourceSchedulerQueueActorState
 SourceTypedRefProtocol SourceSchedulerMutex SourceSchedulerMutexFinite SourceCommitSignalMutex SourceTypedRefGetCall
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorRecordReady SourceSchedulerPublicationReleaseReady
 SourceSchedulerQueueActorPublish SourceInstallPublicationControl SourceWorkerSlotPrefix SourceDiagnosticConstructedInstall
 SourceDiagnosticInstallPublication.
Unset Implicit Arguments.
From ConLeche Require Import SourceParallelInstallBody SourceDiagnosticSharedInstallCursor SourceSchedulerQueueActorCursorEntry.
Module SourceParallelInstallCursor.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem complete who key s cell:0<parts->key<length ds->
 nth_error(SourceParallelInstallBody.promises s)key=Some(SourcePromiseProtocol.initial SourceDiagnosticPromiseView.Slot)->
 SourceWorkerSlotPrefix.EqualBefore key(SourceDiagnosticPromiseView.snapshot(SourceParallelInstallBody.promises s))(SourceDiagnosticConstructedInstall.slots mode fuel pins ds hash parts)->
 SourceParallelInstallBody.Resources ds hash base gate jobs who s->nth_error(SourceSchedulerQueueActorPublish.records SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler s))key=Some cell->SourceInstallPublicationControl.ticket SourceParallelInstallBody.Packet cell=SourceInstallPublicationControl.Held who->
 exists out continuation,SourceParallelInstallBody.Body mode fuel pins ds hash parts base gate jobs who key s out(SourceDiagnosticInstallPublication.expected mode fuel pins ds hash parts key)continuation /\ SourceParallelInstallBody.Resources ds hash base gate jobs who out /\
 SourceWorkerSlotPrefix.EqualBefore(S key)(SourceDiagnosticPromiseView.snapshot(SourceParallelInstallBody.promises out))(SourceDiagnosticConstructedInstall.slots mode fuel pins ds hash parts) /\ SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler out)=SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler s).
Proof.
 intros Parts Inside Initial Prefix [Valid[RecordReady[ReleaseReady[WaitReady[[value WaitGood][MutexValid[Finite[Free Owner]]]]]]]]At Ticket.
 destruct(SourceDiagnosticSharedInstallCursor.complete mode fuel pins ds hash parts base gate jobs(SourceParallelInstallBody.promises s)(SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.waiting s)(SourceParallelInstallBody.mutex s)who key cell value
 Parts Inside Initial Prefix Valid RecordReady ReleaseReady At Ticket WaitGood WaitReady MutexValid Finite Free Owner)
 as(next & out & waitOut & mutexOut & continuation & Run & Actual & OutValid & Phase & After & WaitAfter & WaitLast & MutexAfter & FiniteAfter & FreeAfter & OwnerAfter & RecordsAfter & ReleaseAfter & Cursor).
 exists(SourceParallelInstallBody.mkState next out waitOut mutexOut),continuation;split;[exact Run|split;[|split;[exact After|exact Cursor]]].
 split;[exact OutValid|split;[exact RecordsAfter|split;[exact ReleaseAfter|split;[exact WaitAfter|split;[exact WaitLast|split;[exact MutexAfter|split;[exact FiniteAfter|split;assumption]]]]]]].
Qed.
End Program.
End SourceParallelInstallCursor.
Print Assumptions SourceParallelInstallCursor.complete.
