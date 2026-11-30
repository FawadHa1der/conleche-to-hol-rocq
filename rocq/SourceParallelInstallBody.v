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
Module SourceParallelInstallBody.
Definition Packet:=SourceDiagnosticInstallPacket.Packet.
Record State:=mkState{
 promises:list(SourcePromiseProtocol.State SourceDiagnosticPromiseView.Slot);
 scheduler:SourceSchedulerQueueActorState.State Packet;
 waiting:SourceTypedRefProtocol.State nat unit;
 mutex:SourceSchedulerMutex.State}.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Body who key s out packet continuation:=
 SourceDiagnosticSharedInstallNoMark.Run mode fuel pins ds hash parts base gate jobs(promises s)(scheduler s)(waiting s)(mutex s)who key
 (promises out)(scheduler out)(waiting out)(mutex out)packet continuation.
Definition Resources who s:=
 SourceSchedulerQueueActorAmbientExecution.Valid Packet hash base gate ds jobs(scheduler s) /\
 SourceSchedulerQueueActorRecordReady.Ready Packet who(scheduler s) /\
 SourceSchedulerPublicationReleaseReady.Ready Packet who(scheduler s) /\
 SourceTypedRefGetCall.Available nat unit who(waiting s) /\ (exists value,SourceTypedRefProtocol.Good value(waiting s)) /\
 SourceSchedulerMutex.Valid(mutex s) /\ SourceSchedulerMutexFinite.Good(mutex s) /\ SourceCommitSignalMutex.Free who(mutex s) /\ SourceSchedulerMutex.owner(mutex s)=None.
Theorem complete who key s cell:0<parts->key<length ds->
 nth_error(promises s)key=Some(SourcePromiseProtocol.initial SourceDiagnosticPromiseView.Slot)->
 SourceWorkerSlotPrefix.EqualBefore key(SourceDiagnosticPromiseView.snapshot(promises s))(SourceDiagnosticConstructedInstall.slots mode fuel pins ds hash parts)->
 Resources who s->nth_error(SourceSchedulerQueueActorPublish.records Packet(scheduler s))key=Some cell->SourceInstallPublicationControl.ticket Packet cell=SourceInstallPublicationControl.Held who->
 exists out continuation,Body who key s out(SourceDiagnosticInstallPublication.expected mode fuel pins ds hash parts key)continuation /\ Resources who out /\
 SourceWorkerSlotPrefix.EqualBefore(S key)(SourceDiagnosticPromiseView.snapshot(promises out))(SourceDiagnosticConstructedInstall.slots mode fuel pins ds hash parts).
Proof.
 intros Parts Inside Initial Prefix [Valid[RecordReady[ReleaseReady[WaitReady[[value WaitGood][MutexValid[Finite[Free Owner]]]]]]]]At Ticket.
 destruct(SourceDiagnosticSharedInstallResources.complete mode fuel pins ds hash parts base gate jobs(promises s)(scheduler s)(waiting s)(mutex s)who key cell value
 Parts Inside Initial Prefix Valid RecordReady ReleaseReady At Ticket WaitGood WaitReady MutexValid Finite Free Owner)
 as(next & out & waitOut & mutexOut & continuation & Run & Actual & OutValid & Phase & After & WaitAfter & WaitLast & MutexAfter & FiniteAfter & FreeAfter & OwnerAfter & RecordsAfter & ReleaseAfter).
 exists(mkState next out waitOut mutexOut),continuation;split;[exact Run|split;[|exact After]].
 split;[exact OutValid|split;[exact RecordsAfter|split;[exact ReleaseAfter|split;[exact WaitAfter|split;[exact WaitLast|split;[exact MutexAfter|split;[exact FiniteAfter|split;assumption]]]]]]].
Qed.
End Program.
End SourceParallelInstallBody.
Print Assumptions SourceParallelInstallBody.complete.
