(** Shared resources while waitDone owns or sleeps on the commit mutex.
    Record/counter/scheduler and reference readiness remain available;
    the commit mutex phase is tracked by the actual wait-loop control. *)
From ConLeche Require Import Syntax SourceParallelInstallBody SourceSchedulerQueueActorAmbientExecution
 SourceSchedulerQueueActorRecordReady SourceSchedulerPublicationReleaseReady SourceTypedRefGetCall
 SourceTypedRefProtocol SourceSchedulerMutex SourceSchedulerMutexFinite SourceCommitSignalMutex.
Unset Implicit Arguments.
Module SourceParallelWaitResources.
Section Program.
Variables(ds:list Declaration)(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Ready who s:=
 SourceSchedulerQueueActorAmbientExecution.Valid SourceParallelInstallBody.Packet hash base gate ds jobs(SourceParallelInstallBody.scheduler s) /\
 SourceSchedulerQueueActorRecordReady.Ready SourceParallelInstallBody.Packet who(SourceParallelInstallBody.scheduler s) /\
 SourceSchedulerPublicationReleaseReady.Ready SourceParallelInstallBody.Packet who(SourceParallelInstallBody.scheduler s) /\
 SourceTypedRefGetCall.Available nat unit who(SourceParallelInstallBody.waiting s) /\ (exists value,SourceTypedRefProtocol.Good value(SourceParallelInstallBody.waiting s)) /\
 SourceSchedulerMutex.Valid(SourceParallelInstallBody.mutex s) /\ SourceSchedulerMutexFinite.Good(SourceParallelInstallBody.mutex s).
Theorem from_body who s:SourceParallelInstallBody.Resources ds hash base gate jobs who s->Ready who s.
Proof. intros(Valid & Records & Release & Available & Good & Mutex & Finite & Free & Owner);split;[exact Valid|split;[exact Records|split;[exact Release|split;[exact Available|split;[exact Good|split;assumption]]]]]. Qed.
Theorem restored who s:Ready who s->SourceCommitSignalMutex.Free who(SourceParallelInstallBody.mutex s)->SourceSchedulerMutex.owner(SourceParallelInstallBody.mutex s)=None->
 SourceParallelInstallBody.Resources ds hash base gate jobs who s.
Proof. intros(Valid & Records & Release & Available & Good & Mutex & Finite)Free Owner;split;[exact Valid|split;[exact Records|split;[exact Release|split;[exact Available|split;[exact Good|split;[exact Mutex|split;[exact Finite|split;assumption]]]]]]]. Qed.
End Program.
End SourceParallelWaitResources.
Print Assumptions SourceParallelWaitResources.restored.
