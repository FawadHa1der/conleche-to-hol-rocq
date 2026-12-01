(** The executed whole-worker prefix supplies the installer in the
    shared caller state. The actual store, notification and release
    restore reusable resources without a canonical-prefix premise. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelInstallBody
 SourcePromiseSharedNoMark SourcePromiseWorkerExecution SourcePromiseArrayHistory
 SourceDeferredPromiseLookup SourceSchedulerQueueActorAmbientExecution
 SourceSchedulerQueueActorPublish SourceInstallPublicationControl
 SourceDiagnosticInstallPacket SourceDiagnosticPromiseView SourcePredictionLookup SourcePublishedCommit.
Unset Implicit Arguments.
Module SourcePromiseInstallBody.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Run who key s out packet continuation:=
 SourcePromiseSharedNoMark.Run mode fuel pins ds hash parts base gate jobs
 (SourceParallelInstallBody.promises s)(SourceParallelInstallBody.scheduler s)
 (SourceParallelInstallBody.waiting s)(SourceParallelInstallBody.mutex s)who key
 (SourceParallelInstallBody.promises out)(SourceParallelInstallBody.scheduler out)
 (SourceParallelInstallBody.waiting out)(SourceParallelInstallBody.mutex out)packet continuation.
Theorem complete who key s checked packet cell:
 SourcePromiseWorkerExecution.Run mode fuel pins ds hash parts
 (SourceParallelInstallBody.promises s)who key checked packet->
 SourceParallelInstallBody.Resources ds hash base gate jobs who s->
 nth_error(SourceSchedulerQueueActorPublish.records SourceParallelInstallBody.Packet
 (SourceParallelInstallBody.scheduler s))key=Some cell->
 SourceInstallPublicationControl.ticket SourceParallelInstallBody.Packet cell=SourceInstallPublicationControl.Held who->
 exists out continuation,Run who key s out packet continuation /\
 SourceParallelInstallBody.Resources ds hash base gate jobs who out /\
 SourceSchedulerQueueActorAmbientExecution.Runs SourceParallelInstallBody.Packet hash base gate ds jobs
 (SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.scheduler out) /\
 SourceParallelInstallBody.promises out=checked /\
 SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot
 (SourceParallelInstallBody.promises s)(SourceParallelInstallBody.promises out).
Proof.
 intros Computed [Valid[Records[Release[WaitReady[[value WaitGood][MutexValid[Finite[Free Owner]]]]]]]] At Ticket.
 destruct(SourcePromiseSharedNoMark.complete mode fuel pins ds hash parts base gate jobs
 (SourceParallelInstallBody.promises s)(SourceParallelInstallBody.scheduler s)
 (SourceParallelInstallBody.waiting s)(SourceParallelInstallBody.mutex s)who key checked packet cell value
 Computed Valid Records Release At Ticket WaitGood WaitReady MutexValid Finite Free Owner)
 as(next & waitingOut & mutexOut & continuation & Body & Actual & OutValid & Phase
 & WaitAfter & WaitLast & MutexAfter & FiniteAfter & FreeAfter & OwnerAfter & RecordsAfter & ReleaseAfter).
 exists(SourceParallelInstallBody.mkState checked next waitingOut mutexOut),continuation.
 split;[exact Body|split].
 - split;[exact OutValid|split;[exact RecordsAfter|split;[exact ReleaseAfter|split;[exact WaitAfter|split;[exact WaitLast|split;[exact MutexAfter|split;[exact FiniteAfter|split;assumption]]]]]]].
 - split;[exact Actual|split;[reflexivity|]].
   exact(SourcePromiseWorkerExecution.progress mode fuel pins ds hash parts
   (SourceParallelInstallBody.promises s)who key checked packet Computed).
Qed.
Theorem exact who key s out packet continuation final:
 0<parts->Run who key s out packet continuation->
 SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot(SourceParallelInstallBody.promises out)final->
 packet=SourceDiagnosticInstallPacket.computed mode fuel pins ds hash(SourcePredictionLookup.actual ds hash parts)
 (SourceDiagnosticPromiseView.snapshot final)(SourcePublishedCommit.counters ds hash parts)key.
Proof.
 intros Parts Body Later;eapply SourcePromiseSharedNoMark.exact;
 [exact Parts|exact Body|exact Later].
Qed.
End Program.
End SourcePromiseInstallBody.
