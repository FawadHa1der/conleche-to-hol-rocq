(** Fresh promises are a derived invariant of initialized ordinary
    installation. Actual claims and scheduler operations preserve it;
    actual publication changes only its spent record's promise. Cleanup
    after abandonment requires its separate cancellation invariant. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelInstallBody SourceParallelWorkerInitial
 SourceSchedulerClaimPromises SourceSchedulerClaimFreshPromise SourcePromiseClaimInvariant SourcePromisePublicationFrame
 SourceDiagnosticSharedPublication SourceDiagnosticSharedInstallNoMark SourceDiagnosticPromiseView
 SourcePromiseProtocol SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorTake
 SourceSchedulerQueueActorExecution SourceInstallPublicationControl.
Unset Implicit Arguments.
Module SourceParallelPromiseInvariant.
Definition Holds s:=SourceSchedulerClaimPromises.Holds SourceDiagnosticPromiseView.Slot SourceParallelInstallBody.Packet(SourceParallelInstallBody.promises s)(SourceParallelInstallBody.scheduler s).
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem initial:Holds(SourceParallelWorkerInitial.initial ds hash base gate jobs).
Proof. apply SourceSchedulerClaimPromises.initial. Qed.
Theorem frame s out:
 SourceSchedulerQueueActorAmbientExecution.Runs SourceParallelInstallBody.Packet hash base gate ds jobs(SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.scheduler out)->
 SourceSchedulerQueueActorAmbientExecution.Valid SourceParallelInstallBody.Packet hash base gate ds jobs(SourceParallelInstallBody.scheduler s)->
 SourceParallelInstallBody.promises out=SourceParallelInstallBody.promises s->Holds s->Holds out.
Proof. intros Run Valid Promises Before;unfold Holds;rewrite Promises;eapply SourceSchedulerClaimPromises.history;[exact Run|exact Valid|exact Before]. Qed.
Theorem claimed who key s out:
 SourceParallelInstallBody.Resources ds hash base gate jobs who s->Holds s->
 SourceSchedulerQueueActorTake.Result SourceParallelInstallBody.Packet who key(SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.scheduler out)true->
 SourceParallelInstallBody.promises out=SourceParallelInstallBody.promises s->
 nth_error(SourceParallelInstallBody.promises out)key=Some(SourcePromiseProtocol.initial SourceDiagnosticPromiseView.Slot).
Proof.
 intros Resources Before Claim Promises;rewrite Promises.
 eapply SourceSchedulerClaimFreshPromise.successful;[exact(proj1(proj1 Resources))|exact Before|exact Claim].
Qed.
Theorem publication states s who key next out deps:
 SourceDiagnosticSharedPublication.Run mode fuel pins ds hash parts base gate jobs states s who key next out deps->
 SourceSchedulerQueueActorAmbientExecution.Valid SourceParallelInstallBody.Packet hash base gate ds jobs s->
 SourceSchedulerClaimPromises.Holds SourceDiagnosticPromiseView.Slot SourceParallelInstallBody.Packet states s->
 SourceSchedulerClaimPromises.Holds SourceDiagnosticPromiseView.Slot SourceParallelInstallBody.Packet next out.
Proof.
 intros[Promise Executed Stored Dependencies Frame]Valid Before.
 pose proof(SourceSchedulerClaimPromises.history SourceDiagnosticPromiseView.Slot SourceParallelInstallBody.Packet states hash base gate ds jobs s out Executed Valid Before)as After.
 destruct Stored as(cell & At & Value & Spent).
 eapply SourcePromiseClaimInvariant.changed;[exact After|exact At|exact Spent|].
 eapply SourcePromisePublicationFrame.others;exact Promise.
Qed.
Theorem body who key s out packet continuation:
 SourceParallelInstallBody.Body mode fuel pins ds hash parts base gate jobs who key s out packet continuation->
 SourceParallelInstallBody.Resources ds hash base gate jobs who s->Holds s->Holds out.
Proof.
 intros Run Resources Before;unfold SourceParallelInstallBody.Body in Run.
 destruct Run as[published deps replies collected Published Signal Collect Receipts Keys Buffer Queue Actor PacketEq ContinuationEq].
 pose proof Published as Details;destruct Details as[Promise Executed Stored Dependencies Frame].
 pose proof(publication _ _ _ _ _ _ _ Published(proj1 Resources)Before)as PublishedPromises.
 pose proof(SourceSchedulerQueueActorAmbientExecution.history SourceParallelInstallBody.Packet hash base gate ds jobs _ _ Executed(proj1 Resources))as PublishedValid.
 pose proof(SourceSchedulerQueueActorAmbientExecution.lift SourceParallelInstallBody.Packet hash base gate ds jobs _ _ Collect)as CollectRun.
 pose proof(SourceSchedulerQueueActorAmbientExecution.history SourceParallelInstallBody.Packet hash base gate ds jobs _ _ CollectRun PublishedValid)as CollectedValid.
 eapply SourceSchedulerClaimPromises.history;[exact Queue|exact CollectedValid|].
 eapply SourceSchedulerClaimPromises.history;[exact CollectRun|exact PublishedValid|exact PublishedPromises].
Qed.
End Program.
End SourceParallelPromiseInvariant.
Print Assumptions SourceParallelPromiseInvariant.body.
