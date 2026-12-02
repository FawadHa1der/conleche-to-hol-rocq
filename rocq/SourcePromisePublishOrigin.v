(** The actual publication call exposes its reached worker packet.
    A valid record index excludes the source missing-index branch, so the
    ready-phase premise is derived from invocation control, not supplied
    as a separate packet correctness certificate. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromisePublishCall SourcePromiseCallerScheduler
 SourcePromiseCallerRecordHistory SourceInstallPublicationArray SourcePromiseFineSchedulerExecution
 SourcePromiseFinePhase SourcePromiseFineHistory SourceParallelInstallBody SourcePromiseClaimAcquired.
Unset Implicit Arguments.
Module SourcePromisePublishOrigin.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat)
 (packet:SourceParallelInstallBody.Packet).
Theorem ready before after:
 SourcePromisePublishCall.Runs mode fuel pins ds hash parts base gate jobs owner key packet
 (SourcePromisePublishCall.state before SourcePromisePublishCall.Begin)(SourcePromisePublishCall.state after SourcePromisePublishCall.Done)->
 nth_error(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared before))key<>None->
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared before)owner=SourcePromiseFinePhase.Ready key packet.
Proof.
 intro Call;remember(SourcePromisePublishCall.state before SourcePromisePublishCall.Begin)as start eqn:Start.
 remember(SourcePromisePublishCall.state after SourcePromisePublishCall.Done)as finish eqn:Finish.
 destruct Call as[s|s mid out First Rest].
 - rewrite Start in Finish;discriminate.
 - subst s;intro Present.
   inversion First as[s Missing|s cell next event scheduler Free Ready At Call Physical Records|s foreignOut Foreign|s cell old Pending At Reply];subst.
   + contradiction.
   + exact Ready.
Qed.
Theorem indexed_ready before after:
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)before->
 key<length ds->
 SourcePromisePublishCall.Runs mode fuel pins ds hash parts base gate jobs owner key packet
 (SourcePromisePublishCall.state before SourcePromisePublishCall.Begin)(SourcePromisePublishCall.state after SourcePromisePublishCall.Done)->
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared before)owner=SourcePromiseFinePhase.Ready key packet.
Proof.
 intros Prefix Bound Call;apply(ready before after Call).
 destruct(SourcePromiseCallerRecordHistory.record_history mode fuel pins ds hash parts base gate jobs before Prefix)as[events History].
 pose proof(SourceInstallPublicationArray.length_preserved SourceParallelInstallBody.Packet _ _ _ History)as Size.
 unfold SourceInstallPublicationArray.initial in Size;rewrite repeat_length in Size.
 apply nth_error_Some;rewrite Size;exact Bound.
Qed.
Theorem packet_exact before after final:
 0<parts->SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)before->
 key<length ds->
 SourcePromisePublishCall.Runs mode fuel pins ds hash parts base gate jobs owner key packet
 (SourcePromisePublishCall.state before SourcePromisePublishCall.Begin)(SourcePromisePublishCall.state after SourcePromisePublishCall.Done)->
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs after final->
 packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared final)))key.
Proof.
 intros Parts Prefix Bound Call Later.
 eapply SourcePromisePublishCall.packet_exact;[exact Parts|exact Prefix|eapply indexed_ready;[exact Prefix|exact Bound|exact Call]|exact Call|exact Later].
Qed.
End Program.
End SourcePromisePublishOrigin.
Print Assumptions SourcePromisePublishOrigin.packet_exact.
