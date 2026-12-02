(** A literal publication of an initialized ready worker resets its
    installer phase to Idle. Its real foreign interleavings preserve that
    phase until the swap reply is consumed. Missing records are excluded by
    the held-record invariant derived from the same caller execution. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceDeferredBase SourcePromisePublishCall
 SourcePromiseCallerPhaseFrame SourcePromiseCallerScheduler SourcePromiseFineSchedulerExecution
 SourcePromiseFineGlobalExecution SourcePromiseFineRecordAction SourcePromiseFinePhase
 SourcePromiseWorkerOwnership SourcePromiseClaimedPhase SourceParallelInstallBody.
Unset Implicit Arguments.
Module SourcePromisePublishPhase.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat)(packet:SourceParallelInstallBody.Packet).
Definition Holds s:=match SourcePromisePublishCall.control s with
 |SourcePromisePublishCall.Begin=>exists cell,nth_error(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared(SourcePromisePublishCall.machine s)))key=Some cell
 |_=>SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(SourcePromisePublishCall.machine s))owner=SourcePromiseFinePhase.Idle end.
Theorem one before after:SourcePromisePublishCall.Step mode fuel pins ds hash parts base gate jobs owner key packet before after->Holds before->Holds after.
Proof.
 intro Run;destruct Run as[s Missing|s cell next event scheduler Free Ready At Call Physical Records|s out Foreign|s cell old Pending At Reply];intro Before;cbn[Holds SourcePromisePublishCall.control SourcePromisePublishCall.machine]in *.
 - destruct Before as[cell At];rewrite Missing in At;discriminate.
 - change((if owner=?owner then SourcePromiseFinePhase.Idle else SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared s)owner)=SourcePromiseFinePhase.Idle);rewrite Nat.eqb_refl;reflexivity.
 - rewrite(SourcePromiseCallerPhaseFrame.caller mode fuel pins ds hash parts base gate jobs owner s out Foreign);exact Before.
 - exact Before.
Qed.
Theorem history before after:SourcePromisePublishCall.Runs mode fuel pins ds hash parts base gate jobs owner key packet before after->Holds before->Holds after.
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply one;eassumption]. Qed.
Theorem finished before after:
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)before->
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared before)owner=SourcePromiseFinePhase.Ready key packet->
 SourcePromisePublishCall.Runs mode fuel pins ds hash parts base gate jobs owner key packet(SourcePromisePublishCall.state before SourcePromisePublishCall.Begin)(SourcePromisePublishCall.state after SourcePromisePublishCall.Done)->
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared after)owner=SourcePromiseFinePhase.Idle.
Proof.
 intros Prefix Ready Call.
 assert(Own:SourcePromiseClaimedPhase.Owns(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared before))owner key).
 { apply(SourcePromiseWorkerOwnership.caller mode fuel pins ds hash parts base gate jobs before Prefix owner key);rewrite Ready;reflexivity. }
 destruct Own as[cell[At Ticket]].
 change(Holds(SourcePromisePublishCall.state after SourcePromisePublishCall.Done)).
 eapply history;[exact Call|exists cell;exact At].
Qed.
End Program.
End SourcePromisePublishPhase.
Print Assumptions SourcePromisePublishPhase.finished.
