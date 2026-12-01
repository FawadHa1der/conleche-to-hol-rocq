(** The true source tryTake branch obtains its publication permission
    from the actual initialized shared execution. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseClaimedPhase
 SourcePromiseFineSchedulerExecution SourcePromiseCallerRecordHistory SourcePromiseRecordCall SourcePromiseTakeReturned
 SourceInstallClaimReplyArray SourceInstallPublicationControl SourceParallelInstallBody SourceTypedRefProtocol.
Unset Implicit Arguments.
Module SourcePromiseClaimAcquired.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem held out key cell owner:SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)out->
 nth_error(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared out))key=Some cell->
 SourceTypedRefProtocol.threads(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell)owner=SourceTypedRefProtocol.Returned(inr true)->
 SourcePromiseClaimedPhase.Owns(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared out))owner key.
Proof.
 intros Run At Reply;destruct(SourcePromiseCallerRecordHistory.record_history mode fuel pins ds hash parts base gate jobs out Run)as[events History].
 exists cell;split;[exact At|eapply SourceInstallClaimReplyArray.held;[exact History|exact At|exact Reply]].
Qed.
Lemma append before middle after:
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs before middle->
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs middle after->
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs before after.
Proof. intro Prefix;induction Prefix;intro Suffix;[exact Suffix|eapply SourcePromiseCallerScheduler.more;[exact H|apply IHPrefix;exact Suffix]]. Qed.
Theorem acquired owner key before after:
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)before->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key(SourcePromiseRecordCall.state before(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))(SourcePromiseRecordCall.state after(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)))->
 SourcePromiseClaimedPhase.Owns(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared after))owner key.
Proof.
 intros Prefix Call;destruct(SourcePromiseTakeReturned.actual mode fuel pins ds hash parts base gate jobs owner key before after Call)
 as[cell[At Reply]].
 eapply held;[eapply append;[exact Prefix|exact(SourcePromiseRecordCall.actual mode fuel pins ds hash parts base gate jobs owner key _ _ Call)]|exact At|exact Reply].
Qed.
End Program.
End SourcePromiseClaimAcquired.
