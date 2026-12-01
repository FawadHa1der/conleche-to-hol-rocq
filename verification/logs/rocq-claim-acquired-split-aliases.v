(** The true source tryTake branch obtains its publication permission
    from the actual initialized shared execution. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseClaimedPhase
 SourcePromiseFineSchedulerExecution SourcePromiseCallerRecordHistory SourcePromiseRecordCall SourcePromiseTakeReturned
 SourceInstallClaimReplyArray SourceInstallPublicationControl SourceParallelInstallBody SourceTypedRefProtocol.
Unset Implicit Arguments.
Module SourcePromiseClaimAcquired.
Module K:=SourcePromiseCallerScheduler.
Module S:=SourcePromiseFineSchedulerExecution.
Module P:=SourceInstallPublicationControl.
Module B:=SourceParallelInstallBody.
Module R:=SourcePromiseRecordCall.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem held out key cell owner:K.Runs mode fuel pins ds hash parts base gate jobs(K.initial ds hash base gate jobs)out->
 nth_error(S.records(K.shared out))key=Some cell->
 SourceTypedRefProtocol.threads(P.reference B.Packet cell)owner=SourceTypedRefProtocol.Returned(inr true)->
 SourcePromiseClaimedPhase.Owns(S.records(K.shared out))owner key.
Proof.
 intros Run At Reply;destruct(SourcePromiseCallerRecordHistory.record_history mode fuel pins ds hash parts base gate jobs out Run)as[events History].
 exists cell;split;[exact At|eapply SourceInstallClaimReplyArray.held;[exact History|exact At|exact Reply]].
Qed.
Lemma append before middle after:
 K.Runs mode fuel pins ds hash parts base gate jobs before middle->
 K.Runs mode fuel pins ds hash parts base gate jobs middle after->
 K.Runs mode fuel pins ds hash parts base gate jobs before after.
Proof. intro Prefix;induction Prefix;intro Suffix;[exact Suffix|eapply K.more;[exact H|apply IHPrefix;exact Suffix]]. Qed.
Theorem acquired owner key before after:
 K.Runs mode fuel pins ds hash parts base gate jobs(K.initial ds hash base gate jobs)before->
 R.Runs mode fuel pins ds hash parts base gate jobs owner key(R.state before(R.Begin R.Take))(R.state after(R.Done(R.Taken true)))->
 SourcePromiseClaimedPhase.Owns(S.records(K.shared after))owner key.
Proof.
 intros Prefix Call;destruct(SourcePromiseTakeReturned.actual mode fuel pins ds hash parts base gate jobs owner key before after Call)
 as[cell[At Reply]].
 eapply held;[eapply append;[exact Prefix|exact(R.actual mode fuel pins ds hash parts base gate jobs owner key _ _ Call)]|exact At|exact Reply].
Qed.
End Program.
End SourcePromiseClaimAcquired.
