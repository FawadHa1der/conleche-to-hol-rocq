(** The true source tryTake branch obtains its publication permission
    from the actual initialized shared execution. No permission or
    expected claim result is assumed. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseClaimedScheduler SourcePromiseClaimedPhase
 SourcePromiseFineSchedulerExecution SourcePromiseFineSchedulerTrace SourcePromiseFineGlobalTrace SourcePromiseFineGlobalInvariant
 SourcePromiseFineHistory SourcePromiseRecordCall SourcePromiseTakeReturned SourceInstallClaimReplyArray
 SourceInstallPublicationArray SourceInstallPublicationControl SourceParallelInstallBody SourceTypedRefProtocol.
Unset Implicit Arguments.
Module SourcePromiseClaimAcquired.
Module K:=SourcePromiseCallerScheduler.
Module C:=SourcePromiseClaimedScheduler.
Module S:=SourcePromiseFineSchedulerExecution.
Module H:=SourcePromiseFineHistory.
Module A:=SourceInstallPublicationArray.
Module P:=SourceInstallPublicationControl.
Module B:=SourceParallelInstallBody.
Module R:=SourcePromiseRecordCall.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Lemma raw_call final key cell event out:H.Call mode fuel pins ds hash parts final key cell event out->P.Step B.Packet cell event out.
Proof.
 intro Run;destruct Run.
 - eapply P.read;exact H.
 - eapply P.claim;exact H.
 - eapply P.write;exact H0.
 - eapply P.tick;exact H.
Qed.
Lemma raw_history final refs events out:H.Runs mode fuel pins ds hash parts final refs events out->A.Runs B.Packet refs events out.
Proof.
 intro Run;induction Run as[refs|refs event middle events out First Rest IH].
 - constructor.
 - eapply A.more;[|exact IH].
   destruct First as[refs key before event after At Call];eapply A.indexed;[exact At|eapply raw_call;exact Call].
Qed.
Theorem record_history out:K.Runs mode fuel pins ds hash parts base gate jobs(K.initial ds hash base gate jobs)out->
 exists events,A.Runs B.Packet(A.initial B.Packet(length ds))events(S.records(K.shared out)).
Proof.
 intro Run;destruct(K.actual mode fuel pins ds hash parts base gate jobs _ _ Run)as[visits Claimed].
 pose proof(proj1(C.history mode fuel pins ds hash parts base gate jobs _ _ _ Claimed))as Shared.
 destruct(SourcePromiseFineSchedulerTrace.initialized mode fuel pins ds hash parts base gate jobs visits(K.shared out)Shared)
 as[history[Global Members]].
 pose proof(SourcePromiseFineGlobalTrace.valid mode fuel pins ds hash parts(length ds)_ _ _ Global
  (SourcePromiseFineGlobalInvariant.initial mode fuel pins ds hash parts(length ds)))as Valid.
 destruct Valid as[Promises[Workers[events History]]];exists events;eapply raw_history;exact History.
Qed.
Theorem held out key cell owner:K.Runs mode fuel pins ds hash parts base gate jobs(K.initial ds hash base gate jobs)out->
 nth_error(S.records(K.shared out))key=Some cell->
 SourceTypedRefProtocol.threads(P.reference B.Packet cell)owner=SourceTypedRefProtocol.Returned(inr true)->
 SourcePromiseClaimedPhase.Owns(S.records(K.shared out))owner key.
Proof.
 intros Run At Reply;destruct(record_history out Run)as[events History].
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
