(** The true branch of literal tryTake consumes the actual modify reply.
    Missing entries return false and cannot establish this endpoint. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseRecordCall SourcePromiseCallerScheduler SourcePromiseFineSchedulerExecution
 SourceInstallPublicationControl SourceParallelInstallBody SourceTypedRefProtocol.
Unset Implicit Arguments.
Module SourcePromiseTakeReturned.
Module R:=SourcePromiseRecordCall.
Module K:=SourcePromiseCallerScheduler.
Module S:=SourcePromiseFineSchedulerExecution.
Module B:=SourceParallelInstallBody.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Definition Reply s:=match R.control s with
 |R.Done(R.Taken true)=>exists cell,nth_error(S.records(K.shared(R.machine s)))key=Some cell /\
 SourceTypedRefProtocol.threads(SourceInstallPublicationControl.reference B.Packet cell)owner=SourceTypedRefProtocol.Returned(inr true)
 |_=>True end.
Theorem one before after:R.Step mode fuel pins ds hash parts base gate jobs owner key before after->Reply before->Reply after.
Proof.
 intro Run;destruct Run as[s command Missing|s command cell next event scheduler Free At Call Physical Records|
 s out command Actual Before After Foreign|s cell value Pending At Returned|s cell answer Pending At Returned];intro Prior;try exact I.
 - destruct command;exact I.
 - destruct answer;[exists cell;split;[exact At|exact Returned]|exact I].
Qed.
Theorem history before after:R.Runs mode fuel pins ds hash parts base gate jobs owner key before after->Reply before->Reply after.
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply one;eassumption]. Qed.
Theorem actual before after:R.Runs mode fuel pins ds hash parts base gate jobs owner key
 (R.state before(R.Begin R.Take))(R.state after(R.Done(R.Taken true)))->
 exists cell,nth_error(S.records(K.shared after))key=Some cell /\
 SourceTypedRefProtocol.threads(SourceInstallPublicationControl.reference B.Packet cell)owner=SourceTypedRefProtocol.Returned(inr true).
Proof. intro Run;exact(history _ _ Run I). Qed.
End Program.
End SourcePromiseTakeReturned.
