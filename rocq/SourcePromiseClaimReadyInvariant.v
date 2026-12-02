(** The three facts used by successful claim handling are maintained by
    the actual caller steps: unresolved unclaimed promises, valid physical
    publication records, and their concrete initialized record history. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseClaimedScheduler
 SourcePromiseForeignScheduler SourcePromiseRecordHistoryInvariant SourcePromiseFineSchedulerExecution
 SourcePromiseRecordCall SourcePromiseTakeReturned SourcePromiseClaimedPhase SourceInstallClaimReplyArray
 SourceInstallPublicationControl SourceParallelInstallBody SourceTypedRefProtocol.
Unset Implicit Arguments.
Module SourcePromiseClaimReadyInvariant.
Module C:=SourcePromiseCallerScheduler.
Module V:=SourcePromiseRecordHistoryInvariant.
Definition Valid(ds:list Declaration)s:=SourcePromiseClaimedScheduler.Holds(C.shared s) /\
 SourcePromiseForeignScheduler.Valid(C.shared s) /\ V.Valid ds s.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem one before after:C.Step mode fuel pins ds hash parts base gate jobs before after->Valid ds before->Valid ds after.
Proof.
 intros Run[Holds[Records History]];split;[|split].
 - destruct(C.projected mode fuel pins ds hash parts base gate jobs before after Run)as[Same|Shared].
   + rewrite Same;exact Holds.
   + eapply SourcePromiseClaimedScheduler.preserved;[exact Shared|exact Holds].
 - destruct(C.projected mode fuel pins ds hash parts base gate jobs before after Run)as[Same|Shared].
   + rewrite Same;exact Records.
   + eapply SourcePromiseClaimedScheduler.valid_step;[exact Shared|exact Records].
 - eapply V.one;[exact Run|exact History].
Qed.
Theorem history before after:C.Runs mode fuel pins ds hash parts base gate jobs before after->Valid ds before->Valid ds after.
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply one;eassumption]. Qed.
Theorem initialized:Valid ds(C.initial ds hash base gate jobs).
Proof.
 split;[apply SourcePromiseClaimedScheduler.initialized|split].
 - apply SourcePromiseClaimedScheduler.initial_records.
 - apply(V.initialized mode fuel pins ds hash parts base gate jobs).
Qed.
Theorem held out key cell owner:V.Valid ds out->
 nth_error(SourcePromiseFineSchedulerExecution.records(C.shared out))key=Some cell->
 SourceTypedRefProtocol.threads(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell)owner=SourceTypedRefProtocol.Returned(inr true)->
 SourcePromiseClaimedPhase.Owns(SourcePromiseFineSchedulerExecution.records(C.shared out))owner key.
Proof.
 intros[events History]At Reply;exists cell;split;[exact At|eapply SourceInstallClaimReplyArray.held;[exact History|exact At|exact Reply]].
Qed.
Theorem acquired owner key before after:V.Valid ds before->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
 (SourcePromiseRecordCall.state before(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
 (SourcePromiseRecordCall.state after(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)))->
 SourcePromiseClaimedPhase.Owns(SourcePromiseFineSchedulerExecution.records(C.shared after))owner key.
Proof.
 intros Prefix Call;destruct(SourcePromiseTakeReturned.actual mode fuel pins ds hash parts base gate jobs owner key before after Call)as[cell[At Reply]].
 eapply held;[eapply V.history;[exact(SourcePromiseRecordCall.actual mode fuel pins ds hash parts base gate jobs owner key _ _ Call)|exact Prefix]|exact At|exact Reply].
Qed.
End Program.
End SourcePromiseClaimReadyInvariant.
Print Assumptions SourcePromiseClaimReadyInvariant.acquired.
