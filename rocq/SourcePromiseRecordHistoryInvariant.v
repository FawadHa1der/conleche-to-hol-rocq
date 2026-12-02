(** Actual publication-array history is maintained directly by caller steps.
    Its entry witness can therefore come from a larger runtime whose extra
    instructions leave the physical records unchanged. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseCallerRecordHistory
 SourcePromiseFineSchedulerExecution SourcePromiseFineRecordAction SourceParallelInstallBody
 SourceInstallPublicationArray SourceSchedulerQueueActorPacketOrigin.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseRecordHistoryInvariant.
Module C:=SourcePromiseCallerScheduler.
Module S:=SourcePromiseFineSchedulerExecution.
Module A:=SourceInstallPublicationArray.
Definition Valid(ds:list Declaration)s:=exists events,A.Runs SourceParallelInstallBody.Packet
 (A.initial SourceParallelInstallBody.Packet(length ds))events(S.records(C.shared s)).
Lemma append before first middle rest after:
 A.Runs SourceParallelInstallBody.Packet before first middle->
 A.Runs SourceParallelInstallBody.Packet middle rest after->
 A.Runs SourceParallelInstallBody.Packet before(first++rest)after.
Proof. intro Run;induction Run;intro Tail;[exact Tail|eapply A.more;[exact H|apply IHRun;exact Tail]]. Qed.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem projected before after:C.Step mode fuel pins ds hash parts base gate jobs before after->
 exists events,A.Runs SourceParallelInstallBody.Packet(S.records(C.shared before))events(S.records(C.shared after)).
Proof.
 intro Run;destruct Run as[s out Actual Records|
 s owner key cell action next event scheduler Calls Free At Allowed Call Actual Records|
 s owner key cell next event scheduler At Call Actual Records|
 s owner key cell reply Pending At Reply].
 - exists [];change(A.Runs SourceParallelInstallBody.Packet(S.records(C.shared s))[](S.records out));rewrite Records;constructor.
 - exists[(key,event)].
   change(A.Runs SourceParallelInstallBody.Packet(S.records(C.shared s))[(key,event)](SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet scheduler));rewrite Records.
   eapply A.more;[eapply A.indexed;[exact At|eapply SourcePromiseFineRecordAction.actual;exact Call]|constructor].
 - exists[(key,event)].
   change(A.Runs SourceParallelInstallBody.Packet(S.records(C.shared s))[(key,event)](SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet scheduler));rewrite Records.
   eapply A.more;[eapply A.indexed;[exact At|eapply SourcePromiseFineRecordAction.actual;exact Call]|constructor].
 - exists[];constructor.
Qed.
Theorem one before after:C.Step mode fuel pins ds hash parts base gate jobs before after->Valid ds before->Valid ds after.
Proof.
 intros Run[events History];destruct(projected before after Run)as[tail Trace];exists(events++tail);eapply append;eassumption.
Qed.
Theorem history before after:C.Runs mode fuel pins ds hash parts base gate jobs before after->Valid ds before->Valid ds after.
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply one;eassumption]. Qed.
Theorem initialized:Valid ds(C.initial ds hash base gate jobs).
Proof. apply(SourcePromiseCallerRecordHistory.record_history mode fuel pins ds hash parts base gate jobs);constructor. Qed.
End Program.
End SourcePromiseRecordHistoryInvariant.
Print Assumptions SourcePromiseRecordHistoryInvariant.history.
