(** Every actual caller instruction retains the allocated record array's
    length. A successful claim therefore stays in bounds through installation. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseFineSchedulerExecution
 SourceSchedulerQueueActorPacketOrigin SourceParallelInstallBody ExportRoundsSet.
Unset Implicit Arguments.
Module SourcePromiseCallerRecordLength.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition records s:=SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared s).
Theorem one before after:SourcePromiseCallerScheduler.Step mode fuel pins ds hash parts base gate jobs before after->length(records after)=length(records before).
Proof.
 intro Run;destruct Run as[s out Actual Records|s owner key cell action next event scheduler Calls Free At Allowed Call Actual Records|
 s owner key cell next event scheduler At Call Actual Records|s owner key cell reply Pending At Reply].
 - unfold records;cbn[SourcePromiseCallerScheduler.shared];rewrite Records;reflexivity.
 - change(length(SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet scheduler)=length(records s));rewrite Records;apply ExportRoundsSet.size.
 - change(length(SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet scheduler)=length(records s));rewrite Records;apply ExportRoundsSet.size.
 - reflexivity.
Qed.
Theorem history before after:SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs before after->length(records after)=length(records before).
Proof. intro Run;induction Run;[reflexivity|rewrite IHRun;eapply one;exact H]. Qed.
Theorem present before after key cell:SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs before after->
 nth_error(records before)key=Some cell->exists next,nth_error(records after)key=Some next.
Proof.
 intros Run At;assert(Bound:key<length(records before))by(apply nth_error_Some;rewrite At;discriminate).
 rewrite<-(history _ _ Run)in Bound;apply nth_error_Some in Bound;destruct(nth_error(records after)key)as[next|];[exists next;reflexivity|contradiction].
Qed.
End Program.
End SourcePromiseCallerRecordLength.
Print Assumptions SourcePromiseCallerRecordLength.present.
