(** A suspended caller's true claim reply in the shared scheduler is
    retained from the same record, or arises at its actual successful
    modify release. The release leaves every promise unchanged. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourcePromiseForeignScheduler SourceInstallForeignClaimReply
 SourcePromiseFineSchedulerExecution SourcePromiseFineRecordAction SourceParallelInstallBody
 SourceInstallPublicationControl SourceInstallPublicationArray SourceTypedRefProtocol SourceSchedulerQueueActorPacketOrigin.
Unset Implicit Arguments.
Module SourcePromiseForeignClaimReply.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs observer:nat).
Theorem origin before after key value:SourcePromiseForeignScheduler.Step mode fuel pins ds hash parts base gate jobs observer before after->
 nth_error(SourcePromiseFineSchedulerExecution.records after)key=Some value->SourceTypedRefProtocol.threads(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet value)observer=SourceTypedRefProtocol.Returned(inr true)->
 (exists cell,nth_error(SourcePromiseFineSchedulerExecution.records before)key=Some cell /\ SourceTypedRefProtocol.threads(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell)observer=SourceTypedRefProtocol.Returned(inr true)) \/
 (exists cell next old replacement,nth_error(SourcePromiseFineSchedulerExecution.records before)key=Some cell /\
 SourceInstallPublicationControl.Step SourceParallelInstallBody.Packet cell(SourceTypedRefProtocol.Modify observer old true replacement)next /\ SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body after)=SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body before)).
Proof.
 intro Run;destruct Run as[s owner out phase Different Worker|
 s index cell action next event scheduler ForeignCall Selected Allowed Call Physical Records|
 s scheduler Physical Records|s out event Physical|s out Physical];intros At Reply.
 - left;exists value;split;[exact At|exact Reply].
 - change(nth_error(SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet scheduler)key=Some value)in At;rewrite Records in At.
   destruct(Nat.eq_dec key index)as[Same|Different].
   + subst key;rewrite(SourceInstallPublicationArray.same SourceParallelInstallBody.Packet(SourcePromiseFineSchedulerExecution.records s)index cell next Selected)in At;injection At as Equal;subst value.
     destruct(SourceInstallForeignClaimReply.origin SourceParallelInstallBody.Packet observer cell event next
      (SourcePromiseForeignScheduler.record_call observer action cell next event ForeignCall Call)Reply)as[Old|[old[replacement Event]]].
     * left;exists cell;split;[exact Selected|exact Old].
     * right;exists cell,next,old,replacement;split;[exact Selected|split;[|reflexivity]].
       rewrite<-Event;eapply SourcePromiseFineRecordAction.actual;exact Call.
   + rewrite SourceInstallPublicationArray.other in At by exact Different;left;exists value;split;[exact At|exact Reply].
 - change(nth_error(SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet scheduler)key=Some value)in At;rewrite Records in At.
   left;exists value;split;[exact At|exact Reply].
 - left;exists value;split;[exact At|exact Reply].
 - left;exists value;split;[exact At|exact Reply].
Qed.
End Program.
End SourcePromiseForeignClaimReply.
