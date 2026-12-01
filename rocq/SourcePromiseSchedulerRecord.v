(** Each permitted actual record operation has a constructive execution
    in the shared scheduler. Its matching record array is derived from
    that execution, not an additional correspondence assumption. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseSchedulerExecution SourcePromiseRecordAction SourceParallelInstallBody
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorPublicationStep SourceSchedulerQueueActorPacketOrigin
 SourceInstallPublicationArray SourceInstallPublicationControl ExportRoundsSet.
Unset Implicit Arguments.
Module SourcePromiseSchedulerRecord.
Module S:=SourcePromiseSchedulerExecution.
Module B:=SourceParallelInstallBody.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem complete s key cell action next event:
 SourceSchedulerQueueActorAmbientExecution.Valid B.Packet hash base gate ds jobs(B.scheduler(S.body s))->
 nth_error(S.records s)key=Some cell->SourcePromiseRecordAction.Allowed(S.workers s)key action->
 SourcePromiseRecordAction.run action cell=Some(next,event)->exists scheduler,
 S.Step mode fuel pins ds hash parts base gate jobs s(S.recorded s action scheduler).
Proof.
 intros Valid At Allowed Call.
 assert(Physical:SourceInstallPublicationArray.Step B.Packet(S.records s)(key,event)
   (ExportRoundsSet.set(SourceInstallPublicationControl.State B.Packet)(S.records s)key next)).
 { eapply SourceInstallPublicationArray.indexed;[exact At|eapply SourcePromiseRecordAction.actual;exact Call]. }
 destruct(SourceSchedulerQueueActorPublicationStep.complete B.Packet hash base gate ds jobs(B.scheduler(S.body s))key event
 (ExportRoundsSet.set(SourceInstallPublicationControl.State B.Packet)(S.records s)key next)(proj1 Valid)Physical)
 as[scheduler[Actual[Records[Cursor Stable]]]].
 exists scheduler;eapply S.record;[exact At|exact Allowed|exact Call|apply SourceSchedulerQueueActorAmbientExecution.primitive;exact Actual|exact Records].
Qed.
Theorem valid s out:S.Step mode fuel pins ds hash parts base gate jobs s out->
 SourceSchedulerQueueActorAmbientExecution.Valid B.Packet hash base gate ds jobs(B.scheduler(S.body s))->
 SourceSchedulerQueueActorAmbientExecution.Valid B.Packet hash base gate ds jobs(B.scheduler(S.body out)).
Proof.
 intro Run;destruct Run;intro Before;try exact Before;
 eapply SourceSchedulerQueueActorAmbientExecution.one;eassumption.
Qed.
End Program.
End SourcePromiseSchedulerRecord.
