(** An initialized available caller issues a real peekDone/tryTake
    request. Record validity and availability are derived from that history;
    the caller's other installer resources are preserved by the instruction. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourcePromiseRecordCommand SourcePromiseRecordCall SourcePromiseCallerScheduler
 SourcePromiseCallerPhysical SourcePromiseClaimAcquired SourcePromiseFineSchedulerExecution SourcePromiseFineRecordAction
 SourceParallelInstallBody SourceInstallCallerControl SourceInstallPublicationControl SourceInstallPublicationArray
 SourceInstallRecordState SourceTypedRefProtocol SourceTypedRefHistory SourcePromisePublishFootprint
 SourceSchedulerQueueActorRecordReady SourceSchedulerQueueActorPublicationStep SourceSchedulerQueueActorPacketOrigin
 SourceSchedulerQueueActorAmbientExecution ExportRoundsSet.
Unset Implicit Arguments.
Module SourcePromiseRecordEntry.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Theorem complete before command cell:
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)before->SourcePromiseCallerScheduler.pending before owner=None->
 nth_error(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared before))key=Some cell->exists after next value,
 SourcePromiseRecordCall.Step mode fuel pins ds hash parts base gate jobs owner key(SourcePromiseRecordCall.state before(SourcePromiseRecordCall.Begin command))(SourcePromiseRecordCall.state after(SourcePromiseRecordCall.Waiting command)) /\
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)after /\
 nth_error(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared after))key=Some next /\ SourcePromiseCallerScheduler.pending after owner=Some key /\
 SourceTypedRefProtocol.threads(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet next)owner=SourceTypedRefHistory.waiting(SourceInstallRecordState.RecordState SourceParallelInstallBody.Packet)bool(SourcePromiseRecordCommand.operation command) /\
 SourceTypedRefProtocol.Good value(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet next) /\ SourcePromisePublishFootprint.Frame before after.
Proof.
 intros Prefix Free At.
 pose proof(SourcePromiseCallerPhysical.initialized mode fuel pins ds hash parts base gate jobs before Prefix)as Valid.
 pose proof(SourceSchedulerQueueActorRecordReady.valid_at SourceParallelInstallBody.Packet hash base gate ds jobs(SourcePromiseCallerPhysical.scheduler before)key cell(proj1 Valid)At)as CellValid.
 pose proof(SourcePromiseCallerScheduler.available mode fuel pins ds hash parts base gate jobs before owner Prefix Free key cell At)as Available.
 set(raw:=SourceTypedRefProtocol.update(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell)owner(SourceTypedRefHistory.waiting(SourceInstallRecordState.RecordState SourceParallelInstallBody.Packet)bool(SourcePromiseRecordCommand.operation command))).
 assert(Invoke:SourceTypedRefHistory.invoke(SourceInstallRecordState.RecordState SourceParallelInstallBody.Packet)bool owner(SourcePromiseRecordCommand.operation command)(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell)=Some raw).
 { unfold SourceTypedRefHistory.invoke;destruct Available as[Idle|[reply Returned]];rewrite Idle||rewrite Returned;reflexivity. }
 set(next:=SourceInstallPublicationControl.kept SourceParallelInstallBody.Packet cell raw).
 assert(Actual:SourceInstallPublicationArray.Step SourceParallelInstallBody.Packet(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared before))(key,SourcePromiseRecordCommand.silent)
  (ExportRoundsSet.set(SourceInstallPublicationControl.State SourceParallelInstallBody.Packet)(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared before))key next)).
 { eapply SourceInstallPublicationArray.indexed;[exact At|apply SourcePromiseRecordCommand.physical with(command:=command)(owner:=owner);exact Invoke]. }
 destruct(SourceSchedulerQueueActorPublicationStep.complete SourceParallelInstallBody.Packet hash base gate ds jobs(SourcePromiseCallerPhysical.scheduler before)key SourcePromiseRecordCommand.silent _ (proj1 Valid)Actual)
 as[scheduler[Physical[Records[Cursor Stable]]]].
 set(after:=SourcePromiseCallerScheduler.recorded before(SourcePromiseRecordCall.action command owner)scheduler(SourceInstallCallerControl.replace(SourcePromiseCallerScheduler.pending before)owner(Some key))).
 assert(Run:SourcePromiseRecordCall.Step mode fuel pins ds hash parts base gate jobs owner key(SourcePromiseRecordCall.state before(SourcePromiseRecordCall.Begin command))(SourcePromiseRecordCall.state after(SourcePromiseRecordCall.Waiting command))).
 { eapply SourcePromiseRecordCall.invoke with(cell:=cell)(next:=next)(event:=SourcePromiseRecordCommand.silent);[exact Free|exact At|apply SourcePromiseRecordCommand.invoked;exact Invoke|apply SourceSchedulerQueueActorAmbientExecution.primitive;exact Physical|exact Records]. }
 destruct CellValid as[value[Good Rest]].
 exists after,next,value;split;[exact Run|split].
 - eapply SourcePromiseClaimAcquired.append;[exact Prefix|eapply(SourcePromiseRecordCall.actual mode fuel pins ds hash parts base gate jobs owner key(SourcePromiseRecordCall.state before(SourcePromiseRecordCall.Begin command))(SourcePromiseRecordCall.state after(SourcePromiseRecordCall.Waiting command)));eapply SourcePromiseRecordCall.more;[exact Run|constructor]].
 - split.
   + change(nth_error(SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet scheduler)key=Some next);unfold SourceSchedulerQueueActorPacketOrigin.records;rewrite Records.
     eapply SourceInstallPublicationArray.same;exact At.
   + split;[apply SourceInstallCallerControl.same|split].
     * unfold next,raw,SourceTypedRefProtocol.update;cbn[SourceInstallPublicationControl.kept SourceInstallPublicationControl.reference SourceTypedRefProtocol.threads];apply SourceTypedRefProtocol.same.
     * split;[eapply SourceTypedRefHistory.invoke_valid;[exact Good|exact Invoke]|apply SourcePromisePublishFootprint.recorded;exact Stable].
Qed.
End Program.
End SourcePromiseRecordEntry.
