(** A reached Ready worker can issue the literal state[k].set(done q).
    Its permission, selected record and reference availability are derived
    from the initialized caller trace, including all prior interleavings. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseCallerPhysical SourcePromisePublishCall
 SourcePromiseWorkerOwnership SourcePromiseClaimedPhase SourcePromiseFineSchedulerExecution SourcePromiseFineRecordAction SourcePromiseFinePhase
 SourcePromiseClaimAcquired SourceParallelInstallBody SourceInstallPublicationControl SourceInstallPublicationPreservation
 SourceInstallPublicationArray SourceInstallCallerControl SourceTypedRefProtocol SourceTypedRefHistory SourceInstallRecordState
 SourceSchedulerQueueActorRecordReady SourceSchedulerQueueActorPublicationStep SourceSchedulerQueueActorPacketOrigin
 SourceSchedulerQueueActorAmbientExecution ExportRoundsSet.
From ConLeche Require Import SourcePromisePublishFootprint.
Unset Implicit Arguments.
Module SourcePromisePublishInvokeFrame.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat)(packet:SourceParallelInstallBody.Packet).
Theorem complete before:
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)before->SourcePromiseCallerScheduler.pending before owner=None->
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared before)owner=SourcePromiseFinePhase.Ready key packet->
 exists after cell,SourcePromisePublishCall.Step mode fuel pins ds hash parts base gate jobs owner key packet(SourcePromisePublishCall.state before SourcePromisePublishCall.Begin)(SourcePromisePublishCall.state after SourcePromisePublishCall.Waiting) /\
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)after /\
 nth_error(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared after))key=Some cell /\ SourcePromiseCallerScheduler.pending after owner=Some key /\
 SourceTypedRefProtocol.threads(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell)owner=SourceTypedRefProtocol.WaitingSwap(SourceInstallRecordState.Done SourceParallelInstallBody.Packet packet) /\ SourceInstallPublicationControl.Valid SourceParallelInstallBody.Packet cell /\ SourcePromisePublishFootprint.Frame before after.
Proof.
 intros Prefix Free Ready.
 assert(Own:SourcePromiseClaimedPhase.Owns(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared before))owner key).
 { apply(SourcePromiseWorkerOwnership.caller mode fuel pins ds hash parts base gate jobs before Prefix owner key);rewrite Ready;reflexivity. }
 destruct Own as[cell[At Ticket]].
 change(SourceInstallPublicationControl.ticket SourceParallelInstallBody.Packet cell=SourceInstallPublicationControl.Held owner)in Ticket.
 pose proof(SourcePromiseCallerPhysical.initialized mode fuel pins ds hash parts base gate jobs before Prefix)as Valid.
 pose proof(SourceSchedulerQueueActorRecordReady.valid_at SourceParallelInstallBody.Packet hash base gate ds jobs(SourcePromiseCallerPhysical.scheduler before)key cell(proj1 Valid)At)as CellValid.
 pose proof(SourcePromiseCallerScheduler.available mode fuel pins ds hash parts base gate jobs before owner Prefix Free key cell At)as Available.
 set(raw:=SourceTypedRefProtocol.update(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell)owner(SourceTypedRefProtocol.WaitingSwap(SourceInstallRecordState.Done SourceParallelInstallBody.Packet packet))).
 assert(Invoke:SourceTypedRefHistory.invoke(SourceInstallRecordState.RecordState SourceParallelInstallBody.Packet)bool owner(SourceTypedRefHistory.Swap(SourceInstallRecordState.Done SourceParallelInstallBody.Packet packet))(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell)=Some raw).
 { unfold SourceTypedRefHistory.invoke;destruct Available as[Idle|[reply Returned]];rewrite Idle||rewrite Returned;reflexivity. }
 set(next:=SourceInstallPublicationControl.mkState SourceParallelInstallBody.Packet raw(SourceInstallPublicationControl.Publishing owner)(SourceInstallPublicationControl.completed SourceParallelInstallBody.Packet cell)).
 assert(Call:SourceInstallPublicationControl.publish SourceParallelInstallBody.Packet owner packet cell=Some next)by(unfold SourceInstallPublicationControl.publish;rewrite Ticket,Nat.eqb_refl,Invoke;reflexivity).
 assert(Actual:SourceInstallPublicationArray.Step SourceParallelInstallBody.Packet(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared before))(key,(@SourceTypedRefProtocol.Silent (SourceInstallRecordState.RecordState SourceParallelInstallBody.Packet) bool))
  (ExportRoundsSet.set(SourceInstallPublicationControl.State SourceParallelInstallBody.Packet)(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared before))key next)).
 { eapply SourceInstallPublicationArray.indexed;[exact At|eapply SourceInstallPublicationControl.write;exact Call]. }
 destruct(SourceSchedulerQueueActorPublicationStep.complete SourceParallelInstallBody.Packet hash base gate ds jobs(SourcePromiseCallerPhysical.scheduler before)key (@SourceTypedRefProtocol.Silent (SourceInstallRecordState.RecordState SourceParallelInstallBody.Packet) bool) _ (proj1 Valid)Actual)
 as[scheduler[Physical[Records[Cursor Stable]]]].
 set(after:=SourcePromiseCallerScheduler.recorded before(SourcePromiseFineRecordAction.Publish owner packet)scheduler(SourceInstallCallerControl.replace(SourcePromiseCallerScheduler.pending before)owner(Some key))).
 assert(Run:SourcePromisePublishCall.Step mode fuel pins ds hash parts base gate jobs owner key packet(SourcePromisePublishCall.state before SourcePromisePublishCall.Begin)(SourcePromisePublishCall.state after SourcePromisePublishCall.Waiting)).
 { eapply SourcePromisePublishCall.invoke with(cell:=cell)(next:=next)(event:=(@SourceTypedRefProtocol.Silent (SourceInstallRecordState.RecordState SourceParallelInstallBody.Packet) bool));[exact Free|exact Ready|exact At| |apply SourceSchedulerQueueActorAmbientExecution.primitive;exact Physical|exact Records].
   change(option_map(fun out=>(out,(@SourceTypedRefProtocol.Silent (SourceInstallRecordState.RecordState SourceParallelInstallBody.Packet) bool)))(SourceInstallPublicationControl.publish SourceParallelInstallBody.Packet owner packet cell)=Some(next,(@SourceTypedRefProtocol.Silent (SourceInstallRecordState.RecordState SourceParallelInstallBody.Packet) bool)));rewrite Call;reflexivity. }
 exists after,next;split;[exact Run|split].
 - eapply SourcePromiseClaimAcquired.append;[exact Prefix|eapply(SourcePromisePublishCall.actual mode fuel pins ds hash parts base gate jobs owner key packet(SourcePromisePublishCall.state before SourcePromisePublishCall.Begin)(SourcePromisePublishCall.state after SourcePromisePublishCall.Waiting));eapply SourcePromisePublishCall.more;[exact Run|constructor]].
 - split.
   + change(nth_error(SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet scheduler)key=Some next);unfold SourceSchedulerQueueActorPacketOrigin.records;rewrite Records.
     eapply SourceInstallPublicationArray.same;exact At.
   + split;[apply SourceInstallCallerControl.same|split].
     * unfold next,raw,SourceTypedRefProtocol.update;cbn[SourceInstallPublicationControl.reference SourceTypedRefProtocol.threads];apply SourceTypedRefProtocol.same.
     * split;[eapply SourceInstallPublicationPreservation.published;[exact CellValid|exact Call]|apply SourcePromisePublishFootprint.recorded;exact Stable].
Qed.
End Program.
End SourcePromisePublishInvokeFrame.
