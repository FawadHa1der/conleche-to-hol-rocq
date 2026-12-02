From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseCallerPhysical SourcePromiseCallerForeign SourcePromisePublishCall SourcePromiseFineSchedulerExecution SourcePromiseFineRecordAction SourceParallelInstallBody SourceInstallPublicationControl SourceInstallPublicationTicks SourceInstallPublicationArray SourceTypedRefProtocol SourceTypedRefTickRuns SourceInstallRecordState SourceSchedulerQueueActorPublicationStep SourceSchedulerQueueActorPacketOrigin SourceSchedulerQueueActorAmbientExecution ExportRoundsSet.
From ConLeche Require Import SourcePromisePublishFootprint.
Unset Implicit Arguments.
Module SourcePromisePublishTicksFrame.
(** Every actual reference tick lifts to the same physical scheduler and
    suspended set caller. No record or scheduler history is supplied separately. *)
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Variables(owner key:nat)(packet:SourceParallelInstallBody.Packet).
Theorem one s cell actor raw event:
 SourcePromiseCallerPhysical.Valid ds hash base gate jobs s->nth_error(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared s))key=Some cell->
 SourceTypedRefProtocol.tick actor(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell)=Some(raw,event)->
 exists out after,SourcePromiseCallerForeign.Step mode fuel pins ds hash parts base gate jobs owner s out /\
 nth_error(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared out))key=Some after /\ SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet after=raw /\ SourcePromiseCallerScheduler.pending out=SourcePromiseCallerScheduler.pending s /\ SourcePromisePublishFootprint.Frame s out.
Proof.
 intros Valid At Tick.
 set(after:=SourceInstallPublicationControl.observed SourceParallelInstallBody.Packet cell raw event).
 assert(Call:SourceInstallPublicationControl.advance SourceParallelInstallBody.Packet actor cell=Some(after,event))by(unfold SourceInstallPublicationControl.advance;rewrite Tick;reflexivity).
 assert(Actual:SourceInstallPublicationArray.Step SourceParallelInstallBody.Packet(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared s))(key,event)
  (ExportRoundsSet.set(SourceInstallPublicationControl.State SourceParallelInstallBody.Packet)(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared s))key after)).
 { eapply SourceInstallPublicationArray.indexed;[exact At|eapply SourceInstallPublicationControl.tick;exact Call]. }
 destruct(SourceSchedulerQueueActorPublicationStep.complete SourceParallelInstallBody.Packet hash base gate ds jobs(SourcePromiseCallerPhysical.scheduler s)key event _ (proj1 Valid)Actual)
 as[scheduler[Physical[Records[Cursor Stable]]]].
 set(out:=SourcePromiseCallerScheduler.recorded s(SourcePromiseFineRecordAction.Tick actor)scheduler(SourcePromiseCallerScheduler.pending s)).
 exists out,after;split.
 - eapply SourcePromiseCallerForeign.tick;[exact At|exact Call|apply SourceSchedulerQueueActorAmbientExecution.primitive;exact Physical|exact Records].
 - split.
   + change(nth_error(SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet scheduler)key=Some after);unfold SourceSchedulerQueueActorPacketOrigin.records;rewrite Records.
     eapply SourceInstallPublicationArray.same;exact At.
   + split;[unfold after,SourceInstallPublicationControl.observed;destruct event as[|w v|w old answer new|w old new];try reflexivity;destruct answer;reflexivity|split;[reflexivity|apply SourcePromisePublishFootprint.recorded;exact Stable]].
Qed.
Theorem history raw events last:SourceTypedRefTickRuns.Runs(SourceInstallRecordState.RecordState SourceParallelInstallBody.Packet)bool raw events last->forall s cell,
 SourcePromiseCallerPhysical.Valid ds hash base gate jobs s->nth_error(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared s))key=Some cell->SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell=raw->
 exists out after,SourcePromisePublishCall.Runs mode fuel pins ds hash parts base gate jobs owner key packet(SourcePromisePublishCall.state s SourcePromisePublishCall.Waiting)(SourcePromisePublishCall.state out SourcePromisePublishCall.Waiting) /\
 nth_error(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared out))key=Some after /\ SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet after=last /\ SourcePromiseCallerScheduler.pending out=SourcePromiseCallerScheduler.pending s /\ SourcePromisePublishFootprint.Frame s out.
Proof.
 intro Run;induction Run as[raw|raw actor event mid events last Tick Rest IH];intros s cell Valid At Reference.
 - exists s,cell;split;[constructor|split;[exact At|split;[exact Reference|split;[reflexivity|apply SourcePromisePublishFootprint.same]]]].
 - rewrite<-Reference in Tick;destruct(one s cell actor mid event Valid At Tick)as[next[value[First[Found[Ref[Pending Frame1]]]]]].
   assert(NextValid:SourcePromiseCallerPhysical.Valid ds hash base gate jobs next).
   { eapply SourcePromiseCallerPhysical.step;[eapply SourcePromiseCallerForeign.actual;exact First|exact Valid]. }
   destruct(IH next value NextValid Found Ref)as[out[after[Tail[Final[ReferenceLast[PendingLast Frame2]]]]]].
   exists out,after;split;[eapply SourcePromisePublishCall.more;[apply SourcePromisePublishCall.interleave;exact First|exact Tail]|split;[exact Final|split;[exact ReferenceLast|]]].
   split;[rewrite PendingLast;exact Pending|eapply SourcePromisePublishFootprint.append;eassumption].
Qed.
End Program.
End SourcePromisePublishTicksFrame.
