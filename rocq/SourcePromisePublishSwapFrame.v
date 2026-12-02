(** The actual final swap activates the physical dependency release frame.
    The frame and row are outputs derived from the initialized scheduler. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseCallerPhysical SourcePromiseCallerForeign
 SourcePromiseFineSchedulerExecution SourcePromiseFineRecordAction SourceParallelInstallBody SourceInstallPublicationControl
 SourceInstallPublicationArray SourceTypedRefProtocol SourceInstallRecordState SourceSchedulerQueueActorPublishedCursor
 SourceSchedulerQueueActorPacketOrigin SourceSchedulerQueueActorAmbientExecution SourceSchedulerGlobalState
 SourceSchedulerQueueActorCounterTicks SourceDependencyGraph SourceReleaseFrameLifecycle SourceSchedulerReleaseTraversal ExportRoundsSet.
From ConLeche Require Import SourcePromisePublishFootprint.
Unset Implicit Arguments.
Module SourcePromisePublishSwapFrame.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat)(packet:SourceParallelInstallBody.Packet).
Theorem complete s cell raw old:
 SourcePromiseCallerPhysical.Valid ds hash base gate jobs s->nth_error(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared s))key=Some cell->
 SourceTypedRefProtocol.tick owner(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell)=Some(raw,SourceTypedRefProtocol.Swapped owner old(SourceInstallRecordState.Done SourceParallelInstallBody.Packet packet))->
 exists out after deps,SourcePromiseCallerForeign.Step mode fuel pins ds hash parts base gate jobs owner s out /\
 nth_error(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared out))key=Some after /\ SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet after=raw /\ SourcePromiseCallerScheduler.pending out=SourcePromiseCallerScheduler.pending s /\
 SourceInstallPublicationControl.ticket SourceParallelInstallBody.Packet after=SourceInstallPublicationControl.Spent /\ nth_error(SourceDependencyGraph.run hash base gate ds jobs)key=Some deps /\
 nth_error(SourceSchedulerGlobalState.frames SourceParallelInstallBody.Packet(SourceSchedulerQueueActorCounterTicks.scheduler SourceParallelInstallBody.Packet(SourcePromiseCallerPhysical.scheduler out)))key=
 Some(SourceReleaseFrameLifecycle.mkSlot(SourceSchedulerReleaseTraversal.initial deps)true) /\ SourcePromisePublishFootprint.Frame s out.
Proof.
 intros Valid At Tick.
 set(after:=SourceInstallPublicationControl.observed SourceParallelInstallBody.Packet cell raw(SourceTypedRefProtocol.Swapped owner old(SourceInstallRecordState.Done SourceParallelInstallBody.Packet packet))).
 assert(Call:SourceInstallPublicationControl.advance SourceParallelInstallBody.Packet owner cell=Some(after,SourceTypedRefProtocol.Swapped owner old(SourceInstallRecordState.Done SourceParallelInstallBody.Packet packet)))by(unfold SourceInstallPublicationControl.advance;rewrite Tick;reflexivity).
 assert(Actual:SourceInstallPublicationArray.Step SourceParallelInstallBody.Packet(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared s))(key,SourceTypedRefProtocol.Swapped owner old(SourceInstallRecordState.Done SourceParallelInstallBody.Packet packet))
  (ExportRoundsSet.set(SourceInstallPublicationControl.State SourceParallelInstallBody.Packet)(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared s))key after)).
 { eapply SourceInstallPublicationArray.indexed;[exact At|eapply SourceInstallPublicationControl.tick;exact Call]. }
 destruct(SourceSchedulerQueueActorPublishedCursor.published SourceParallelInstallBody.Packet hash base gate ds jobs(SourcePromiseCallerPhysical.scheduler s)key owner old packet _ (proj1 Valid)Actual)
 as[scheduler[deps[Physical[Row[Frame[Records[Counts[Buffers[Locals[Raw[Receipts Cursor]]]]]]]]]]].
 set(out:=SourcePromiseCallerScheduler.recorded s(SourcePromiseFineRecordAction.Tick owner)scheduler(SourcePromiseCallerScheduler.pending s)).
 exists out,after,deps;split.
 - eapply SourcePromiseCallerForeign.tick;[exact At|exact Call|apply SourceSchedulerQueueActorAmbientExecution.primitive;exact Physical|exact Records].
 - split.
   + change(nth_error(SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet scheduler)key=Some after);unfold SourceSchedulerQueueActorPacketOrigin.records;rewrite Records.
     eapply SourceInstallPublicationArray.same;exact At.
   + split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Row|split;[exact Frame|]]]]].
   apply SourcePromisePublishFootprint.recorded;split;[exact Counts|split;[exact Buffers|split;[exact Locals|split;assumption]]].
Qed.
End Program.
End SourcePromisePublishSwapFrame.
