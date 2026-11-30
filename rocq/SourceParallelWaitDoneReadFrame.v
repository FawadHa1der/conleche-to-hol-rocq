(** Actual completed-record waitDone read retains the pending installer
    release frames and all available record observers. *)
From ConLeche Require Import Syntax SourceParallelInstallBody SourceParallelWaitResources SourceSchedulerQueueActorDonePeekFrame
 SourceSchedulerDonePackets SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorPeek
 SourceSchedulerQueueActorCursorEntry SourceSchedulerQueueActorCursorTicks SourceSchedulerQueueActorCounterTicks
 SourceSchedulerQueueActorRecordReady SourceSchedulerPublicationReleaseReady.
Unset Implicit Arguments.
Module SourceParallelWaitDoneReadFrame.
Section Program.
Variables(ds:list Declaration)(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem complete who key packet s:SourceParallelWaitResources.Ready ds hash base gate jobs who s->
 SourceSchedulerDonePackets.Holds SourceParallelInstallBody.Packet key packet(SourceParallelInstallBody.scheduler s)->exists out,
 SourceSchedulerQueueActorAmbientExecution.Runs SourceParallelInstallBody.Packet hash base gate ds jobs(SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.scheduler out) /\
 SourceSchedulerQueueActorPeek.Result SourceParallelInstallBody.Packet who key(SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.scheduler out)(Some packet) /\
 SourceParallelWaitResources.Ready ds hash base gate jobs who out /\
 SourceParallelInstallBody.promises out=SourceParallelInstallBody.promises s /\
 SourceParallelInstallBody.waiting out=SourceParallelInstallBody.waiting s /\
 SourceParallelInstallBody.mutex out=SourceParallelInstallBody.mutex s /\
 SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler out)=SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler s) /\
 SourceSchedulerQueueActorCursorTicks.Stable SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.scheduler out) /\
 SourceSchedulerQueueActorCounterTicks.Frames SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.scheduler out) /\
 SourceSchedulerDonePackets.Holds SourceParallelInstallBody.Packet key packet(SourceParallelInstallBody.scheduler out) /\
 (forall observer,SourceSchedulerQueueActorRecordReady.Ready SourceParallelInstallBody.Packet observer(SourceParallelInstallBody.scheduler s)->SourceSchedulerQueueActorRecordReady.Ready SourceParallelInstallBody.Packet observer(SourceParallelInstallBody.scheduler out)).
Proof.
 intros[Valid[Records[Release Rest]]]Packet.
 destruct(SourceSchedulerQueueActorDonePeekFrame.complete SourceParallelInstallBody.Packet hash base gate ds jobs(SourceParallelInstallBody.scheduler s)who key packet Valid Records Packet)
 as(shared & Run & After & OutRecords & Result & Cursor & Stable & Frames & OutPacket & Observers).
 exists(SourceParallelInstallBody.mkState(SourceParallelInstallBody.promises s)shared(SourceParallelInstallBody.waiting s)(SourceParallelInstallBody.mutex s)).
 split;[exact Run|split;[exact Result|split]].
 - split;[exact After|split;[exact OutRecords|split;[eapply SourceSchedulerPublicationReleaseReady.stable;[exact Stable|exact Release]|exact Rest]]].
 - split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Cursor|split;[exact Stable|split;[exact Frames|split;assumption]]]]]].
Qed.
End Program.
End SourceParallelWaitDoneReadFrame.
Print Assumptions SourceParallelWaitDoneReadFrame.complete.
