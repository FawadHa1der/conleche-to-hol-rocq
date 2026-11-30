(** waitDone reads its record while the commit mutex may be held. This
    uses an actual shared get and does not require all references or
    other callers to be quiescent. Mutex and wait-announcement state
    remain exactly unchanged by the record read. *)
From ConLeche Require Import Syntax SourceParallelInstallBody SourceParallelWaitResources
 SourceSchedulerQueueActorPeekObservers SourceSchedulerQueueActorAmbientExecution SourceSchedulerPublicationReleaseReady
 SourceSchedulerQueueActorCursorEntry SourceSchedulerQueueActorPeek SourceSchedulerQueueActorRecordReady SourceSchedulerQueueActorCursorTicks.
Unset Implicit Arguments.
Module SourceParallelWaitReadObservers.
Section Program.
Variables(ds:list Declaration)(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem complete who key s:SourceParallelWaitResources.Ready ds hash base gate jobs who s->exists out answer,
 SourceSchedulerQueueActorAmbientExecution.Runs SourceParallelInstallBody.Packet hash base gate ds jobs(SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.scheduler out) /\
 SourceSchedulerQueueActorPeek.Result SourceParallelInstallBody.Packet who key(SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.scheduler out)answer /\
 SourceParallelWaitResources.Ready ds hash base gate jobs who out /\
 SourceParallelInstallBody.promises out=SourceParallelInstallBody.promises s /\
 SourceParallelInstallBody.waiting out=SourceParallelInstallBody.waiting s /\
 SourceParallelInstallBody.mutex out=SourceParallelInstallBody.mutex s /\
 SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler out)=SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler s) /\
 SourceSchedulerQueueActorCursorTicks.Stable SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.scheduler out) /\
 (forall observer,SourceSchedulerQueueActorRecordReady.Ready SourceParallelInstallBody.Packet observer(SourceParallelInstallBody.scheduler s)->SourceSchedulerQueueActorRecordReady.Ready SourceParallelInstallBody.Packet observer(SourceParallelInstallBody.scheduler out)).
Proof.
 intros[Valid[Records[Release Rest]]].
 destruct(SourceSchedulerQueueActorPeekObservers.complete SourceParallelInstallBody.Packet hash base gate ds jobs(SourceParallelInstallBody.scheduler s)who key Valid Records)
 as(shared & answer & Run & After & OutRecords & Cursor & Frame & Result & Observers).
 exists(SourceParallelInstallBody.mkState(SourceParallelInstallBody.promises s)shared(SourceParallelInstallBody.waiting s)(SourceParallelInstallBody.mutex s)),answer.
 split;[exact Run|split;[exact Result|split]].
 - split;[exact After|split;[exact OutRecords|split;[eapply SourceSchedulerPublicationReleaseReady.stable;[exact Frame|exact Release]|exact Rest]]].
 - split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Cursor|split;assumption]]]].
Qed.
End Program.
End SourceParallelWaitReadObservers.
Print Assumptions SourceParallelWaitReadObservers.complete.
