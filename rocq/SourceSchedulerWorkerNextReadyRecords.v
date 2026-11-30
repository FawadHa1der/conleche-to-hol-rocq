(** The literal nextReady call now preserves records and returns record
    availability derived from initialized shared worker call control.
    No record-availability premise is supplied at this call boundary. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerWorkerSharedRecords SourceSchedulerWorkerRecordControl SourceSchedulerWorkerControl
 SourceSchedulerWorkerTrace SourceSchedulerNextReadyRecordIteration SourceSchedulerNextReadySegment SourceSchedulerNextReadyControl
 SourceSchedulerQueueActorRecordReady SourceSchedulerQueueActorAmbientCalls SourceSchedulerQueueActorCursorEntry
 SourceSchedulerLocalCursor SourceSchedulerMutex SourceSchedulerQueueActorMutexProtocol SourceSchedulerQueueActorState.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerWorkerNextReadyRecords.
Arguments SourceSchedulerNextReadySegment.source_run {V hash base gate ds jobs who s out stop stopOut begin choice control events} _.
Section Program.
Context(T V:Type)(workers:nat->bool).
Variables(hash:Syntax.Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate:nat)(ds:list Syntax.Declaration)(jobs:nat).
Theorem complete initialControls current who stop timing low high:
 SourceSchedulerWorkerSharedRecords.Runs T V workers hash base gate ds jobs(SourceSchedulerWorkerSharedRecords.initial T V hash base gate ds jobs initialControls)current->
 workers who=true->
 SourceSchedulerWorkerRecordControl.controls T V(SourceSchedulerWorkerSharedRecords.worker T V current)who=
   SourceSchedulerWorkerControl.after_ready T timing(SourceSchedulerNextReadyControl.mkState low high SourceSchedulerNextReadyControl.Stop)->
 SourceSchedulerNextReadySegment.Eligible V hash base gate ds jobs who(SourceSchedulerWorkerSharedRecords.shared T V current)stop->
 SourceSchedulerQueueActorAmbientCalls.Free V who(SourceSchedulerWorkerSharedRecords.shared T V current)->
 SourceSchedulerLocalCursor.blocks(SourceSchedulerQueueActorCursorEntry.cursor V(SourceSchedulerWorkerSharedRecords.shared T V current))who=(low,high)->
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V(SourceSchedulerWorkerSharedRecords.shared T V current)))=None->
 exists out stopOut choice control events,
 SourceSchedulerNextReadySegment.Segment V hash base gate ds jobs who(SourceSchedulerWorkerSharedRecords.shared T V current)out stop stopOut
   (SourceSchedulerNextReadyControl.mkState low high SourceSchedulerNextReadyControl.Stop)choice control events /\
 SourceSchedulerNextReadySegment.Endpoint V who choice out /\ SourceSchedulerQueueActorRecordReady.Ready V who out /\
 SourceSchedulerWorkerTrace.Runs T(length ds)(SourceSchedulerWorkerRecordControl.controls T V(SourceSchedulerWorkerSharedRecords.worker T V current)who)
   (map(SourceSchedulerWorkerControl.ReadyEvent T)control)(SourceSchedulerWorkerControl.after_ready T timing choice) /\
 SourceSchedulerNextReadyRecordIteration.records V out=SourceSchedulerNextReadyRecordIteration.records V(SourceSchedulerWorkerSharedRecords.shared T V current).
Proof.
 intros Reachable Worker At Eligible Free Block Owner.
 assert(Phase:SourceSchedulerWorkerControl.phase T(SourceSchedulerWorkerRecordControl.controls T V(SourceSchedulerWorkerSharedRecords.worker T V current)who)=
   SourceSchedulerWorkerControl.NextReady(SourceSchedulerNextReadyControl.mkState low high SourceSchedulerNextReadyControl.Stop))by(rewrite At;reflexivity).
 pose proof(SourceSchedulerWorkerSharedRecords.next_ready T V workers hash base gate ds jobs initialControls current who _ Reachable Worker Phase)as RecordsReady.
 destruct(SourceSchedulerNextReadyRecordIteration.complete V hash base gate ds jobs who(SourceSchedulerWorkerSharedRecords.shared T V current)stop low high Eligible Free Block Owner)
 as(out & stopOut & choice & control & events & Run & Endpoint & Frame).
 exists out,stopOut,choice,control,events;split;[exact Run|split;[exact Endpoint|split]].
 - eapply SourceSchedulerNextReadyRecordIteration.available;[exact Frame|exact RecordsReady].
 - split;[rewrite At;apply SourceSchedulerWorkerTrace.ready;exact(SourceSchedulerNextReadySegment.source_run Run)|exact Frame].
Qed.
End Program.
End SourceSchedulerWorkerNextReadyRecords.
Print Assumptions SourceSchedulerWorkerNextReadyRecords.complete.
