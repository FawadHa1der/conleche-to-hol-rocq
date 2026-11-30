(** The literal worker call site uses the executed nextReady history.
    Its physical scheduler/stop histories and endpoint eligibility are
    retained alongside the worker control trace. Whole worker record-call
    eligibility and the install/publication continuation are separate. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerWorkerControl SourceSchedulerWorkerTrace SourceSchedulerNextReadySegment
 SourceSchedulerNextReadyIteration SourceSchedulerNextReadyControl SourceSchedulerQueueActorAmbientCalls
 SourceSchedulerQueueActorCursorEntry SourceSchedulerLocalCursor SourceSchedulerMutex SourceSchedulerQueueActorMutexProtocol SourceSchedulerQueueActorState.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerWorkerNextReady.
Arguments SourceSchedulerNextReadySegment.source_run {V hash base gate ds jobs who s out stop stopOut begin choice control events} _.
Section Payload.
Context(T V:Type).
Theorem complete hash base gate ds jobs who s stop timing low high:
 SourceSchedulerNextReadySegment.Eligible V hash base gate ds jobs who s stop->SourceSchedulerQueueActorAmbientCalls.Free V who s->
 SourceSchedulerLocalCursor.blocks(SourceSchedulerQueueActorCursorEntry.cursor V s)who=(low,high)->
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))=None->
 exists out stopOut choice control events,
 SourceSchedulerNextReadySegment.Segment V hash base gate ds jobs who s out stop stopOut(SourceSchedulerNextReadyControl.mkState low high SourceSchedulerNextReadyControl.Stop)choice control events /\
 SourceSchedulerNextReadySegment.Endpoint V who choice out /\
 SourceSchedulerWorkerTrace.Runs T(length ds)(SourceSchedulerWorkerControl.mkState T timing None low high SourceSchedulerWorkerControl.Choose)
 (SourceSchedulerWorkerControl.Selected T::map(SourceSchedulerWorkerControl.ReadyEvent T)control)(SourceSchedulerWorkerControl.after_ready T timing choice).
Proof.
 intros Eligible Free Block Unowned.
 destruct(SourceSchedulerNextReadyIteration.complete V hash base gate ds jobs who s stop low high Eligible Free Block Unowned)as[out[stopOut[choice[control[events[Run End]]]]]].
 exists out,stopOut,choice,control,events;split;[exact Run|split;[exact End|]].
 apply SourceSchedulerWorkerTrace.start;exact(SourceSchedulerNextReadySegment.source_run Run).
Qed.
End Payload.
End SourceSchedulerWorkerNextReady.
Print Assumptions SourceSchedulerWorkerNextReady.complete.
