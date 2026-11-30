(** Actual publication changes records and activates a release frame,
    while preserving the caller's prerequisites for the release body. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerQueueActorReleaseEntry SourceSchedulerQueueActorState
 SourceDeferredCallerProgram SourceSchedulerQueueActorAmbientCalls SourceSchedulerRoutedState
 SourceSchedulerQueueActorCounterTicks SourceSchedulerQueueActorCursorTicks SourceSchedulerGlobalState
 SourceSchedulerMutex SourceSchedulerQueueActorMutexProtocol.
Unset Implicit Arguments.
Module SourceSchedulerPublicationReleaseReady.
Section Payload.
Context(V:Type).
Record Ready who s:Prop:=ready{
 counters:SourceSchedulerQueueActorReleaseEntry.Ready V who s;
 actor:exists answer,SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer);
 phase:SourceSchedulerQueueActorAmbientCalls.Free V who s;
 buffer:SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s)who=nil;
 mutex:SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))=None}.
Theorem stable who s out:SourceSchedulerQueueActorCursorTicks.Stable V s out->Ready who s->Ready who out.
Proof.
 intros(Counts & Buffers & Locals & Physical & Receipts)[Counters Actor Phase Buffer Mutex];constructor.
 - intros key cell At;apply(Counters key cell);rewrite<-Counts;exact At.
 - destruct Actor as[answer At];exists answer;rewrite Locals;exact At.
 - unfold SourceSchedulerQueueActorAmbientCalls.Free,SourceSchedulerQueueActorMutexProtocol.phase,SourceSchedulerQueueActorMutexProtocol.mutex;rewrite(proj1 Physical);exact Phase.
 - rewrite Buffers;exact Buffer.
 - unfold SourceSchedulerQueueActorMutexProtocol.mutex;rewrite(proj1 Physical);exact Mutex.
Qed.
End Payload.
End SourceSchedulerPublicationReleaseReady.
Print Assumptions SourceSchedulerPublicationReleaseReady.stable.
