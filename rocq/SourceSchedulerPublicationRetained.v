(** Resources at the literal release return before its optional head is
    either taken by a worker or deferred by the commit thread. The exact
    retained buffer prevents silent disposal or duplication of ready work. *)
From ConLeche Require Import SourceSchedulerQueueActorReleaseEntry SourceSchedulerQueueActorState
 SourceDeferredCallerProgram SourceSchedulerQueueActorAmbientCalls SourceSchedulerRoutedState
 SourceSchedulerQueueActorCounterTicks SourceSchedulerMutex SourceSchedulerQueueActorMutexProtocol
 SourceSchedulerQueueActorReleaseReturn.
Unset Implicit Arguments.
Module SourceSchedulerPublicationRetained.
Section Payload.
Context(V:Type).
Record Ready who answer s:Prop:=ready{
 counters:SourceSchedulerQueueActorReleaseEntry.Ready V who s;
 actor:SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer);
 phase:SourceSchedulerQueueActorAmbientCalls.Free V who s;
 buffer:SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s)who=SourceSchedulerQueueActorReleaseReturn.kept answer;
 mutex:SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))=None}.
End Payload.
End SourceSchedulerPublicationRetained.
