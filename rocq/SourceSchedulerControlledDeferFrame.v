(** Every command is selected for the actual commit owner. The caller
    defers its retained release head through the
    literal singleton enqueue, unlock and notification. The ready token
    is transferred to the queue and the caller buffer becomes empty. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution
 SourceSchedulerQueueActorCallEntry SourceSchedulerQueueActorAmbientExecution SourceDeferredCallerProgram
 SourceSchedulerQueueActorAmbientCalls SourceSchedulerQueueActorEnqueueCallFrame SourceSchedulerQueueActorEnqueueFrames
 SourceSchedulerQueueActorCounterTicks SourceSchedulerRoutedState SourceSchedulerQueueActorMutexProtocol
 SourceSchedulerMutex SourceSchedulerRawDeferredState SourceSchedulerReleaseQueueTrace SourceSchedulerReleaseQueueEnqueue.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerControlledDeferFrame.
Section Payload.
Context(V:Type).
Theorem complete hash base gate ds jobs s who key:
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs s->
 SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return(Some key))->
 SourceSchedulerQueueActorAmbientCalls.Free V who s->
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))=None->
 SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s)who=[key]->
 exists out,
 SourceSchedulerReleaseQueueTrace.Runs V who hash base gate ds jobs(SourceSchedulerQueueActorCallEntry.enter V(SourceSchedulerQueueActorCallEntry.Defer key)who s)out /\
 SourceSchedulerQueueActorAmbientExecution.Runs V hash base gate ds jobs s out /\
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return None) /\
 SourceSchedulerQueueActorAmbientCalls.Free V who out /\
 SourceSchedulerQueueActorEnqueueFrames.Frame V who[]s out /\
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V out))=None.
Proof.
 intros Before At Phase Owner Buffer.
 set(entered:=SourceSchedulerQueueActorCallEntry.enter V(SourceSchedulerQueueActorCallEntry.Defer key)who s).
 assert(Enter:SourceSchedulerQueueActorAmbientExecution.Step V hash base gate ds jobs s entered)by(eapply SourceSchedulerQueueActorAmbientExecution.entry;[exact At|exact Phase]).
 destruct(SourceSchedulerQueueActorAmbientExecution.one V hash base gate ds jobs s entered Enter Before)as[Valid[Quiet[Protocol[Only Finite]]]].
 pose proof(SourceSchedulerQueueActorCallEntry.selected V(SourceSchedulerQueueActorCallEntry.Defer key)who s)as EntryAt.
 pose proof(SourceSchedulerQueueActorAmbientCalls.entered_protocol V(SourceSchedulerQueueActorCallEntry.Defer key)who s Phase)as OwnProtocol.
 destruct(SourceSchedulerReleaseQueueEnqueue.enqueue V who hash base gate ds jobs entered[][key]None 1 Valid Quiet Only OwnProtocol EntryAt Finite Owner Buffer)
 as(out & Run & After & Ready & OutAt & Frame & OutOwner).
 assert(Actual:SourceSchedulerQueueActorAmbientExecution.Runs V hash base gate ds jobs s out).
 { eapply SourceSchedulerQueueActorAmbientExecution.more;[exact Enter|apply SourceSchedulerQueueActorAmbientExecution.lift;exact(SourceSchedulerReleaseQueueTrace.actual V who hash base gate ds jobs _ _ Run)]. }
 exists out;split;[exact Run|split;[exact Actual|split;[eapply SourceSchedulerQueueActorAmbientExecution.history;[exact Actual|exact Before]|split;[exact OutAt|split]]]].
 - eapply SourceSchedulerQueueActorAmbientCalls.finished;[exact Phase|exact(SourceSchedulerReleaseQueueTrace.actual V who hash base gate ds jobs _ _ Run)|exact OutAt].
 - split;[exact Frame|exact OutOwner].
Qed.
End Payload.
End SourceSchedulerControlledDeferFrame.
Print Assumptions SourceSchedulerControlledDeferFrame.complete.
