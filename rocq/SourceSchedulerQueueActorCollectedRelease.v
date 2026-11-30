(** The actual collected release buffer selects the next literal queue
    call at a pure source call boundary. Empty/singleton buffers return
    immediately; a larger buffer enqueues its tail and notifies once for
    each queued record before returning its first element. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution
 SourceSchedulerQueueActorCallEntry SourceSchedulerQueueActorRepeatedExecution SourceDeferredCallerProgram
 SourceSchedulerQueueActorCounterTicks SourceSchedulerQueueActorCallsComplete SourceSchedulerRoutedState
 SourceSchedulerQueueActorMutexProtocol SourceSchedulerMutex SourceSchedulerRawDeferredState.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorCollectedRelease.
Section Payload.
Context(V:Type).
Theorem complete hash base gate ds jobs s who answer:
 SourceSchedulerQueueActorRepeatedExecution.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)->
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))=None->exists out,
 SourceSchedulerQueueActorRepeatedExecution.Runs V hash base gate ds jobs s out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return(hd_error(SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s)who))).
Proof.
 intros Before At Free;set(entered:=SourceSchedulerQueueActorCallEntry.enter V SourceSchedulerQueueActorCallEntry.CollectedRelease who s).
 assert(Enter:SourceSchedulerQueueActorRepeatedExecution.Step V hash base gate ds jobs s entered)by(eapply SourceSchedulerQueueActorRepeatedExecution.entry;exact At).
 destruct(SourceSchedulerQueueActorRepeatedExecution.one V hash base gate ds jobs s entered Enter Before)as[Valid[Quiet[Protocol[Only Finite]]]].
 pose proof(SourceSchedulerQueueActorCallEntry.selected V SourceSchedulerQueueActorCallEntry.CollectedRelease who s)as EntryAt.
 change(SourceSchedulerQueueActorState.actors V entered who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.release(SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s)who)))in EntryAt.
 destruct(SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s)who)as[|first[|second rest]]eqn:Local.
 - exists entered;split;[eapply SourceSchedulerQueueActorRepeatedExecution.more;[exact Enter|constructor]|exact EntryAt].
 - exists entered;split;[eapply SourceSchedulerQueueActorRepeatedExecution.more;[exact Enter|constructor]|exact EntryAt].
 - assert(Layout:SourceSchedulerRoutedState.buffers V(SourceSchedulerRawDeferredState.routing V(SourceSchedulerQueueActorState.shared V entered))who=[first]++second::rest).
   { change(SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s)who=first::second::rest);exact Local. }
   destruct(SourceSchedulerQueueActorCallsComplete.enqueue V who hash base gate ds jobs entered [first](second::rest)(Some first)(length(second::rest))Valid Quiet Only(Protocol who)EntryAt Finite Free Layout)
   as[out[Run[After[Ready OutAt]]]].
   exists out;split;[eapply SourceSchedulerQueueActorRepeatedExecution.more;[exact Enter|apply SourceSchedulerQueueActorRepeatedExecution.lift;exact Run]|exact OutAt].
Qed.
End Payload.
End SourceSchedulerQueueActorCollectedRelease.
Print Assumptions SourceSchedulerQueueActorCollectedRelease.complete.
