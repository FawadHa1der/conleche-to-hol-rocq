(** The release tail executes the actual collected buffer.  Empty and
    singleton buffers return directly.  Longer buffers execute every lock,
    setup, tree/count operation, unlock, and notification for the exact
    tail while retaining its head.  The selected trace supplies release
    control, rather than an assumed semantic endpoint on a Step. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerReleaseControl SourceSchedulerReleaseQueueTrace
 SourceSchedulerReleaseQueueEnqueue SourceSchedulerQueueActorState
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorAmbientCalls
 SourceSchedulerQueueActorCallerProtocol SourceSchedulerQueueActorMutexProtocol
 SourceSchedulerQueueActorCounterTicks SourceSchedulerQueueActorCallEntry
 SourceSchedulerQueueActorEnqueueFrames SourceSchedulerQueueActorTailProgress
 SourceSchedulerRawDeferredState SourceSchedulerRoutedState SourceSchedulerMutex
 SourceDeferredCallerProgram SourceDeferredCallerLockGrammar.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerReleaseQueueCollected.
Section Payload.
Context(V:Type).
Local Abbreviation buffer s who :=
 (SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s)who).
Theorem protocol s who:
 SourceSchedulerQueueActorState.actors V s who=
  SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.release(buffer s who))->
 SourceSchedulerQueueActorAmbientCalls.Free V who s->
 SourceSchedulerQueueActorCallerProtocol.Valid V who s.
Proof.
 intros At Free;unfold SourceSchedulerQueueActorCallerProtocol.Valid,SourceSchedulerQueueActorState.caller;
 rewrite At;exists SourceDeferredCallerLockGrammar.Free;split;
 [apply SourceDeferredCallerLockGrammar.released|exact Free].
Qed.
Theorem path hash base gate ds jobs s who:
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs s->
 SourceSchedulerQueueActorState.actors V s who=
  SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.release(buffer s who))->
 SourceSchedulerQueueActorAmbientCalls.Free V who s->
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))=None->
 exists out,
 SourceSchedulerReleaseQueueTrace.Runs V who hash base gate ds jobs s out /\
 SourceSchedulerQueueActorState.actors V out who=
  SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return(hd_error(buffer s who))) /\
 SourceSchedulerQueueActorEnqueueFrames.Frame V who(firstn 1(buffer s who))s out /\
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorTailProgress.mutex V out)=None.
Proof.
 intros Before At Free Unowned.
 destruct Before as[Valid[Quiet[Active[Only Finite]]]].
 pose proof(protocol s who At Free)as OwnProtocol.
 destruct(buffer s who)as[|first[|second rest]]eqn:Local.
 - exists s;split;[constructor|split;[exact At|split;[|exact Unowned]]].
   split;[reflexivity|split;[exact Local|reflexivity]].
 - exists s;split;[constructor|split;[exact At|split;[|exact Unowned]]].
   split;[reflexivity|split;[exact Local|reflexivity]].
 - assert(Layout:SourceSchedulerRoutedState.buffers V
    (SourceSchedulerRawDeferredState.routing V(SourceSchedulerQueueActorState.shared V s))who=
    [first]++second::rest)by exact Local.
   destruct(SourceSchedulerReleaseQueueEnqueue.enqueue V who hash base gate ds jobs s [first]
    (second::rest)(Some first)(length(second::rest))Valid Quiet Only OwnProtocol At Finite Unowned Layout)
    as[out[Run[After[Ready[OutAt[Frame Owner]]]]]].
   exists out;split;[exact Run|split;[exact OutAt|split;assumption]].
Qed.
Theorem queued hash base gate ds jobs parent s who:
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs s->
 SourceSchedulerQueueActorState.actors V s who=
  SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.release(buffer s who))->
 SourceSchedulerQueueActorAmbientCalls.Free V who s->
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))=None->
 exists out,
 SourceSchedulerReleaseControl.Runs V hash base gate ds jobs who parent
  (SourceSchedulerReleaseControl.state V s SourceSchedulerReleaseControl.Queuing)
  (SourceSchedulerReleaseControl.state V out(SourceSchedulerReleaseControl.Done(hd_error(buffer s who)))) /\
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs out /\
 SourceSchedulerQueueActorState.actors V out who=
  SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return(hd_error(buffer s who))) /\
 SourceSchedulerQueueActorAmbientCalls.Free V who out /\
 SourceSchedulerQueueActorEnqueueFrames.Frame V who(firstn 1(buffer s who))s out /\
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorTailProgress.mutex V out)=None.
Proof.
 intros Before At Free Unowned.
 destruct(path hash base gate ds jobs s who Before At Free Unowned)
  as[out[Run[OutAt[Frame Owner]]]].
 pose proof(SourceSchedulerReleaseQueueTrace.actual V who hash base gate ds jobs s out Run)as Actual.
 exists out;split.
 - exact(SourceSchedulerReleaseQueueTrace.finished V who hash base gate ds jobs parent s out
    (hd_error(buffer s who))Run OutAt).
 - split.
   + eapply SourceSchedulerQueueActorAmbientExecution.history;
     [apply SourceSchedulerQueueActorAmbientExecution.lift;exact Actual|exact Before].
   + split;[exact OutAt|split;[|split;assumption]].
     eapply SourceSchedulerQueueActorCallerProtocol.returned;
     [eapply SourceSchedulerQueueActorCallerProtocol.history;
       [exact Actual|exact(protocol s who At Free)]|exact OutAt].
Qed.
Theorem collected hash base gate ds jobs parent s who answer:
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs s->
 SourceSchedulerQueueActorState.actors V s who=
  SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)->
 SourceSchedulerQueueActorAmbientCalls.Free V who s->
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))=None->
 exists out,
 SourceSchedulerReleaseControl.Runs V hash base gate ds jobs who parent
  (SourceSchedulerReleaseControl.state V s SourceSchedulerReleaseControl.QueueEntry)
  (SourceSchedulerReleaseControl.state V out(SourceSchedulerReleaseControl.Done(hd_error(buffer s who)))) /\
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs out /\
 SourceSchedulerQueueActorState.actors V out who=
  SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return(hd_error(buffer s who))) /\
 SourceSchedulerQueueActorAmbientCalls.Free V who out /\
 SourceSchedulerQueueActorEnqueueFrames.Frame V who(firstn 1(buffer s who))s out /\
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorTailProgress.mutex V out)=None.
Proof.
 intros Before At Free Unowned.
 set(entered:=SourceSchedulerQueueActorCallEntry.enter V SourceSchedulerQueueActorCallEntry.CollectedRelease who s).
 assert(Enter:SourceSchedulerQueueActorAmbientExecution.Step V hash base gate ds jobs s entered)
  by(eapply SourceSchedulerQueueActorAmbientExecution.entry;[exact At|exact Free]).
 pose proof(SourceSchedulerQueueActorAmbientExecution.one V hash base gate ds jobs s entered Enter Before)as Entered.
 pose proof(SourceSchedulerQueueActorCallEntry.selected V SourceSchedulerQueueActorCallEntry.CollectedRelease who s)as EntryAt.
 change(SourceSchedulerQueueActorState.actors V entered who=
  SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.release(buffer entered who)))in EntryAt.
 destruct(queued hash base gate ds jobs parent entered who Entered EntryAt Free Unowned)
  as[out[Run[After[OutAt[OutFree[Frame Owner]]]]]].
 exists out;split.
 - eapply SourceSchedulerReleaseControl.more;
   [eapply SourceSchedulerReleaseControl.enter;[exact At|exact Free]|exact Run].
 - split;[exact After|split;[exact OutAt|split;[exact OutFree|split;assumption]]].
Qed.
End Payload.
End SourceSchedulerReleaseQueueCollected.
Print Assumptions SourceSchedulerReleaseQueueCollected.path.
Print Assumptions SourceSchedulerReleaseQueueCollected.queued.
Print Assumptions SourceSchedulerReleaseQueueCollected.collected.
