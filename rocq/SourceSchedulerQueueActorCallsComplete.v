(** Complete literal enqueue and pop calls in simultaneous execution.
    Pop uses the actual retained unlocked count read, including its zero
    fast path. Positive reads request/acquire the mutex and execute the
    actual critical section; enqueue also performs every notification. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution SourceSchedulerQueueActorPaths
 SourceSchedulerQueueActorPhysicalHistory SourceSchedulerQueueActorReadProgress SourceSchedulerQueueActorLockProgress
 SourceSchedulerQueueActorTreeTicks SourceSchedulerQueueActorCriticalComplete SourceSchedulerQueueActorTailProgress
 SourceSchedulerQueueActorMutexProtocol SourceSchedulerQueueActorMutexExecution SourceSchedulerQueueCriticalComplete
 SourceSchedulerRawDeferredState SourceSchedulerRoutedState SourceSchedulerMutex SourceSchedulerMutexFinite SourceSchedulerDeferredLock
 SourceDeferredTreeModifyOnly SourceDeferredCallerProgram SourceSchedulerTreeFramedComplete.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorCallsComplete.
Section Payload.
Context(V:Type)(who:nat).
Theorem enqueue hash base gate ds jobs s kept records answer notices:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->SourceDeferredTreeModifyOnly.Only(SourceSchedulerQueueActorExecution.raw V s)->SourceSchedulerQueueActorMutexProtocol.Valid V who(SourceSchedulerQueueActorState.caller V who s)->
 SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.enqueue records answer notices)->SourceSchedulerMutexFinite.Good(SourceSchedulerDeferredLock.mutex(SourceSchedulerQueueActorTreeTicks.stage V s))->
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))=None->SourceSchedulerRoutedState.buffers V(SourceSchedulerRawDeferredState.routing V(SourceSchedulerQueueActorState.shared V s))who=kept++records->exists out,
 SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs s out /\ SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\ SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer).
Proof.
 intros Valid Quiet Only Protocol At Finite Free Layout.
 destruct(SourceSchedulerQueueActorLockProgress.complete V who hash base gate ds jobs s(SourceSchedulerQueueCriticalComplete.enqueue records answer notices)Valid Quiet Protocol At Free)
 as[locked[LockRun[LockValid[LockQuiet[LockAt[Idle[Own[Refs[Routing Others]]]]]]]]].
 pose proof(SourceSchedulerQueueActorPhysicalHistory.only V hash base gate ds jobs s locked LockRun Valid Quiet Only)as LockOnly.
 pose proof(SourceSchedulerQueueActorTailProgress.finite_history V hash base gate ds jobs s locked LockRun Valid Quiet Finite)as LockFinite.
 assert(LockLayout:SourceSchedulerRoutedState.buffers V(SourceSchedulerRawDeferredState.routing V(SourceSchedulerQueueActorState.shared V locked))who=kept++records)by(rewrite Routing;exact Layout).
 destruct(SourceSchedulerQueueActorCriticalComplete.enqueued V who hash base gate ds jobs locked kept records answer notices LockValid LockQuiet LockOnly LockAt LockFinite Idle Own LockLayout)
 as[out[Critical[After[Ready OutAt]]]].
 exists out;split;[eapply SourceSchedulerQueueActorPaths.append;[exact LockRun|exact Critical]|split;[exact After|split;[exact Ready|exact OutAt]]].
Qed.
Theorem pop hash base gate ds jobs s:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->SourceDeferredTreeModifyOnly.Only(SourceSchedulerQueueActorExecution.raw V s)->SourceSchedulerQueueActorMutexExecution.Valid V s->
 SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready SourceDeferredCallerProgram.pop->SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))=None->exists out result,
 SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs s out /\ SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\ SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return result).
Proof.
 intros Valid Quiet Only Protocols At Free.
 set(next:=fun value=>if value=?0 then SourceDeferredCallerProgram.Return None else SourceDeferredCallerProgram.Lock SourceSchedulerQueueCriticalComplete.pop).
 destruct(SourceSchedulerQueueActorReadProgress.complete V who hash base gate ds jobs s next Valid Quiet At)
 as[read[result[ReadRun[ReadValid[ReadQuiet[ReadAt[ReadOthers Stable]]]]]]].
 unfold next in ReadAt;destruct(result=?0)eqn:Zero.
 - exists read,None;split;[exact ReadRun|split;[exact ReadValid|split;[exact ReadQuiet|exact ReadAt]]].
 - pose proof(SourceSchedulerQueueActorMutexExecution.history V hash base gate ds jobs s read ReadRun Protocols who)as Protocol.
   assert(ReadFree:SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V read))=None).
   { unfold SourceSchedulerQueueActorMutexProtocol.mutex;rewrite(proj1 Stable);exact Free. }
   pose proof(SourceSchedulerQueueActorPhysicalHistory.only V hash base gate ds jobs s read ReadRun Valid Quiet Only)as ReadOnly.
   destruct(SourceSchedulerQueueActorLockProgress.complete V who hash base gate ds jobs read SourceSchedulerQueueCriticalComplete.pop ReadValid ReadQuiet Protocol ReadAt ReadFree)
   as[locked[LockRun[LockValid[LockQuiet[LockAt[Idle[Own Rest]]]]]]].
   pose proof(SourceSchedulerQueueActorPhysicalHistory.only V hash base gate ds jobs read locked LockRun ReadValid ReadQuiet ReadOnly)as LockOnly.
   destruct(SourceSchedulerQueueActorCriticalComplete.popped V who hash base gate ds jobs locked LockValid LockQuiet LockOnly LockAt Idle Own)
   as[out[Critical[After[Ready OutAt]]]].
   exists out,(SourceSchedulerTreeFramedComplete.selected V(SourceSchedulerQueueActorState.shared V locked));split.
   + eapply SourceSchedulerQueueActorPaths.append;[exact ReadRun|eapply SourceSchedulerQueueActorPaths.append;[exact LockRun|exact Critical]].
   + split;[exact After|split;[exact Ready|exact OutAt]].
Qed.
End Payload.
End SourceSchedulerQueueActorCallsComplete.
Print Assumptions SourceSchedulerQueueActorCallsComplete.enqueue.
Print Assumptions SourceSchedulerQueueActorCallsComplete.pop.
