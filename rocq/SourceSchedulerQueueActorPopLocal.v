(** Pop needs the selected caller's own mutex phase and source program
    discipline. Other actors need not satisfy a queue-program mutex grammar;
    in particular this endpoint does not exclude sleeping worker phases.
    Shared reference/caller validity still holds for every actor. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution
 SourceDeferredCallerProgram SourceDeferredCallerLockGrammar SourceSchedulerQueueActorMutexProtocol
 SourceSchedulerMutex SourceDeferredTreeModifyOnly SourceSchedulerQueueCriticalComplete
 SourceSchedulerQueueActorReadProgress SourceSchedulerQueueActorLockProgress SourceSchedulerQueueActorCriticalComplete
 SourceSchedulerQueueActorPhysicalHistory SourceSchedulerQueueActorPaths SourceSchedulerDeferredCallerState
 SourceSchedulerRawDeferredState SourceSchedulerTreeFramedComplete.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorPopLocal.
Theorem critical_typed:SourceDeferredCallerLockGrammar.Typed SourceDeferredCallerLockGrammar.Held SourceSchedulerQueueCriticalComplete.pop.
Proof.
 apply SourceDeferredCallerLockGrammar.remove;intro answer;destruct answer.
 - apply SourceDeferredCallerLockGrammar.subtract;apply SourceDeferredCallerLockGrammar.unlock;apply SourceDeferredCallerLockGrammar.returned.
 - apply SourceDeferredCallerLockGrammar.unlock;apply SourceDeferredCallerLockGrammar.returned.
Qed.
Section Payload.
Context(V:Type)(who:nat).
Theorem complete hash base gate ds jobs s:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->SourceDeferredTreeModifyOnly.Only(SourceSchedulerQueueActorExecution.raw V s)->
 SourceSchedulerQueueActorMutexProtocol.Valid V who(SourceSchedulerQueueActorState.caller V who s)->SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready SourceDeferredCallerProgram.pop->
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))=None->exists out result,
 SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs s out /\ SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return result).
Proof.
 intros Valid Quiet Only Protocol At Free.
 assert(Phase:SourceSchedulerQueueActorMutexProtocol.ModePhase SourceDeferredCallerLockGrammar.Free(SourceSchedulerQueueActorMutexProtocol.phase V who(SourceSchedulerQueueActorState.shared V s))).
 { unfold SourceSchedulerQueueActorState.caller in Protocol;rewrite At in Protocol;destruct Protocol as[mode[Typed Phase]].
   inversion Typed;subst;exact Phase. }
 set(next:=fun value=>if value=?0 then SourceDeferredCallerProgram.Return None else SourceDeferredCallerProgram.Lock SourceSchedulerQueueCriticalComplete.pop).
 destruct(SourceSchedulerQueueActorReadProgress.complete V who hash base gate ds jobs s next Valid Quiet At)
 as[read[result[ReadRun[ReadValid[ReadQuiet[ReadAt[ReadOthers Stable]]]]]]].
 unfold next in ReadAt;destruct(result=?0)eqn:Zero.
 - exists read,None;split;[exact ReadRun|split;[exact ReadValid|split;[exact ReadQuiet|exact ReadAt]]].
 - assert(ReadProtocol:SourceSchedulerQueueActorMutexProtocol.Valid V who(SourceSchedulerQueueActorState.caller V who read)).
   { unfold SourceSchedulerQueueActorState.caller;rewrite ReadAt;exists SourceDeferredCallerLockGrammar.Free;split;[apply SourceDeferredCallerLockGrammar.lock;apply critical_typed|].
     change(SourceSchedulerQueueActorMutexProtocol.ModePhase SourceDeferredCallerLockGrammar.Free(SourceSchedulerQueueActorMutexProtocol.phase V who(SourceSchedulerQueueActorState.shared V read)));unfold SourceSchedulerQueueActorMutexProtocol.phase,SourceSchedulerQueueActorMutexProtocol.mutex;rewrite(proj1 Stable);exact Phase. }
   assert(ReadFree:SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V read))=None).
   { unfold SourceSchedulerQueueActorMutexProtocol.mutex;rewrite(proj1 Stable);exact Free. }
   pose proof(SourceSchedulerQueueActorPhysicalHistory.only V hash base gate ds jobs s read ReadRun Valid Quiet Only)as ReadOnly.
   destruct(SourceSchedulerQueueActorLockProgress.complete V who hash base gate ds jobs read SourceSchedulerQueueCriticalComplete.pop ReadValid ReadQuiet ReadProtocol ReadAt ReadFree)
   as[locked[LockRun[LockValid[LockQuiet[LockAt[Idle[Own Rest]]]]]]].
   pose proof(SourceSchedulerQueueActorPhysicalHistory.only V hash base gate ds jobs read locked LockRun ReadValid ReadQuiet ReadOnly)as LockOnly.
   destruct(SourceSchedulerQueueActorCriticalComplete.popped V who hash base gate ds jobs locked LockValid LockQuiet LockOnly LockAt Idle Own)
   as[out[Critical[After[Ready OutAt]]]].
   exists out,(SourceSchedulerTreeFramedComplete.selected V(SourceSchedulerQueueActorState.shared V locked));split.
   + eapply SourceSchedulerQueueActorPaths.append;[exact ReadRun|eapply SourceSchedulerQueueActorPaths.append;[exact LockRun|exact Critical]].
   + split;[exact After|split;[exact Ready|exact OutAt]].
Qed.
End Payload.
End SourceSchedulerQueueActorPopLocal.
Print Assumptions SourceSchedulerQueueActorPopLocal.complete.
