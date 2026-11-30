(** stopWorkers' notifyAll changes every actual sleeper to the
    reacquiring phase and grants ownership to nobody. The notifying
    caller retains its free phase, and all private queue controls and
    shared resource invariants persist. Source placement follows its
    stop store and empty lock/unlock interval. *)
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorAmbientExecution
 SourceSchedulerQueueActorIdleMutex SourceSchedulerIdleMutexActions SourceSchedulerQueueActorMutexProtocol
 SourceDeferredCallerProgram SourceDeferredCallerLockGrammar SourceSchedulerMutex SourceSchedulerMutexCallerFrames.
From ConLeche Require Import SourceSchedulerQueueActorPopFrames.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorNotifyAllFramed.
Section Payload.
Context(V:Type).
Theorem complete hash base gate ds jobs s who answer:
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)->
 SourceSchedulerQueueActorMutexProtocol.ModePhase SourceDeferredCallerLockGrammar.Free(SourceSchedulerQueueActorMutexProtocol.phase V who(SourceSchedulerQueueActorState.shared V s))->exists out,
 SourceSchedulerQueueActorAmbientExecution.Step V hash base gate ds jobs s out /\ SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs out /\
 SourceSchedulerQueueActorMutexProtocol.ModePhase SourceDeferredCallerLockGrammar.Free(SourceSchedulerQueueActorMutexProtocol.phase V who(SourceSchedulerQueueActorState.shared V out)) /\
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V out))=SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s)) /\
 (forall observer,SourceSchedulerQueueActorState.actors V out observer=SourceSchedulerQueueActorState.actors V s observer) /\
 (forall observer,SourceSchedulerQueueActorMutexProtocol.phase V observer(SourceSchedulerQueueActorState.shared V out)=match SourceSchedulerQueueActorMutexProtocol.phase V observer(SourceSchedulerQueueActorState.shared V s)with SourceSchedulerMutex.Sleeping=>SourceSchedulerMutex.Reacquiring|phase=>phase end) /\
 (forall observer,SourceSchedulerQueueActorMutexProtocol.phase V observer(SourceSchedulerQueueActorState.shared V s)=SourceSchedulerMutex.Sleeping->SourceSchedulerQueueActorMutexProtocol.phase V observer(SourceSchedulerQueueActorState.shared V out)=SourceSchedulerMutex.Reacquiring) /\ SourceSchedulerQueueActorPopFrames.Frame V s out.
Proof.
 intros Before At Phase;set(out:=SourceSchedulerQueueActorIdleMutex.apply_mutex V s(SourceSchedulerMutex.notify_all(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s)))).
 assert(Actual:SourceSchedulerQueueActorAmbientExecution.Step V hash base gate ds jobs s out).
 { eapply SourceSchedulerQueueActorAmbientExecution.idle with(operation:=SourceSchedulerIdleMutexActions.NotifyAll)(who:=who)(answer:=answer);[exact At|exact I|reflexivity]. }
 exists out;split;[exact Actual|split;[eapply SourceSchedulerQueueActorAmbientExecution.one;[exact Actual|exact Before]|split]].
 - change(SourceSchedulerQueueActorMutexProtocol.ModePhase SourceDeferredCallerLockGrammar.Free(SourceSchedulerMutex.threads(SourceSchedulerMutex.notify_all(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s)))who)).
   rewrite SourceSchedulerMutexCallerFrames.notified_all;[exact Phase|].
   change(SourceSchedulerQueueActorMutexProtocol.phase V who(SourceSchedulerQueueActorState.shared V s)<>SourceSchedulerMutex.Sleeping);destruct Phase as[Phase|Phase];rewrite Phase;discriminate.
 - split;[reflexivity|split;[intro;reflexivity|split;[intro;reflexivity|]]].
   split.
   + intros observer Sleeping;change(SourceSchedulerMutex.threads(SourceSchedulerMutex.notify_all(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s)))observer=SourceSchedulerMutex.Reacquiring).
     cbn[SourceSchedulerMutex.notify_all SourceSchedulerMutex.threads];change(SourceSchedulerMutex.threads(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))observer=SourceSchedulerMutex.Sleeping)in Sleeping;rewrite Sleeping;reflexivity.
   + apply SourceSchedulerQueueActorPopFrames.routing;reflexivity.
Qed.
End Payload.
End SourceSchedulerQueueActorNotifyAllFramed.
Print Assumptions SourceSchedulerQueueActorNotifyAllFramed.complete.
