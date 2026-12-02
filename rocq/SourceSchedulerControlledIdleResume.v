(** A worker already made eligible by a real notification or spurious
    wake reacquires the available mutex and executes nextReady's unlock.
    Acquisition derives transaction absence. This does not invent a wakeup
    for a sleeping thread or assert progress while another owner holds it. *)
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorAmbientExecution
 SourceSchedulerQueueActorIdleMutex SourceSchedulerControlledIdleMutex SourceSchedulerIdleMutexActions SourceSchedulerIdleMutexFacts
 SourceSchedulerControlledIdleExit SourceSchedulerQueueActorMutexProtocol SourceDeferredCallerProgram
 SourceDeferredCallerLockGrammar SourceSchedulerMutex SourceSchedulerRawDeferredState.
Unset Implicit Arguments.
Module SourceSchedulerControlledIdleResume.
Section Payload.
Context(V:Type).
Theorem complete hash base gate ds jobs s who answer:
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)->
 SourceSchedulerQueueActorMutexProtocol.phase V who(SourceSchedulerQueueActorState.shared V s)=SourceSchedulerMutex.Reacquiring->SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))=None->exists locked out,
 SourceSchedulerControlledIdleMutex.Call V SourceSchedulerIdleMutexActions.Acquire who s locked /\
 SourceSchedulerControlledIdleMutex.Call V SourceSchedulerIdleMutexActions.Release who locked out /\ SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer) /\
 SourceSchedulerQueueActorMutexProtocol.ModePhase SourceDeferredCallerLockGrammar.Free(SourceSchedulerQueueActorMutexProtocol.phase V who(SourceSchedulerQueueActorState.shared V out)) /\
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V out))=None.
Proof.
 intros Before At Phase Free.
 assert(Acquire:exists mutex,SourceSchedulerMutex.acquire who(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))=Some mutex).
 { change(SourceSchedulerMutex.threads(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))who=SourceSchedulerMutex.Reacquiring)in Phase.
   eexists;unfold SourceSchedulerMutex.acquire;rewrite Free,Phase;reflexivity. }
 destruct Acquire as[mutex Acquire];set(locked:=SourceSchedulerQueueActorIdleMutex.apply_mutex V s mutex).
 assert(First:SourceSchedulerQueueActorAmbientExecution.Step V hash base gate ds jobs s locked).
 { eapply SourceSchedulerQueueActorAmbientExecution.idle with(operation:=SourceSchedulerIdleMutexActions.Acquire)(who:=who)(answer:=answer);[exact At|exact I|exact Acquire]. }
 pose proof(SourceSchedulerQueueActorAmbientExecution.one V hash base gate ds jobs s locked First Before)as LockedValid.
 destruct(SourceSchedulerIdleMutexFacts.before_acquire V hash base gate ds jobs(SourceSchedulerQueueActorState.shared V s)who mutex
   (SourceSchedulerQueueActorState.shared_valid V hash base gate ds jobs s(proj1 Before))Acquire)as[Inactive NoTransaction].
 assert(Held:SourceSchedulerQueueActorMutexProtocol.phase V who(SourceSchedulerQueueActorState.shared V locked)=SourceSchedulerMutex.Held)by(exact(proj2(proj2(SourceSchedulerIdleMutexFacts.acquired who _ mutex Acquire)))).
 destruct(SourceSchedulerControlledIdleExit.complete V hash base gate ds jobs locked who answer false LockedValid At Held NoTransaction)
 as[out[Last[After[OutAt[Released[Unowned Transaction]]]]]].
 exists locked,out;split;[exists answer,mutex;split;[exact At|split;[exact I|split;[exact Acquire|reflexivity]]]|split;[exact Last|split;[exact After|split;[exact OutAt|split;[right;exact Released|exact Unowned]]]]].
Qed.
End Payload.
End SourceSchedulerControlledIdleResume.
Print Assumptions SourceSchedulerControlledIdleResume.complete.
