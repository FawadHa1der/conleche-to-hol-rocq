(** The worker's locked test ends in its actual unlock or atomic
    condition wait. Ownership follows from the held caller phase; absence
    of a queue transaction follows from the retained transaction field.
    Waiting releases the mutex and registers this caller as sleeping.
    It does not synthesize a wakeup or pretend the wait has returned. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorAmbientExecution
 SourceSchedulerQueueActorIdleMutex SourceSchedulerIdleMutexActions SourceSchedulerQueueActorMutexProtocol
 SourceDeferredCallerProgram SourceSchedulerMutex SourceSchedulerDeferredLock SourceDeferredConcurrentRefs
 SourceSchedulerRawDeferredState.
From ConLeche Require Import SourceSchedulerQueueActorPopFrames.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorIdleExitFramed.
Definition operation(sleep:bool):=if sleep then SourceSchedulerIdleMutexActions.Wait else SourceSchedulerIdleMutexActions.Release.
Definition result_phase(sleep:bool):=if sleep then SourceSchedulerMutex.Sleeping else SourceSchedulerMutex.Released.
Section Payload.
Context(V:Type).
Theorem complete hash base gate ds jobs s who answer sleep:
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)->
 SourceSchedulerQueueActorMutexProtocol.phase V who(SourceSchedulerQueueActorState.shared V s)=SourceSchedulerMutex.Held->SourceSchedulerRawDeferredState.transaction V(SourceSchedulerQueueActorState.shared V s)=None->exists out,
 SourceSchedulerQueueActorAmbientExecution.Step V hash base gate ds jobs s out /\ SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer) /\
 SourceSchedulerQueueActorMutexProtocol.phase V who(SourceSchedulerQueueActorState.shared V out)=result_phase sleep /\
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V out))=None /\ SourceSchedulerRawDeferredState.transaction V(SourceSchedulerQueueActorState.shared V out)=None /\ SourceSchedulerQueueActorPopFrames.Frame V s out.
Proof.
 intros Before At Held NoTransaction.
 pose proof(SourceSchedulerQueueActorState.shared_valid V hash base gate ds jobs s(proj1 Before))as Shared.
 pose proof(proj1(proj1(proj1(proj2 Shared))))as MutexValid.
 assert(Own:SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))=Some who).
 { apply(proj2(MutexValid who));exact Held. }
 assert(Inactive:SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V(SourceSchedulerQueueActorState.shared V s)))=None).
 { pose proof(proj2(proj2 Shared))as Related;unfold SourceSchedulerRawDeferredState.Related in Related;rewrite NoTransaction in Related;exact(proj1 Related). }
 set(mutex:=SourceSchedulerMutex.leave(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))who(result_phase sleep)).
 assert(Call:SourceSchedulerIdleMutexActions.run(operation sleep)who(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))=Some mutex).
 { change(SourceSchedulerMutex.threads(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))who=SourceSchedulerMutex.Held)in Held.
   unfold operation,result_phase,mutex;destruct sleep;cbn[SourceSchedulerIdleMutexActions.run];unfold SourceSchedulerMutex.wait,SourceSchedulerMutex.unlock;rewrite Own,Held,Nat.eqb_refl;reflexivity. }
 set(out:=SourceSchedulerQueueActorIdleMutex.apply_mutex V s mutex).
 assert(Actual:SourceSchedulerQueueActorAmbientExecution.Step V hash base gate ds jobs s out).
 { eapply SourceSchedulerQueueActorAmbientExecution.idle with(operation:=operation sleep)(who:=who)(answer:=answer);[exact At|destruct sleep;exact Inactive|exact Call]. }
 exists out;split;[exact Actual|split;[eapply SourceSchedulerQueueActorAmbientExecution.one;[exact Actual|exact Before]|split;[exact At|split]]].
 - change(SourceSchedulerMutex.replace(SourceSchedulerMutex.threads(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s)))who(result_phase sleep)who=result_phase sleep);apply SourceSchedulerMutex.same.
 - split;[reflexivity|split;[exact NoTransaction|apply SourceSchedulerQueueActorPopFrames.routing;reflexivity]].
Qed.
End Payload.
End SourceSchedulerQueueActorIdleExitFramed.
Print Assumptions SourceSchedulerQueueActorIdleExitFramed.complete.
