(** Complete source idle lock entry while the mutex is available.
    The request and acquisition are the actual primitive calls. Successful
    acquisition derives that no queue transaction is active; callers do
    not supply this fact as a source guard. Contended acquisition and
    placement after cursor exhaustion remain enclosing worker obligations. *)
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorAmbientExecution
 SourceSchedulerQueueActorIdleMutex SourceSchedulerControlledIdleMutex SourceSchedulerIdleMutexActions SourceSchedulerIdleMutexFacts
 SourceSchedulerQueueActorMutexProtocol SourceDeferredCallerProgram SourceDeferredCallerLockGrammar
 SourceSchedulerMutex SourceSchedulerDeferredLock SourceDeferredConcurrentRefs SourceSchedulerRawDeferredState.
Unset Implicit Arguments.
Module SourceSchedulerControlledIdleEntry.
Section Payload.
Context(V:Type).
Theorem complete hash base gate ds jobs s who answer:
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)->
 SourceSchedulerQueueActorMutexProtocol.ModePhase SourceDeferredCallerLockGrammar.Free(SourceSchedulerQueueActorMutexProtocol.phase V who(SourceSchedulerQueueActorState.shared V s))->
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))=None->exists waiting out,
 SourceSchedulerControlledIdleMutex.Call V SourceSchedulerIdleMutexActions.Request who s waiting /\
 SourceSchedulerControlledIdleMutex.Call V SourceSchedulerIdleMutexActions.Acquire who waiting out /\ SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer) /\
 SourceSchedulerQueueActorMutexProtocol.phase V who(SourceSchedulerQueueActorState.shared V out)=SourceSchedulerMutex.Held /\
 SourceSchedulerRawDeferredState.transaction V(SourceSchedulerQueueActorState.shared V out)=None /\
 SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V(SourceSchedulerQueueActorState.shared V out)))=None.
Proof.
 intros Before At Phase Free.
 assert(Request:exists mutex,SourceSchedulerMutex.begin who(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))=Some mutex).
 { change(SourceSchedulerMutex.threads(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))who=SourceSchedulerMutex.Idle \/ SourceSchedulerMutex.threads(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))who=SourceSchedulerMutex.Released)in Phase.
   destruct Phase as[Phase|Phase];eexists;unfold SourceSchedulerMutex.begin;rewrite Phase;reflexivity. }
 destruct Request as[requested Request].
 set(waiting:=SourceSchedulerQueueActorIdleMutex.apply_mutex V s requested).
 assert(First:SourceSchedulerQueueActorAmbientExecution.Step V hash base gate ds jobs s waiting).
 { eapply SourceSchedulerQueueActorAmbientExecution.idle with(operation:=SourceSchedulerIdleMutexActions.Request)(who:=who)(answer:=answer);[exact At|exact I|exact Request]. }
 pose proof(SourceSchedulerQueueActorAmbientExecution.one V hash base gate ds jobs s waiting First Before)as WaitingValid.
 destruct(SourceSchedulerIdleMutexFacts.requested who _ requested Request)as[Same Acquiring].
 assert(RequestedFree:SourceSchedulerMutex.owner requested=None)by(rewrite Same;exact Free).
 assert(Acquire:exists mutex,SourceSchedulerMutex.acquire who requested=Some mutex).
 { eexists;unfold SourceSchedulerMutex.acquire;rewrite RequestedFree,Acquiring;reflexivity. }
 destruct Acquire as[acquired Acquire].
 set(out:=SourceSchedulerQueueActorIdleMutex.apply_mutex V waiting acquired).
 assert(WaitingAt:SourceSchedulerQueueActorState.actors V waiting who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer))by exact At.
 assert(Second:SourceSchedulerQueueActorAmbientExecution.Step V hash base gate ds jobs waiting out).
 { eapply SourceSchedulerQueueActorAmbientExecution.idle with(operation:=SourceSchedulerIdleMutexActions.Acquire)(who:=who)(answer:=answer);[exact WaitingAt|exact I|exact Acquire]. }
 pose proof(SourceSchedulerQueueActorAmbientExecution.one V hash base gate ds jobs waiting out Second WaitingValid)as After.
 destruct(SourceSchedulerIdleMutexFacts.before_acquire V hash base gate ds jobs(SourceSchedulerQueueActorState.shared V waiting)who acquired
   (SourceSchedulerQueueActorState.shared_valid V hash base gate ds jobs waiting(proj1 WaitingValid))Acquire)as[Inactive NoTransaction].
 exists waiting,out;split;[exists answer,requested;repeat split;try exact At;try exact Request;reflexivity|split].
 - exists answer,acquired;repeat split;try exact WaitingAt;try exact Acquire;reflexivity.
 - split;[exact After|split;[exact At|split]].
   + exact(proj2(proj2(SourceSchedulerIdleMutexFacts.acquired who requested acquired Acquire))).
   + split;[exact NoTransaction|exact Inactive].
Qed.
End Payload.
End SourceSchedulerControlledIdleEntry.
Print Assumptions SourceSchedulerControlledIdleEntry.complete.
