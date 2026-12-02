(** stopWorkers' uncontended scheduler synchronization path follows the
    literal request/acquire/unlock/notifyAll sequence. Actual primitive
    replies determine each state. Queue-transaction inactivity is derived
    from acquisition and the existing invariant, not supplied as a guard.
    Contended waiting and whole-worker task placement remain separate. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorAmbientExecution
 SourceSchedulerQueueActorIdleMutex SourceSchedulerQueueActorMutexProtocol SourceSchedulerIdleMutexActions
 SourceSchedulerIdleMutexFacts SourceSchedulerMutex SourceSchedulerDeferredLock SourceDeferredConcurrentRefs
 SourceSchedulerRawDeferredState SourceDeferredCallerProgram SourceDeferredCallerLockGrammar SourceSchedulerRecordTrace.
Unset Implicit Arguments.
Module SourceSchedulerControlledStopNotify.
Section Payload.
Context(V:Type).
Definition mutex s:=SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s).
Definition run who s:=match SourceSchedulerMutex.begin who(mutex s)with
 |None=>None|Some requested=>match SourceSchedulerMutex.acquire who requested with
 |None=>None|Some acquired=>match SourceSchedulerMutex.unlock who acquired with
 |None=>None|Some released=>Some(SourceSchedulerQueueActorIdleMutex.apply_mutex V
  (SourceSchedulerQueueActorIdleMutex.apply_mutex V(SourceSchedulerQueueActorIdleMutex.apply_mutex V
   (SourceSchedulerQueueActorIdleMutex.apply_mutex V s requested)acquired)released)
   (SourceSchedulerMutex.notify_all released))end end end.
Definition Call who s out:=exists answer,
 SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer) /\ run who s=Some out.
Theorem records hash base gate ds jobs who s out:
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs s->Call who s out->
 SourceSchedulerRecordTrace.Ambient V hash base gate ds jobs s out.
Proof.
 intros Before[answer[Actor Run]];unfold run in Run.
 destruct(SourceSchedulerMutex.begin who(mutex s))as[requested|]eqn:Request;[|discriminate].
 destruct(SourceSchedulerMutex.acquire who requested)as[acquired|]eqn:Acquire;[|discriminate].
 destruct(SourceSchedulerMutex.unlock who acquired)as[released|]eqn:Release;[|discriminate].
 injection Run as Out;subst out.
 set(waiting:=SourceSchedulerQueueActorIdleMutex.apply_mutex V s requested).
 assert(First:SourceSchedulerQueueActorAmbientExecution.Step V hash base gate ds jobs s waiting).
 { eapply SourceSchedulerQueueActorAmbientExecution.idle with(operation:=SourceSchedulerIdleMutexActions.Request)(who:=who)(answer:=answer);[exact Actor|exact I|exact Request]. }
 pose proof(SourceSchedulerQueueActorAmbientExecution.one V hash base gate ds jobs s waiting First Before)as WaitingValid.
 assert(Inactive:SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V(SourceSchedulerQueueActorState.shared V waiting)))=None).
 { exact(proj1(SourceSchedulerIdleMutexFacts.before_acquire V hash base gate ds jobs(SourceSchedulerQueueActorState.shared V waiting)who acquired
    (SourceSchedulerQueueActorState.shared_valid V hash base gate ds jobs waiting(proj1 WaitingValid))Acquire)). }
 set(locked:=SourceSchedulerQueueActorIdleMutex.apply_mutex V waiting acquired).
 assert(Second:SourceSchedulerQueueActorAmbientExecution.Step V hash base gate ds jobs waiting locked).
 { eapply SourceSchedulerQueueActorAmbientExecution.idle with(operation:=SourceSchedulerIdleMutexActions.Acquire)(who:=who)(answer:=answer);[exact Actor|exact I|exact Acquire]. }
 set(unlocked:=SourceSchedulerQueueActorIdleMutex.apply_mutex V locked released).
 assert(Third:SourceSchedulerQueueActorAmbientExecution.Step V hash base gate ds jobs locked unlocked).
 { eapply SourceSchedulerQueueActorAmbientExecution.idle with(operation:=SourceSchedulerIdleMutexActions.Release)(who:=who)(answer:=answer);[exact Actor|exact Inactive|exact Release]. }
 assert(Fourth:SourceSchedulerQueueActorAmbientExecution.Step V hash base gate ds jobs unlocked
  (SourceSchedulerQueueActorIdleMutex.apply_mutex V unlocked(SourceSchedulerMutex.notify_all released))).
 { eapply SourceSchedulerQueueActorAmbientExecution.idle with(operation:=SourceSchedulerIdleMutexActions.NotifyAll)(who:=who)(answer:=answer);[exact Actor|exact I|reflexivity]. }
 eapply SourceSchedulerRecordTrace.ambient_more;[exact First|reflexivity|].
 eapply SourceSchedulerRecordTrace.ambient_more;[exact Second|reflexivity|].
 eapply SourceSchedulerRecordTrace.ambient_more;[exact Third|reflexivity|].
 eapply SourceSchedulerRecordTrace.ambient_more;[exact Fourth|reflexivity|constructor].
Qed.
Theorem wakes who s out:Call who s out->
 (forall observer,SourceSchedulerQueueActorState.actors V out observer=SourceSchedulerQueueActorState.actors V s observer) /\
 SourceSchedulerMutex.owner(mutex out)=None /\
 (forall observer,SourceSchedulerMutex.threads(mutex out)observer<>SourceSchedulerMutex.Sleeping).
Proof.
 intros[answer[Actor Run]];unfold run in Run.
 destruct(SourceSchedulerMutex.begin who(mutex s))as[requested|]eqn:Request;[|discriminate].
 destruct(SourceSchedulerMutex.acquire who requested)as[acquired|]eqn:Acquire;[|discriminate].
 destruct(SourceSchedulerMutex.unlock who acquired)as[released|]eqn:Release;[|discriminate].
 injection Run as Out;subst out;split;[intro;reflexivity|split].
 - exact(proj1(SourceSchedulerIdleMutexFacts.unlocked who acquired released Release)).
 - intro observer;change(SourceSchedulerMutex.threads(SourceSchedulerMutex.notify_all released)observer<>SourceSchedulerMutex.Sleeping).
   cbn[SourceSchedulerMutex.notify_all SourceSchedulerMutex.threads];destruct(SourceSchedulerMutex.threads released observer);discriminate.
Qed.
Theorem complete who s answer:
 SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)->
 SourceSchedulerQueueActorMutexProtocol.ModePhase SourceDeferredCallerLockGrammar.Free(SourceSchedulerQueueActorMutexProtocol.phase V who(SourceSchedulerQueueActorState.shared V s))->
 SourceSchedulerMutex.owner(mutex s)=None->exists out,Call who s out.
Proof.
 intros Actor Phase Free.
 change(SourceSchedulerMutex.threads(mutex s)who=SourceSchedulerMutex.Idle \/ SourceSchedulerMutex.threads(mutex s)who=SourceSchedulerMutex.Released)in Phase.
 assert(Request:exists requested,SourceSchedulerMutex.begin who(mutex s)=Some requested).
 { destruct Phase as[Phase|Phase];eexists;unfold SourceSchedulerMutex.begin;rewrite Phase;reflexivity. }
 destruct Request as[requested Request].
 destruct(SourceSchedulerIdleMutexFacts.requested who _ requested Request)as[Owner Requested].
 assert(Acquire:exists acquired,SourceSchedulerMutex.acquire who requested=Some acquired).
 { eexists;unfold SourceSchedulerMutex.acquire;rewrite Owner,Free,Requested;reflexivity. }
 destruct Acquire as[acquired Acquire].
 destruct(SourceSchedulerIdleMutexFacts.acquired who _ acquired Acquire)as[_[Owned Held]].
 assert(Release:exists released,SourceSchedulerMutex.unlock who acquired=Some released).
 { eexists;unfold SourceSchedulerMutex.unlock;rewrite Owned,Held,PeanoNat.Nat.eqb_refl;reflexivity. }
 destruct Release as[released Release];eexists;exists answer;split;[exact Actor|unfold run;rewrite Request,Acquire,Release;reflexivity].
Qed.
End Payload.
End SourceSchedulerControlledStopNotify.
Print Assumptions SourceSchedulerControlledStopNotify.records.
Print Assumptions SourceSchedulerControlledStopNotify.complete.
Print Assumptions SourceSchedulerControlledStopNotify.wakes.
