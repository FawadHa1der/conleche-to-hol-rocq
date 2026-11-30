(** The mutex protocol is derived from initialized simultaneous actor
    execution, including other callers, raw reference ticks and routing.
    At a source Lock instruction the actor can issue an actual request;
    pending requests acquire when the mutex is free. *)
From ConLeche Require Import SourceSchedulerQueueActorMutexProtocol SourceSchedulerQueueActorMutexOther
 SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution SourceSchedulerQueueActorRouting
 SourceSchedulerQueueActorTickFrames SourceSchedulerDeferredCallerState SourceSchedulerDeferredLockCaller
 SourceDeferredCallerProgram SourceDeferredCallerLockGrammar SourceSchedulerRawDeferredState
 SourceSchedulerRawDeferredInterleave SourceDeferredConcurrentRefs SourceDeferredMutexProjection
 SourceSchedulerDeferredLock SourceSchedulerMutex.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorMutexExecution.
Section Payload.
Context(V:Type).
Definition Valid s:=forall who,SourceSchedulerQueueActorMutexProtocol.Valid V who(SourceSchedulerQueueActorState.caller V who s).
Theorem count_refresh s ref event next:
 SourceDeferredConcurrentRefs.observe_count(SourceSchedulerQueueActorExecution.raw V s)ref event=Some next->
 Valid s->Valid(SourceSchedulerQueueActorExecution.refresh V s next).
Proof.
 intros Observe Before observer;rewrite SourceSchedulerQueueActorExecution.refreshed_caller.
 unfold SourceSchedulerQueueActorTickFrames.target;apply SourceSchedulerQueueActorMutexProtocol.rebase;[|exact(Before observer)].
 rewrite SourceSchedulerQueueActorState.shared_caller.
 change(SourceSchedulerMutex.threads(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control next))observer=SourceSchedulerMutex.threads(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerQueueActorExecution.raw V s)))observer).
 rewrite(SourceDeferredMutexProjection.count_observed _ ref event next Observe);reflexivity.
Qed.
Theorem tree_refresh s ref event next:
 SourceDeferredConcurrentRefs.observe_tree(SourceSchedulerQueueActorExecution.raw V s)ref event=Some next->
 Valid s->Valid(SourceSchedulerQueueActorExecution.refresh V s next).
Proof.
 intros Observe Before observer;rewrite SourceSchedulerQueueActorExecution.refreshed_caller.
 unfold SourceSchedulerQueueActorTickFrames.target;apply SourceSchedulerQueueActorMutexProtocol.rebase;[|exact(Before observer)].
 rewrite SourceSchedulerQueueActorState.shared_caller.
 change(SourceSchedulerMutex.threads(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control next))observer=SourceSchedulerMutex.threads(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerQueueActorExecution.raw V s)))observer).
 rewrite(SourceDeferredMutexProjection.tree_observed _ ref event next Observe);reflexivity.
Qed.
Theorem routing hash base gate ds jobs s out:
 SourceSchedulerQueueActorRouting.Step V hash base gate ds jobs s out->Valid s->Valid out.
Proof.
 intro Run;destruct Run;intros Before observer;rewrite SourceSchedulerQueueActorRouting.replaced_caller;
 apply SourceSchedulerQueueActorMutexProtocol.rebase;[rewrite SourceSchedulerQueueActorState.shared_caller;reflexivity|exact(Before observer)|rewrite SourceSchedulerQueueActorState.shared_caller;reflexivity|exact(Before observer)].
Qed.
Theorem one hash base gate ds jobs s out:
 SourceSchedulerQueueActorExecution.Step V hash base gate ds jobs s out->Valid s->Valid out.
Proof.
 intro Run;destruct Run as[s who out Actual|s caller ref event next Tick Observe|s caller ref event next Tick Observe|s out Actual];intro Before.
 - exact(SourceSchedulerQueueActorMutexOther.selected V who hash base gate ds jobs s out Actual Before).
 - eapply count_refresh;[exact Observe|exact Before].
 - eapply tree_refresh;[exact Observe|exact Before].
 - eapply routing;[exact Actual|exact Before].
Qed.
Theorem history hash base gate ds jobs s out:
 SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs s out->Valid s->Valid out.
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply one;[exact H|exact Before]]. Qed.
Theorem initialized hash base gate ds jobs programs out:
 (forall who,SourceDeferredCallerLockGrammar.Typed SourceDeferredCallerLockGrammar.Free(programs who))->
 SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs(SourceSchedulerQueueActorState.initial V hash base gate ds jobs programs)out->Valid out.
Proof.
 intros Programs Run;eapply history;[exact Run|intro who;apply SourceSchedulerQueueActorMutexProtocol.initialized;exact(Programs who)].
Qed.
Theorem request_available hash base gate ds jobs programs s who next:
 (forall actor,SourceDeferredCallerLockGrammar.Typed SourceDeferredCallerLockGrammar.Free(programs actor))->
 SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs(SourceSchedulerQueueActorState.initial V hash base gate ds jobs programs)s->
 SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Lock next)->exists mutex,SourceSchedulerMutex.begin who(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))=Some mutex.
Proof.
 intros Programs Run At;pose proof(initialized hash base gate ds jobs programs s Programs Run who)as Before.
 unfold SourceSchedulerQueueActorState.caller in Before;rewrite At in Before.
 pose proof(SourceSchedulerQueueActorMutexProtocol.lock_free next _ Before)as Free.
 change(SourceSchedulerMutex.threads(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))who=SourceSchedulerMutex.Idle \/ SourceSchedulerMutex.threads(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))who=SourceSchedulerMutex.Released)in Free.
 destruct Free as[Free|Free];eexists;unfold SourceSchedulerMutex.begin;rewrite Free;reflexivity.
Qed.
Theorem acquire_available hash base gate ds jobs programs s who next:
 (forall actor,SourceDeferredCallerLockGrammar.Typed SourceDeferredCallerLockGrammar.Free(programs actor))->
 SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs(SourceSchedulerQueueActorState.initial V hash base gate ds jobs programs)s->
 SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Locking(SourceSchedulerDeferredLockCaller.Waiting next)->
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))=None->exists mutex,SourceSchedulerMutex.acquire who(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))=Some mutex.
Proof.
 intros Programs Run At Free;pose proof(initialized hash base gate ds jobs programs s Programs Run who)as Before.
 unfold SourceSchedulerQueueActorState.caller in Before;rewrite At in Before;destruct Before as[Typed Phase].
 change(SourceSchedulerMutex.threads(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))who=SourceSchedulerMutex.Acquiring)in Phase.
 eexists;unfold SourceSchedulerMutex.acquire;rewrite Free,Phase;reflexivity.
Qed.
Theorem returned_free hash base gate ds jobs programs s who answer:
 (forall actor,SourceDeferredCallerLockGrammar.Typed SourceDeferredCallerLockGrammar.Free(programs actor))->
 SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs(SourceSchedulerQueueActorState.initial V hash base gate ds jobs programs)s->
 SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)->SourceSchedulerQueueActorMutexProtocol.ModePhase SourceDeferredCallerLockGrammar.Free(SourceSchedulerQueueActorMutexProtocol.phase V who(SourceSchedulerQueueActorState.shared V s)).
Proof.
 intros Programs Run At;pose proof(initialized hash base gate ds jobs programs s Programs Run who)as Before.
 unfold SourceSchedulerQueueActorState.caller in Before;rewrite At in Before;destruct Before as[mode[Typed Phase]].
 pose proof(SourceDeferredCallerLockGrammar.return_free mode answer Typed)as Free;subst mode;exact Phase.
Qed.
End Payload.
End SourceSchedulerQueueActorMutexExecution.
Print Assumptions SourceSchedulerQueueActorMutexExecution.initialized.
Print Assumptions SourceSchedulerQueueActorMutexExecution.request_available.
Print Assumptions SourceSchedulerQueueActorMutexExecution.acquire_available.
