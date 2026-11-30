(** A shared queue execution with actual idle-worker mutex operations.
    Only active queue calls obey the queue lock grammar. Returned controls
    may hold, wait on or reacquire the mutex in another worker phase.
    This resource semantics permits interleaving; the complete worker
    program must additionally determine the placement of these operations. *)
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution
 SourceSchedulerQueueActorCallEntry SourceDeferredCallerProgram SourceDeferredCallerLockGrammar
 SourceSchedulerQueueActorMutexExecution SourceSchedulerQueueActorMutexProtocol
 SourceSchedulerQueueActorActiveProtocol SourceSchedulerQueueActorPhysicalHistory
 SourceSchedulerQueueActorTailProgress SourceSchedulerQueueActorTreeTicks
 SourceDeferredTreeModifyOnly SourceSchedulerMutexFinite SourceSchedulerDeferredLock SourceSchedulerMutex
 SourceSchedulerIdleMutexActions SourceSchedulerQueueActorIdleMutex
 SourceSchedulerRawDeferredState SourceDeferredConcurrentRefs.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorAmbientExecution.
Theorem mutex_step operation who before after:
 SourceSchedulerIdleMutexActions.run operation who before=Some after->SourceSchedulerMutex.Step before after.
Proof.
 destruct operation;intro Run.
 - eapply SourceSchedulerMutex.request;exact Run.
 - eapply SourceSchedulerMutex.lock;exact Run.
 - eapply SourceSchedulerMutex.release;exact Run.
 - eapply SourceSchedulerMutex.sleep;exact Run.
 - eapply SourceSchedulerMutex.notify_one;exact Run.
 - injection Run as Equal;subst after;apply SourceSchedulerMutex.notify_everyone.
Qed.
Section Payload.
Context(V:Type).
Inductive Step hash base gate ds jobs:SourceSchedulerQueueActorState.State V->SourceSchedulerQueueActorState.State V->Prop:=
 |primitive:forall s out,SourceSchedulerQueueActorExecution.Step V hash base gate ds jobs s out->Step hash base gate ds jobs s out
 |entry:forall s who answer call,SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)->
   SourceSchedulerQueueActorMutexProtocol.ModePhase SourceDeferredCallerLockGrammar.Free(SourceSchedulerQueueActorMutexProtocol.phase V who(SourceSchedulerQueueActorState.shared V s))->Step hash base gate ds jobs s(SourceSchedulerQueueActorCallEntry.enter V call who s)
 |idle:forall s who answer operation mutex,SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)->
   SourceSchedulerIdleMutexActions.Allowed operation(SourceSchedulerQueueActorExecution.raw V s)->
   SourceSchedulerIdleMutexActions.run operation who(SourceSchedulerDeferredLock.mutex(SourceSchedulerQueueActorTreeTicks.stage V s))=Some mutex->
   Step hash base gate ds jobs s(SourceSchedulerQueueActorIdleMutex.apply_mutex V s mutex).
Inductive Runs hash base gate ds jobs:SourceSchedulerQueueActorState.State V->SourceSchedulerQueueActorState.State V->Prop:=
 |done:forall s,Runs hash base gate ds jobs s s
 |more:forall s mid out,Step hash base gate ds jobs s mid->Runs hash base gate ds jobs mid out->Runs hash base gate ds jobs s out.
Theorem append hash base gate ds jobs s mid out:Runs hash base gate ds jobs s mid->Runs hash base gate ds jobs mid out->Runs hash base gate ds jobs s out.
Proof. intro Run;induction Run;intro Tail;[exact Tail|eapply more;[exact H|apply IHRun;exact Tail]]. Qed.
Theorem lift hash base gate ds jobs s out:SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs s out->Runs hash base gate ds jobs s out.
Proof. intro Run;induction Run;[constructor|eapply more;[apply primitive;exact H|exact IHRun]]. Qed.
Definition Valid hash base gate ds jobs s:=SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s /\ SourceSchedulerQueueActorState.Quiet V s /\ SourceSchedulerQueueActorActiveProtocol.Valid V s /\
 SourceDeferredTreeModifyOnly.Only(SourceSchedulerQueueActorExecution.raw V s) /\ SourceSchedulerMutexFinite.Good(SourceSchedulerDeferredLock.mutex(SourceSchedulerQueueActorTreeTicks.stage V s)).
Theorem one hash base gate ds jobs s out:Step hash base gate ds jobs s out->Valid hash base gate ds jobs s->Valid hash base gate ds jobs out.
Proof.
 intro Run;destruct Run as[s out Actual|s who answer call At Phase|s who answer operation mutex At Allowed Actual];intros[Good[Quiet[Protocol[Only Finite]]]].
 - destruct(SourceSchedulerQueueActorExecution.one V hash base gate ds jobs s out Actual Good Quiet)as[After[Ready Physical]].
   assert(Single:SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs s out)by(eapply SourceSchedulerQueueActorExecution.more;[exact Actual|constructor]).
   split;[exact After|split;[exact Ready|split;[eapply SourceSchedulerQueueActorActiveProtocol.one;[exact Actual|exact Protocol]|split]]].
   + exact(SourceSchedulerQueueActorPhysicalHistory.only V hash base gate ds jobs s out Single Good Quiet Only).
   + exact(SourceSchedulerQueueActorTailProgress.finite_history V hash base gate ds jobs s out Single Good Quiet Finite).
 - split;[apply SourceSchedulerQueueActorCallEntry.valid;exact Good|split;[eapply SourceSchedulerQueueActorCallEntry.quiet;[exact At|exact Quiet]|split;[apply SourceSchedulerQueueActorActiveProtocol.entry;assumption|split;assumption]]].
 - destruct(SourceSchedulerQueueActorIdleMutex.preserved V operation who s mutex answer hash base gate ds jobs Good Quiet At Allowed Actual)as[After Ready].
   split;[exact After|split;[exact Ready|split;[eapply SourceSchedulerQueueActorActiveProtocol.idle;[exact At|exact Actual|exact Protocol]|split;[exact Only|]]]].
   change(SourceSchedulerMutexFinite.Good mutex);eapply SourceSchedulerMutexFinite.one;[eapply mutex_step;exact Actual|exact Finite].
Qed.
Theorem history hash base gate ds jobs s out:Runs hash base gate ds jobs s out->Valid hash base gate ds jobs s->Valid hash base gate ds jobs out.
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply one;[exact H|exact Before]]. Qed.
Theorem initialized hash base gate ds jobs programs:
 (forall who,SourceDeferredCallerLockGrammar.Typed SourceDeferredCallerLockGrammar.Free(programs who))->Valid hash base gate ds jobs(SourceSchedulerQueueActorState.initial V hash base gate ds jobs programs).
Proof.
 intro Programs;split;[apply SourceSchedulerQueueActorState.initialized|split;[apply SourceSchedulerQueueActorState.initially_quiet|split]].
 - intros who Active;apply SourceSchedulerQueueActorMutexProtocol.initialized;exact(Programs who).
 - split;[eapply SourceSchedulerQueueActorPhysicalHistory.initially_only;constructor|eapply SourceSchedulerQueueActorPhysicalHistory.finite_mutex;constructor].
Qed.
Theorem reachable hash base gate ds jobs programs out:
 (forall who,SourceDeferredCallerLockGrammar.Typed SourceDeferredCallerLockGrammar.Free(programs who))->Runs hash base gate ds jobs(SourceSchedulerQueueActorState.initial V hash base gate ds jobs programs)out->Valid hash base gate ds jobs out.
Proof. intros Programs Run;eapply history;[exact Run|apply initialized;exact Programs]. Qed.
End Payload.
End SourceSchedulerQueueActorAmbientExecution.
Print Assumptions SourceSchedulerQueueActorAmbientExecution.reachable.
