(** Repeated literal source calls share one physical scheduler and one
    private continuation per actor. Call entry follows a real return and
    is a shared-state stutter; primitive operations remain the checked
    simultaneous actor steps. All call resource invariants are inherited. *)
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution
 SourceSchedulerQueueActorCallEntry SourceDeferredCallerProgram SourceDeferredCallerLockGrammar
 SourceSchedulerQueueActorMutexExecution SourceSchedulerQueueActorPhysicalHistory
 SourceSchedulerQueueActorTailProgress SourceSchedulerQueueActorTreeTicks
 SourceDeferredTreeModifyOnly SourceSchedulerMutexFinite SourceSchedulerDeferredLock.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorRepeatedExecution.
Section Payload.
Context(V:Type).
Inductive Step hash base gate ds jobs:SourceSchedulerQueueActorState.State V->SourceSchedulerQueueActorState.State V->Prop:=
 |primitive:forall s out,SourceSchedulerQueueActorExecution.Step V hash base gate ds jobs s out->Step hash base gate ds jobs s out
 |entry:forall s who answer call,SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)->Step hash base gate ds jobs s(SourceSchedulerQueueActorCallEntry.enter V call who s).
Inductive Runs hash base gate ds jobs:SourceSchedulerQueueActorState.State V->SourceSchedulerQueueActorState.State V->Prop:=
 |done:forall s,Runs hash base gate ds jobs s s
 |more:forall s mid out,Step hash base gate ds jobs s mid->Runs hash base gate ds jobs mid out->Runs hash base gate ds jobs s out.
Lemma append hash base gate ds jobs s mid out:Runs hash base gate ds jobs s mid->Runs hash base gate ds jobs mid out->Runs hash base gate ds jobs s out.
Proof. intro Run;induction Run;intro Tail;[exact Tail|eapply more;[exact H|apply IHRun;exact Tail]]. Qed.
Theorem lift hash base gate ds jobs s out:SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs s out->Runs hash base gate ds jobs s out.
Proof. intro Run;induction Run;[constructor|eapply more;[apply primitive;exact H|exact IHRun]]. Qed.
Definition Valid hash base gate ds jobs s:=SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s /\ SourceSchedulerQueueActorState.Quiet V s /\ SourceSchedulerQueueActorMutexExecution.Valid V s /\
 SourceDeferredTreeModifyOnly.Only(SourceSchedulerQueueActorExecution.raw V s) /\ SourceSchedulerMutexFinite.Good(SourceSchedulerDeferredLock.mutex(SourceSchedulerQueueActorTreeTicks.stage V s)).
Theorem one hash base gate ds jobs s out:Step hash base gate ds jobs s out->Valid hash base gate ds jobs s->Valid hash base gate ds jobs out.
Proof.
 intro Run;destruct Run as[s out Actual|s who answer call At];intros[Good[Quiet[Protocol[Only Finite]]]].
 - destruct(SourceSchedulerQueueActorExecution.one V hash base gate ds jobs s out Actual Good Quiet)as[After[Ready Physical]].
   assert(Single:SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs s out)by(eapply SourceSchedulerQueueActorExecution.more;[exact Actual|constructor]).
   split;[exact After|split;[exact Ready|split;[eapply SourceSchedulerQueueActorMutexExecution.one;[exact Actual|exact Protocol]|split]]].
   + exact(SourceSchedulerQueueActorPhysicalHistory.only V hash base gate ds jobs s out Single Good Quiet Only).
   + exact(SourceSchedulerQueueActorTailProgress.finite_history V hash base gate ds jobs s out Single Good Quiet Finite).
 - split;[apply SourceSchedulerQueueActorCallEntry.valid;exact Good|split;[eapply SourceSchedulerQueueActorCallEntry.quiet;[exact At|exact Quiet]|split;[eapply SourceSchedulerQueueActorCallEntry.protocol;[exact At|exact Protocol]|split;assumption]]].
Qed.
Theorem history hash base gate ds jobs s out:Runs hash base gate ds jobs s out->Valid hash base gate ds jobs s->Valid hash base gate ds jobs out.
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply one;[exact H|exact Before]]. Qed.
Theorem initialized hash base gate ds jobs programs:
 (forall who,SourceDeferredCallerLockGrammar.Typed SourceDeferredCallerLockGrammar.Free(programs who))->Valid hash base gate ds jobs(SourceSchedulerQueueActorState.initial V hash base gate ds jobs programs).
Proof.
 intro Programs;split;[apply SourceSchedulerQueueActorState.initialized|split;[apply SourceSchedulerQueueActorState.initially_quiet|split]].
 - eapply SourceSchedulerQueueActorMutexExecution.initialized;[exact Programs|constructor].
 - split;[eapply SourceSchedulerQueueActorPhysicalHistory.initially_only;constructor|eapply SourceSchedulerQueueActorPhysicalHistory.finite_mutex;constructor].
Qed.
Theorem reachable hash base gate ds jobs programs out:
 (forall who,SourceDeferredCallerLockGrammar.Typed SourceDeferredCallerLockGrammar.Free(programs who))->
 Runs hash base gate ds jobs(SourceSchedulerQueueActorState.initial V hash base gate ds jobs programs)out->Valid hash base gate ds jobs out.
Proof. intros Programs Run;eapply history;[exact Run|apply initialized;exact Programs]. Qed.
End Payload.
End SourceSchedulerQueueActorRepeatedExecution.
Print Assumptions SourceSchedulerQueueActorRepeatedExecution.reachable.
