(** Ready-routing and physical deferred references in one interleaved
    execution. Enqueue freshness is derived from the unique ready ledger.
    Routing destinations and source caller-PC restrictions remain a later
    projection; the ghost queue calls do not add runtime reference calls. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerRawDeferredState SourceSchedulerRawDeferredEntry
 SourceSchedulerRawDeferredInterleave SourceSchedulerRawDeferredFinish SourceSchedulerRoutedState
 SourceSchedulerRoutedQueue SourceSchedulerReleaseRouting SourceSchedulerGlobalSteps SourceDependencyGraph
 SourceDeferredRawFrames SourceDeferredConcurrentRefs SourceDeferredConcurrentExecution
 SourceDeferredTransactionRouting SourceDeferredTransactionView SourceSchedulerDeferredLock SourceSchedulerMutex.
Unset Implicit Arguments.
Module SourceSchedulerRawDeferredExecution.
Section Payload.
Context(V:Type).
Inductive Step hash base gate ds jobs:SourceSchedulerRawDeferredState.State V->SourceSchedulerRawDeferredState.State V->Prop:=
 |scheduler:forall s event receipt out destination,
   SourceSchedulerGlobalSteps.Step V(SourceDependencyGraph.run hash base gate ds jobs)(length ds)(SourceSchedulerRoutedState.scheduler V(SourceSchedulerRawDeferredState.routing V s))event receipt out->
   Step hash base gate ds jobs s(SourceSchedulerRawDeferredInterleave.route V s(SourceSchedulerRoutedState.advance V(SourceSchedulerRawDeferredState.routing V s)event receipt out destination))
 |consume:forall s who,Step hash base gate ds jobs s(SourceSchedulerRawDeferredInterleave.route V s(SourceSchedulerReleaseRouting.consume V who(SourceSchedulerRawDeferredState.routing V s)))
 |enqueue:forall s who kept records out,SourceSchedulerRawDeferredState.transaction V s=None->SourceSchedulerMutex.owner(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)))=Some who->
   SourceSchedulerRoutedState.buffers V(SourceSchedulerRawDeferredState.routing V s)who=kept++records->SourceSchedulerRawDeferredEntry.enqueue V who kept records s=Some out->Step hash base gate ds jobs s out
 |pop:forall s who out,SourceSchedulerRawDeferredState.transaction V s=None->SourceSchedulerMutex.owner(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)))=Some who->SourceSchedulerRawDeferredEntry.pop V who s=Some out->Step hash base gate ds jobs s out
 |body:forall s next,SourceDeferredRawFrames.Body(SourceSchedulerRawDeferredState.raw V s)next->Step hash base gate ds jobs s(SourceSchedulerRawDeferredInterleave.raw V s next)
 |finish:forall s who tx out,SourceSchedulerRawDeferredState.transaction V s=Some tx->SourceSchedulerRawDeferredFinish.finish V who s=Some out->Step hash base gate ds jobs s out.
Theorem one hash base gate ds jobs s out:SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->Step hash base gate ds jobs s out->SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out.
Proof.
 intros Before Run;destruct Run as[s event receipt out destination One|s who|s who kept records out Idle Own Layout Call|s who out Idle Own Call|s next[One Frame]|s who tx out Busy Call].
 - eapply SourceSchedulerRawDeferredInterleave.scheduler;[exact Before|exact One].
 - apply SourceSchedulerRawDeferredInterleave.consumed;exact Before.
 - destruct(SourceSchedulerRawDeferredEntry.enqueued V hash base gate ds jobs s who kept records Before Idle Own Layout)as[next[Actual Valid]].
   rewrite Call in Actual;injection Actual as Equal;subst next;exact Valid.
 - destruct(SourceSchedulerRawDeferredEntry.popped V hash base gate ds jobs s who Before Idle Own)as[next[Actual Valid]].
   rewrite Call in Actual;injection Actual as Equal;subst next;exact Valid.
 - destruct(SourceSchedulerRawDeferredState.transaction V s)as[tx|]eqn:Busy.
   + eapply SourceSchedulerRawDeferredInterleave.active;[exact Before|exact Busy|exact One|].
     rewrite Frame;pose proof(proj2(proj2 Before))as Related;unfold SourceSchedulerRawDeferredState.Related in Related;rewrite Busy in Related;exact(proj1 Related).
   + eapply SourceSchedulerRawDeferredInterleave.inactive;[exact Before|exact Busy|exact One|].
     rewrite Frame;pose proof(proj2(proj2 Before))as Related;unfold SourceSchedulerRawDeferredState.Related in Related;rewrite Busy in Related;exact(proj1 Related).
 - unfold SourceSchedulerRawDeferredFinish.finish in Call;destruct(SourceSchedulerDeferredLock.finish who(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)))as[final|]eqn:Finish;[|discriminate].
   destruct(SourceSchedulerRawDeferredFinish.finished V hash base gate ds jobs s who final tx Before Busy Finish)as[next[Actual[Valid Rest]]].
   unfold SourceSchedulerRawDeferredFinish.finish in Actual;rewrite Finish in Actual;rewrite Call in Actual;injection Actual as Equal;subst next;exact Valid.
Qed.
Inductive Runs hash base gate ds jobs:SourceSchedulerRawDeferredState.State V->SourceSchedulerRawDeferredState.State V->Prop:=
 |done:forall s,Runs hash base gate ds jobs s s
 |more:forall s mid out,Step hash base gate ds jobs s mid->Runs hash base gate ds jobs mid out->Runs hash base gate ds jobs s out.
Theorem preserved hash base gate ds jobs s out:Runs hash base gate ds jobs s out->SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out.
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply one;[exact Before|exact H]]. Qed.
Theorem initialized hash base gate ds jobs out:Runs hash base gate ds jobs(SourceSchedulerRawDeferredState.initial V hash base gate ds jobs)out->SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out.
Proof. intro Run;eapply preserved;[exact Run|apply SourceSchedulerRawDeferredState.initialized]. Qed.
Theorem unique_enqueues hash base gate ds jobs out:Runs hash base gate ds jobs(SourceSchedulerRawDeferredState.initial V hash base gate ds jobs)out->NoDup(SourceSchedulerRoutedState.queued V(SourceSchedulerRawDeferredState.routing V out)).
Proof. intro Run;eapply SourceSchedulerRoutedQueue.enqueue_unique;exact(proj1(initialized hash base gate ds jobs out Run)). Qed.
End Payload.
End SourceSchedulerRawDeferredExecution.
Print Assumptions SourceSchedulerRawDeferredExecution.initialized.
Print Assumptions SourceSchedulerRawDeferredExecution.unique_enqueues.
