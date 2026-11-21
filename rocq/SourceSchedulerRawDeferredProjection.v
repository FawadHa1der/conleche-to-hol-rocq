(** Erasing ready-routing ownership instrumentation leaves the actual
    raw reference and mutex execution. The quiescent ghost reference
    calls used for ownership are not inserted into this physical trace. *)
From ConLeche Require Import SourceSchedulerRawDeferredExecution SourceSchedulerRawDeferredState
 SourceSchedulerRawDeferredEntry SourceSchedulerRawDeferredInterleave SourceSchedulerRawDeferredFinish
 SourceSchedulerRoutedState SourceSchedulerRoutedQueue SourceDeferredTransactionRouting SourceDeferredTransactionView
 SourceDeferredConcurrentRefs SourceDeferredConcurrentExecution SourceSchedulerDeferredLock
 SourceDeferredCriticalStages SourceDeferredTreeBatch.
Unset Implicit Arguments.
Module SourceSchedulerRawDeferredProjection.
Lemma append s mid out:SourceDeferredConcurrentExecution.Runs s mid->SourceDeferredConcurrentExecution.Runs mid out->SourceDeferredConcurrentExecution.Runs s out.
Proof. intro Run;induction Run;intro Tail;[exact Tail|eapply SourceDeferredConcurrentExecution.more;[exact H|apply IHRun;exact Tail]]. Qed.
Section Payload.
Context(V:Type).
Theorem one hash base gate ds jobs s out:SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->SourceSchedulerRawDeferredExecution.Step V hash base gate ds jobs s out->SourceDeferredConcurrentExecution.Runs(SourceSchedulerRawDeferredState.raw V s)(SourceSchedulerRawDeferredState.raw V out).
Proof.
 intros Before Run;destruct Run as[s event receipt out destination One|s who|s who kept records out Idle Own Layout Call|s who out Idle Own Call|s next[One Frame]|s who tx out Busy Call].
 - constructor.
 - constructor.
 - pose proof(proj2(proj2 Before))as Related;unfold SourceSchedulerRawDeferredState.Related in Related;rewrite Idle in Related;destruct Related as[Inactive Aligned].
   assert(Fresh:SourceDeferredTreeBatch.Fresh records(SourceDeferredCriticalStages.tree(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s))))).
   {rewrite<-Aligned;eapply SourceDeferredTransactionRouting.fresh;[exact(proj1 Before)|exact Layout]. }
   unfold SourceSchedulerRawDeferredEntry.enqueue in Call;destruct(SourceDeferredTransactionRouting.enqueue V who who kept records(SourceSchedulerRawDeferredState.routing V s));[|discriminate].
   injection Call as Out;subst out;cbn[SourceSchedulerRawDeferredState.raw];eapply SourceDeferredConcurrentExecution.more;[eapply SourceDeferredConcurrentExecution.enqueue;[exact Inactive|exact Own|exact Fresh]|constructor].
 - pose proof(proj2(proj2 Before))as Related;unfold SourceSchedulerRawDeferredState.Related in Related;rewrite Idle in Related;destruct Related as[Inactive Aligned].
   unfold SourceSchedulerRawDeferredEntry.pop in Call;destruct(SourceSchedulerRoutedQueue.pop V who(SourceSchedulerRawDeferredState.routing V s))as[[next answer]|];[|discriminate].
   injection Call as Out;subst out;cbn[SourceSchedulerRawDeferredState.raw];eapply SourceDeferredConcurrentExecution.more;[eapply SourceDeferredConcurrentExecution.pop;[exact Inactive|exact Own]|constructor].
 - eapply SourceDeferredConcurrentExecution.more;[exact One|constructor].
 - unfold SourceSchedulerRawDeferredFinish.finish in Call;destruct(SourceSchedulerDeferredLock.finish who(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)))as[final|]eqn:Finish;[|discriminate].
   injection Call as Out;subst out;cbn[SourceSchedulerRawDeferredState.raw];eapply SourceDeferredConcurrentExecution.more;[eapply SourceDeferredConcurrentExecution.finish;exact Finish|constructor].
Qed.
Theorem history hash base gate ds jobs s out:SourceSchedulerRawDeferredExecution.Runs V hash base gate ds jobs s out->SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->SourceDeferredConcurrentExecution.Runs(SourceSchedulerRawDeferredState.raw V s)(SourceSchedulerRawDeferredState.raw V out).
Proof.
 intro Run;induction Run;intro Before;[constructor|].
 eapply append;[eapply one;[exact Before|exact H]|apply IHRun;eapply SourceSchedulerRawDeferredExecution.one;[exact Before|exact H]].
Qed.
End Payload.
End SourceSchedulerRawDeferredProjection.
Print Assumptions SourceSchedulerRawDeferredProjection.history.
