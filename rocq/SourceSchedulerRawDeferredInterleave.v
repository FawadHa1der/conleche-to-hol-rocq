(** Scheduler publications, ready replies and local buffer consumption
    interleave with physical queue writes. Raw steps retain the transaction
    trace; outside a transaction they preserve the physical queue value. *)
From ConLeche Require Import SourceSchedulerRawDeferredState SourceSchedulerRoutedState
 SourceSchedulerReleaseRouting SourceSchedulerGlobalSteps SourceDependencyGraph
 SourceDeferredConcurrentRefs SourceDeferredConcurrentExecution SourceDeferredActiveTrace
 SourceDeferredInactiveFrame SourceDeferredCriticalStages SourceSchedulerDeferredLock.
Unset Implicit Arguments.
Module SourceSchedulerRawDeferredInterleave.
Section Payload.
Context(V:Type).
Definition route(s:SourceSchedulerRawDeferredState.State V)next:=SourceSchedulerRawDeferredState.mkState V next(SourceSchedulerRawDeferredState.raw V s)(SourceSchedulerRawDeferredState.transaction V s).
Definition raw(s:SourceSchedulerRawDeferredState.State V)next:=SourceSchedulerRawDeferredState.mkState V(SourceSchedulerRawDeferredState.routing V s)next(SourceSchedulerRawDeferredState.transaction V s).
Lemma routed hash base gate ds jobs s next:SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->SourceSchedulerRoutedState.Valid V hash base gate ds jobs next->
 SourceSchedulerRoutedState.tree V next=SourceSchedulerRoutedState.tree V(SourceSchedulerRawDeferredState.routing V s)->SourceSchedulerRoutedState.queued V next=SourceSchedulerRoutedState.queued V(SourceSchedulerRawDeferredState.routing V s)->SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs(route s next).
Proof.
 intros[Routed[Raw Related]]Next Tree Ledger;split;[exact Next|split;[exact Raw|]].
 unfold SourceSchedulerRawDeferredState.Related in *;cbn[route SourceSchedulerRawDeferredState.transaction SourceSchedulerRawDeferredState.raw SourceSchedulerRawDeferredState.routing];rewrite Tree,Ledger;exact Related.
Qed.
Theorem scheduler hash base gate ds jobs s event receipt out destination:SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->
 SourceSchedulerGlobalSteps.Step V(SourceDependencyGraph.run hash base gate ds jobs)(length ds)(SourceSchedulerRoutedState.scheduler V(SourceSchedulerRawDeferredState.routing V s))event receipt out->
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs(route s(SourceSchedulerRoutedState.advance V(SourceSchedulerRawDeferredState.routing V s)event receipt out destination)).
Proof.
 intros Before Step;eapply routed;[exact Before|eapply SourceSchedulerRoutedState.advanced;[exact(proj1 Before)|exact Step]|reflexivity|reflexivity].
Qed.
Theorem consumed hash base gate ds jobs s who:SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs(route s(SourceSchedulerReleaseRouting.consume V who(SourceSchedulerRawDeferredState.routing V s))).
Proof.
 intro Before;eapply routed;[exact Before|apply SourceSchedulerReleaseRouting.consumed;exact(proj1 Before)|reflexivity|reflexivity].
Qed.
Theorem inactive hash base gate ds jobs s next:SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->SourceSchedulerRawDeferredState.transaction V s=None->
 SourceDeferredConcurrentExecution.Step(SourceSchedulerRawDeferredState.raw V s)next->SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control next)=None->SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs(raw s next).
Proof.
 intros[Routed[Raw Related]]Idle Step Inactive;unfold SourceSchedulerRawDeferredState.Related in Related;rewrite Idle in Related;destruct Related as[Empty Aligned].
 split;[exact Routed|split;[eapply SourceDeferredConcurrentExecution.one;[exact Raw|exact Step]|]].
 unfold SourceSchedulerRawDeferredState.Related;cbn[raw SourceSchedulerRawDeferredState.transaction SourceSchedulerRawDeferredState.raw SourceSchedulerRawDeferredState.routing];rewrite Idle;split;[exact Inactive|].
 rewrite(SourceDeferredInactiveFrame.one(SourceSchedulerRawDeferredState.raw V s)next Step Empty Inactive);exact Aligned.
Qed.
Theorem active hash base gate ds jobs s next tx:SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->SourceSchedulerRawDeferredState.transaction V s=Some tx->
 SourceDeferredConcurrentExecution.Step(SourceSchedulerRawDeferredState.raw V s)next->SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control next)=Some(SourceSchedulerRawDeferredState.owner tx)->SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs(raw s next).
Proof.
 intros[Routed[Raw Related]]Busy Step Active;unfold SourceSchedulerRawDeferredState.Related in Related;rewrite Busy in Related;destruct Related as[Held[Trace Aligned]].
 split;[exact Routed|split;[eapply SourceDeferredConcurrentExecution.one;[exact Raw|exact Step]|]].
 unfold SourceSchedulerRawDeferredState.Related;cbn[raw SourceSchedulerRawDeferredState.transaction SourceSchedulerRawDeferredState.raw SourceSchedulerRawDeferredState.routing];rewrite Busy;split;[exact Active|split;[|exact Aligned]].
 eapply SourceDeferredActiveTrace.append;[exact Trace|eapply SourceDeferredActiveTrace.one;[exact Step|exact Held|exact Active]].
Qed.
End Payload.
End SourceSchedulerRawDeferredInterleave.
Print Assumptions SourceSchedulerRawDeferredInterleave.scheduler.
Print Assumptions SourceSchedulerRawDeferredInterleave.active.
