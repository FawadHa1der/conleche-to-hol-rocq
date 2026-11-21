(** The ready-routing invariant discharges the freshness obligation at
    entry to the separately stepped deferred critical section. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerRoutedState SourceSchedulerRoutedQueue
 SourceSchedulerBufferTransfer SourceDeferredQueueOwnership SourceDeferredCriticalStages
 SourceDeferredTreeBatch SourceDeferredRefCalls SourceTreeCore.
Unset Implicit Arguments.
Module SourceDeferredCriticalRouting.
Theorem enqueue_entry(V:Type)hash base gate ds jobs s owner kept records:
 SourceSchedulerRoutedState.Valid V hash base gate ds jobs s->
 SourceSchedulerRoutedState.buffers V s owner=kept++records->
 SourceDeferredCriticalStages.Valid(SourceDeferredCriticalStages.enqueue records(SourceSchedulerRoutedState.tree V s)) /\
 SourceDeferredRefCalls.Ready(SourceSchedulerRoutedState.tree V s)
  (SourceTreeCore.size(SourceSchedulerRoutedState.tree V s))(SourceSchedulerRoutedState.refs V s).
Proof.
 intros Before Layout;pose proof(proj2 Before)as[Buffers[Queue TreeIncluded]].
 destruct(SourceSchedulerBufferTransfer.moved _ _ _ owner kept records Buffers Layout)as[Moved Unique].
 destruct(SourceDeferredQueueOwnership.separate records(SourceSchedulerRoutedState.queued V s)Unique)as[Distinct Apart].
 split;[apply SourceDeferredCriticalStages.enqueue_initial;[exact(proj1 Queue)|split;[exact Distinct|]]|].
 - intros key Member InTree;apply(Apart key Member);apply TreeIncluded;exact InTree.
 - eapply SourceSchedulerRoutedQueue.size_agreement;exact Before.
Qed.
Theorem pop_entry(V:Type)hash base gate ds jobs s:
 SourceSchedulerRoutedState.Valid V hash base gate ds jobs s->
 SourceDeferredCriticalStages.Valid(SourceDeferredCriticalStages.pop(SourceSchedulerRoutedState.tree V s)).
Proof. intro Before;apply SourceDeferredCriticalStages.pop_initial;exact(proj1(proj1(proj2(proj2 Before)))). Qed.
End SourceDeferredCriticalRouting.
Print Assumptions SourceDeferredCriticalRouting.enqueue_entry.
