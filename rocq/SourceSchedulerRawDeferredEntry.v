(** Ready ownership supplies the raw enqueue precondition. The ghost
    ownership transfer is total and reserves the batch at entry; actual
    reference calls remain unfinished and are stepped separately. Pop
    similarly reserves its exact result, without returning to its caller. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerRawDeferredState SourceSchedulerRoutedState
 SourceSchedulerRoutedQueue SourceDeferredTransactionRouting SourceDeferredTransactionView
 SourceDeferredConcurrentRefs SourceDeferredCriticalStages SourceSchedulerDeferredLock
 SourceSchedulerMutex SourceDeferredTreeValues SourceDeferredTreeBatch.
Unset Implicit Arguments.
Module SourceSchedulerRawDeferredEntry.
Section Payload.
Context(V:Type).
Definition enqueue who kept records(s:SourceSchedulerRawDeferredState.State V):=match SourceDeferredTransactionRouting.enqueue V who who kept records(SourceSchedulerRawDeferredState.routing V s)with
 |None=>None|Some next=>Some(SourceSchedulerRawDeferredState.mkState V next(SourceDeferredTransactionView.begin(SourceDeferredTransactionView.Enqueue records)who(SourceSchedulerRawDeferredState.raw V s))
  (Some(SourceSchedulerRawDeferredState.mkTransaction who(SourceDeferredTransactionView.Enqueue records)(SourceSchedulerRoutedState.tree V(SourceSchedulerRawDeferredState.routing V s)))))end.
Definition pop who(s:SourceSchedulerRawDeferredState.State V):=match SourceSchedulerRoutedQueue.pop V who(SourceSchedulerRawDeferredState.routing V s)with
 |None=>None|Some(next,_)=>Some(SourceSchedulerRawDeferredState.mkState V next(SourceDeferredTransactionView.begin SourceDeferredTransactionView.Pop who(SourceSchedulerRawDeferredState.raw V s))
  (Some(SourceSchedulerRawDeferredState.mkTransaction who SourceDeferredTransactionView.Pop(SourceSchedulerRoutedState.tree V(SourceSchedulerRawDeferredState.routing V s)))))end.
Theorem enqueued hash base gate ds jobs s who kept records:SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->SourceSchedulerRawDeferredState.transaction V s=None->
 SourceSchedulerMutex.owner(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)))=Some who->SourceSchedulerRoutedState.buffers V(SourceSchedulerRawDeferredState.routing V s)who=kept++records->exists out,
 enqueue who kept records s=Some out /\ SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out.
Proof.
 intros[Routed[Raw Related]]Idle Own Layout;unfold SourceSchedulerRawDeferredState.Related in Related;rewrite Idle in Related;destruct Related as[Inactive Aligned].
 assert(Freshness:SourceDeferredTransactionView.Fresh(SourceDeferredTransactionView.Enqueue records)(SourceDeferredCriticalStages.tree(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s))))).
 {change(SourceDeferredTreeBatch.Fresh records(SourceDeferredCriticalStages.tree(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)))));rewrite<-Aligned;eapply SourceDeferredTransactionRouting.fresh;[exact Routed|exact Layout]. }
 destruct(SourceDeferredTransactionView.begun(SourceDeferredTransactionView.Enqueue records)who(SourceSchedulerRawDeferredState.raw V s)Raw Inactive Own Freshness)as[Started[Queue Active]].
 destruct(SourceDeferredTransactionRouting.enqueued V hash base gate ds jobs who who kept records(SourceSchedulerRawDeferredState.routing V s)Routed Layout)as[next[Call[Next[Tree Ledger]]]].
 unfold enqueue;rewrite Call;eexists;split;[reflexivity|split;[exact Next|split;[exact Started|]]].
 unfold SourceSchedulerRawDeferredState.Related;cbn[SourceSchedulerRawDeferredState.transaction SourceSchedulerRawDeferredState.raw SourceSchedulerRawDeferredState.routing SourceSchedulerRawDeferredState.owner SourceSchedulerRawDeferredState.action SourceSchedulerRawDeferredState.prior];split;[exact Active|split].
 - rewrite Queue,<-Aligned;constructor.
 - split;[rewrite SourceDeferredTransactionView.result_tree;exact Tree|].
   rewrite Ledger;intros key Member;apply in_or_app;right;apply(proj2(proj2(proj2 Routed)));exact Member.
Qed.
Theorem popped hash base gate ds jobs s who:SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->SourceSchedulerRawDeferredState.transaction V s=None->
 SourceSchedulerMutex.owner(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)))=Some who->exists out,pop who s=Some out /\ SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out.
Proof.
 intros[Routed[Raw Related]]Idle Own;unfold SourceSchedulerRawDeferredState.Related in Related;rewrite Idle in Related;destruct Related as[Inactive Aligned].
 destruct(SourceDeferredTransactionView.begun SourceDeferredTransactionView.Pop who(SourceSchedulerRawDeferredState.raw V s)Raw Inactive Own I)as[Started[Queue Active]].
 destruct(SourceSchedulerRoutedQueue.popped V hash base gate ds jobs who(SourceSchedulerRawDeferredState.routing V s)Routed)as[next[Call[Next[Ledger Origin]]]].
 unfold pop;rewrite Call;eexists;split;[reflexivity|split;[exact Next|split;[exact Started|]]].
 unfold SourceSchedulerRawDeferredState.Related;cbn[SourceSchedulerRawDeferredState.transaction SourceSchedulerRawDeferredState.raw SourceSchedulerRawDeferredState.routing SourceSchedulerRawDeferredState.owner SourceSchedulerRawDeferredState.action SourceSchedulerRawDeferredState.prior];split;[exact Active|split].
 - rewrite Queue,<-Aligned;constructor.
 - split;[rewrite SourceDeferredTransactionView.result_tree;eapply SourceDeferredTransactionRouting.popped_tree;exact Call|].
   rewrite Ledger;exact(proj2(proj2(proj2 Routed))).
Qed.
End Payload.
End SourceSchedulerRawDeferredEntry.
Print Assumptions SourceSchedulerRawDeferredEntry.enqueued.
Print Assumptions SourceSchedulerRawDeferredEntry.popped.
