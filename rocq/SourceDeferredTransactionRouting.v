(** Ready-buffer ownership discharges the actual raw enqueue entry
    condition. Exact raw transaction results agree with the total ghost
    queue calls used by the routing proof. No independent enqueue-freshness
    or quiescent-reader premise is added to these entry/exit bridges. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerRoutedState SourceSchedulerRoutedQueue SourceSchedulerReadyBuffers SourceSchedulerReadyRecords
 SourceSchedulerBufferQueue SourceDeferredCriticalRouting SourceDeferredTransactionView SourceDeferredActiveTrace
 SourceDeferredConcurrentRefs SourceDeferredCriticalStages SourceSchedulerDeferredLock SourceSchedulerMutex
 SourceDeferredRefCalls SourceDeferredTreeBatch SourceDeferredTreeValues SourceDeferredCriticalResults.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDeferredTransactionRouting.
Section Payload.
Context(V:Type).
Definition Aligned(s:SourceSchedulerRoutedState.State V)(raw:SourceDeferredConcurrentRefs.State):=SourceSchedulerRoutedState.tree V s=SourceDeferredCriticalStages.tree(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control raw)).
Definition enqueue caller owner kept records(s:SourceSchedulerRoutedState.State V):=match SourceDeferredRefCalls.enqueue caller records(SourceSchedulerRoutedState.refs V s)with
 |None=>None|Some out=>Some(SourceSchedulerRoutedState.queue_update V s(records++SourceSchedulerRoutedState.queued V s)(SourceSchedulerReadyBuffers.set(SourceSchedulerRoutedState.buffers V s)owner kept)
  (SourceDeferredTreeBatch.run records(SourceSchedulerRoutedState.tree V s))out)end.
Theorem fresh hash base gate ds jobs s owner kept records:SourceSchedulerRoutedState.Valid V hash base gate ds jobs s->SourceSchedulerRoutedState.buffers V s owner=kept++records->
 SourceDeferredTreeBatch.Fresh records(SourceSchedulerRoutedState.tree V s).
Proof.
 intros Before Layout;pose proof(SourceDeferredCriticalRouting.enqueue_entry V hash base gate ds jobs s owner kept records Before Layout)as[Valid Ready].
 exact(proj2(proj2 Valid)).
Qed.
Theorem enqueued hash base gate ds jobs caller owner kept records s:SourceSchedulerRoutedState.Valid V hash base gate ds jobs s->SourceSchedulerRoutedState.buffers V s owner=kept++records->exists out,
 enqueue caller owner kept records s=Some out /\ SourceSchedulerRoutedState.Valid V hash base gate ds jobs out /\
 SourceSchedulerRoutedState.tree V out=SourceDeferredTreeBatch.run records(SourceSchedulerRoutedState.tree V s) /\ SourceSchedulerRoutedState.queued V out=records++SourceSchedulerRoutedState.queued V s.
Proof.
 intros Before Layout;destruct(SourceSchedulerBufferQueue.enqueue caller owner _ _ _ _ _ kept records(proj2 Before)Layout)as[next[Call Queue]].
 unfold enqueue;rewrite Call;eexists;split;[reflexivity|split;[eapply SourceSchedulerRoutedState.queue_updated;[exact Before|exact Queue]|split;reflexivity]].
Qed.
Theorem enqueue_completed hash base gate ds jobs caller owner kept records s raw out final:
 SourceSchedulerRoutedState.Valid V hash base gate ds jobs s->SourceDeferredConcurrentRefs.Valid raw->Aligned s raw->SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control raw)=None->
 SourceSchedulerMutex.owner(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control raw))=Some owner->SourceSchedulerRoutedState.buffers V s owner=kept++records->
 SourceDeferredActiveTrace.Inside owner(SourceDeferredTransactionView.begin(SourceDeferredTransactionView.Enqueue records)owner raw)out->SourceSchedulerDeferredLock.finish caller(SourceDeferredConcurrentRefs.control out)=Some final->exists next,
 enqueue caller owner kept records s=Some next /\ SourceSchedulerRoutedState.Valid V hash base gate ds jobs next /\
 SourceDeferredConcurrentRefs.Valid(SourceDeferredConcurrentRefs.mkState final(SourceDeferredConcurrentRefs.tree_ref out)(SourceDeferredConcurrentRefs.count_ref out)) /\ Aligned next(SourceDeferredConcurrentRefs.mkState final(SourceDeferredConcurrentRefs.tree_ref out)(SourceDeferredConcurrentRefs.count_ref out)) /\
 NoDup(SourceSchedulerRoutedState.queued V next).
Proof.
 intros Routed Raw Match Empty Own Layout Run Finish.
 assert(Freshness:SourceDeferredTransactionView.Fresh(SourceDeferredTransactionView.Enqueue records)(SourceDeferredCriticalStages.tree(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control raw)))).
 {change(SourceDeferredTreeBatch.Fresh records(SourceDeferredCriticalStages.tree(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control raw))));rewrite<-Match;eapply fresh;[exact Routed|exact Layout]. }
 destruct(SourceDeferredTransactionView.finished(SourceDeferredTransactionView.Enqueue records)owner caller raw out final Raw Empty Own Freshness Run Finish)as[Valid Queue].
 destruct(enqueued hash base gate ds jobs caller owner kept records s Routed Layout)as[next[Call[Next[Tree Ledger]]]].
 exists next;split;[exact Call|split;[exact Next|split;[exact Valid|split]]].
 - unfold Aligned;cbn[SourceDeferredConcurrentRefs.control];rewrite Tree,Queue,SourceDeferredTransactionView.result_tree,Match;reflexivity.
 - eapply SourceSchedulerRoutedQueue.enqueue_unique;exact Next.
Qed.
Lemma popped_tree caller s out reply:SourceSchedulerRoutedQueue.pop V caller s=Some(out,reply)->SourceSchedulerRoutedState.tree V out=snd(SourceDeferredTreeValues.pop(SourceSchedulerRoutedState.tree V s)).
Proof.
 unfold SourceSchedulerRoutedQueue.pop;destruct(SourceDeferredRefCalls.pop caller(SourceSchedulerRoutedState.refs V s))as[[refs answer]|];[|discriminate].
 intro Run;injection Run as Out Reply;subst out reply;reflexivity.
Qed.
Theorem pop_completed hash base gate ds jobs caller owner s raw out final:
 SourceSchedulerRoutedState.Valid V hash base gate ds jobs s->SourceDeferredConcurrentRefs.Valid raw->Aligned s raw->SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control raw)=None->
 SourceSchedulerMutex.owner(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control raw))=Some owner->
 SourceDeferredActiveTrace.Inside owner(SourceDeferredTransactionView.begin SourceDeferredTransactionView.Pop owner raw)out->SourceSchedulerDeferredLock.finish caller(SourceDeferredConcurrentRefs.control out)=Some final->exists next,
 SourceSchedulerRoutedQueue.pop V caller s=Some(next,fst(SourceDeferredTreeValues.pop(SourceSchedulerRoutedState.tree V s))) /\ SourceSchedulerRoutedState.Valid V hash base gate ds jobs next /\
 SourceDeferredConcurrentRefs.Valid(SourceDeferredConcurrentRefs.mkState final(SourceDeferredConcurrentRefs.tree_ref out)(SourceDeferredConcurrentRefs.count_ref out)) /\ Aligned next(SourceDeferredConcurrentRefs.mkState final(SourceDeferredConcurrentRefs.tree_ref out)(SourceDeferredConcurrentRefs.count_ref out)) /\
 SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue final)=SourceDeferredCriticalStages.Finished(fst(SourceDeferredTreeValues.pop(SourceSchedulerRoutedState.tree V s))).
Proof.
 intros Routed Raw Match Empty Own Run Finish.
 destruct(SourceDeferredTransactionView.finished SourceDeferredTransactionView.Pop owner caller raw out final Raw Empty Own I Run Finish)as[Valid Queue].
 destruct(SourceSchedulerRoutedQueue.popped V hash base gate ds jobs caller s Routed)as[next[Call[Next[Ledger Origin]]]].
 exists next;split;[exact Call|split;[exact Next|split;[exact Valid|split]]].
 - unfold Aligned;cbn[SourceDeferredConcurrentRefs.control];rewrite(popped_tree caller s next _ Call),Queue,SourceDeferredTransactionView.result_tree,Match;reflexivity.
 - rewrite Queue;unfold SourceDeferredTransactionView.result,SourceDeferredCriticalResults.pop_result;rewrite<-Match;destruct(SourceDeferredTreeValues.pop(SourceSchedulerRoutedState.tree V s));reflexivity.
Qed.
End Payload.
End SourceDeferredTransactionRouting.
Print Assumptions SourceDeferredTransactionRouting.enqueue_completed.
Print Assumptions SourceDeferredTransactionRouting.pop_completed.
