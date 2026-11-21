(** popDeferred consumes the actual tree/count reference calls while
    preserving the global ready-origin and historical enqueue ownership. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerRoutedState SourceSchedulerBufferQueue SourceSchedulerReadyRecords
 SourceDeferredRefCalls SourceDeferredTreeValues SourceDeferredQueue SourceDeferredQueueOwnership SourceTreeCore.
Unset Implicit Arguments.
Module SourceSchedulerRoutedQueue.
Section Payload.
Context(V:Type).
Definition pop caller(s:SourceSchedulerRoutedState.State V):=match SourceDeferredRefCalls.pop caller(SourceSchedulerRoutedState.refs V s)with
 |None=>None|Some(after,answer)=>Some(SourceSchedulerRoutedState.queue_update V s(SourceSchedulerRoutedState.queued V s)(SourceSchedulerRoutedState.buffers V s)
   (snd(SourceDeferredTreeValues.pop(SourceSchedulerRoutedState.tree V s)))after,answer)end.
Theorem popped hash base gate ds jobs caller s:SourceSchedulerRoutedState.Valid V hash base gate ds jobs s->exists out,
 pop caller s=Some(out,fst(SourceDeferredTreeValues.pop(SourceSchedulerRoutedState.tree V s))) /\ SourceSchedulerRoutedState.Valid V hash base gate ds jobs out /\
 SourceSchedulerRoutedState.queued V out=SourceSchedulerRoutedState.queued V s /\ match fst(SourceDeferredTreeValues.pop(SourceSchedulerRoutedState.tree V s))with
 |None=>True|Some key=>In key(SourceSchedulerReadyRecords.ready(SourceSchedulerRoutedState.receipts V s))end.
Proof.
 intro Before;destruct(SourceSchedulerBufferQueue.pop caller _ _ _ _ _(proj2 Before))as[after[Run[Valid Origin]]].
 unfold pop;rewrite Run;eexists;split;[reflexivity|split;[eapply SourceSchedulerRoutedState.queue_updated;[exact Before|exact Valid]|split;[reflexivity|exact Origin]]].
Qed.
Theorem size_agreement hash base gate ds jobs s:SourceSchedulerRoutedState.Valid V hash base gate ds jobs s->
 SourceDeferredRefCalls.Ready(SourceSchedulerRoutedState.tree V s)(SourceTreeCore.size(SourceSchedulerRoutedState.tree V s))(SourceSchedulerRoutedState.refs V s).
Proof. intro Before;exact(proj2(proj1(proj2(proj2 Before)))). Qed.
Theorem enqueue_unique hash base gate ds jobs s:SourceSchedulerRoutedState.Valid V hash base gate ds jobs s->NoDup(SourceSchedulerRoutedState.queued V s).
Proof. intro Before;exact(proj1(proj2(proj1(proj2 Before)))) . Qed.
End Payload.
End SourceSchedulerRoutedQueue.
Print Assumptions SourceSchedulerRoutedQueue.size_agreement.
Print Assumptions SourceSchedulerRoutedQueue.enqueue_unique.
