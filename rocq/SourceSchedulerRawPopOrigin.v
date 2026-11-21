(** Every actual pop callback returning a key obtains it from the
    transaction's recorded tree, whose keys retain global enqueue and
    ready-history ownership. The physical intermediate tree is used. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceDeferredPopEntry SourceDeferredCallbackResults SourceSchedulerRawDeferredState
 SourceSchedulerRoutedState SourceSchedulerRawDeferredBoundary SourceSchedulerReadyRecords
 SourceDeferredConcurrentRefs SourceSchedulerDeferredLock SourceDeferredCriticalStages SourceDeferredTreeValues SourceTypedRefProtocol.
Unset Implicit Arguments.
Module SourceSchedulerRawPopOrigin.
Section Payload.
Context(V:Type).
Theorem queued hash base gate ds jobs s caller raw who old key value:SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->
 SourceTypedRefProtocol.tick caller(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V s))=Some(raw,SourceTypedRefProtocol.Modify who old(inr(Some key))value)->In key(SourceSchedulerRoutedState.queued V(SourceSchedulerRawDeferredState.routing V s)).
Proof.
 intros[Routed[Raw Related]]Tick;destruct(SourceDeferredCallbackResults.tree_reply(SourceSchedulerRawDeferredState.raw V s)caller raw who old(inr(Some key))value Raw Tick)as[Active Reply].
 assert(Phase:SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)))=SourceDeferredCriticalStages.PopTree).
 {destruct(SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s))))eqn:At;try contradiction;[destruct Reply as[Impossible _];discriminate|reflexivity]. }
 rewrite Phase in Reply;destruct Reply as[Answer Value].
 unfold SourceSchedulerRawDeferredState.Related in Related;destruct(SourceSchedulerRawDeferredState.transaction V s)as[tx|]eqn:Busy.
 - destruct Related as[Held[Trace[Aligned Origin]]].
   destruct(SourceDeferredPopEntry.transaction(SourceSchedulerRawDeferredState.action tx)(SourceSchedulerRawDeferredState.prior tx)_ Trace Phase)as[Action Queue].
   destruct(SourceTypedRefProtocol.refinement _ _(SourceDeferredCriticalStages.tree(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s))))(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V s))caller raw(SourceTypedRefProtocol.Modify who old(inr(Some key))value)(proj1(proj2 Raw))Tick)
   as[next[[Old New]After]].
   rewrite Queue in Old;cbn[SourceDeferredCriticalStages.pop SourceDeferredCriticalStages.tree]in Old;rewrite Old in Answer;injection Answer as Result.
   apply Origin;apply SourceSchedulerRawDeferredBoundary.pop_member;symmetry;exact Result.
 - destruct Related as[Inactive Aligned];rewrite Inactive in Active;discriminate.
Qed.
Theorem ready hash base gate ds jobs s caller raw who old key value:SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->
 SourceTypedRefProtocol.tick caller(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V s))=Some(raw,SourceTypedRefProtocol.Modify who old(inr(Some key))value)->In key(SourceSchedulerReadyRecords.ready(SourceSchedulerRoutedState.receipts V(SourceSchedulerRawDeferredState.routing V s))).
Proof.
 intros Before Tick;pose proof(queued hash base gate ds jobs s caller raw who old key value Before Tick)as Member.
 pose proof(proj1(proj2(proj1 Before)))as Buffers;destruct Buffers as[Unique[QueueUnique[Included Rest]]];apply Included;exact Member.
Qed.
End Payload.
End SourceSchedulerRawPopOrigin.
Print Assumptions SourceSchedulerRawPopOrigin.ready.
