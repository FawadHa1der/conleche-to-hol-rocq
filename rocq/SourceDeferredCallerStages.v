(** The actual raw callback result determines the next source call.
    Empty pop results go directly to unlock; nonempty results select the
    decrement. Enqueue always selects its exact batch-size increment. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceDeferredCallbackResults SourceDeferredConcurrentRefs
 SourceDeferredCriticalStages SourceSchedulerDeferredLock SourceTypedRefProtocol
 SourceDeferredTreeValues SourceDeferredRefCalls.
Unset Implicit Arguments.
Module SourceDeferredCallerStages.
Theorem enqueue_tree s caller raw who old answer value out records:SourceDeferredConcurrentRefs.Valid s->SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control s))=SourceDeferredCriticalStages.EnqueueTree records->
 SourceTypedRefProtocol.tick caller(SourceDeferredConcurrentRefs.tree_ref s)=Some(raw,SourceTypedRefProtocol.Modify who old answer value)->SourceDeferredConcurrentRefs.observe_tree s raw(SourceTypedRefProtocol.Modify who old answer value)=Some out->
 answer=inl tt /\ SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control out))=SourceDeferredCriticalStages.EnqueueCount(length records).
Proof.
 intros Before Phase Tick Observe;pose proof(proj2(SourceDeferredCallbackResults.tree_reply s caller raw who old answer value Before Tick))as Reply;rewrite Phase in Reply.
 split;[exact(proj1 Reply)|].
 pose proof(SourceDeferredCallbackResults.tree_stage s raw who old answer value out Observe)as Stage.
 unfold SourceDeferredCriticalStages.tick in Stage;rewrite Phase in Stage;injection Stage as Queue;rewrite<-Queue;reflexivity.
Qed.
Theorem pop_tree s caller raw who old answer value out:SourceDeferredConcurrentRefs.Valid s->SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control s))=SourceDeferredCriticalStages.PopTree->
 SourceTypedRefProtocol.tick caller(SourceDeferredConcurrentRefs.tree_ref s)=Some(raw,SourceTypedRefProtocol.Modify who old answer value)->SourceDeferredConcurrentRefs.observe_tree s raw(SourceTypedRefProtocol.Modify who old answer value)=Some out->exists reply,
 answer=inr reply /\ SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control out))=match reply with None=>SourceDeferredCriticalStages.Finished None|Some key=>SourceDeferredCriticalStages.PopCount key end.
Proof.
 intros Before Phase Tick Observe;pose proof(proj2(SourceDeferredCallbackResults.tree_reply s caller raw who old answer value Before Tick))as Reply;rewrite Phase in Reply.
 destruct(SourceTypedRefProtocol.refinement _ _(SourceDeferredCriticalStages.tree(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control s)))(SourceDeferredConcurrentRefs.tree_ref s)caller raw(SourceTypedRefProtocol.Modify who old answer value)(proj1(proj2 Before))Tick)as[next[[Old Value]After]].
 rewrite Old in Reply;destruct(SourceDeferredTreeValues.pop(SourceDeferredCriticalStages.tree(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control s))))as[result tree]eqn:Pop;cbn[fst snd]in Reply.
 exists result;split;[exact(proj1 Reply)|].
 pose proof(SourceDeferredCallbackResults.tree_stage s raw who old answer value out Observe)as Stage.
 unfold SourceDeferredCriticalStages.tick in Stage;rewrite Phase,Pop in Stage;injection Stage as Queue;rewrite<-Queue;reflexivity.
Qed.
Theorem enqueue_count s raw who old answer value out amount:SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control s))=SourceDeferredCriticalStages.EnqueueCount amount->
 SourceDeferredConcurrentRefs.observe_count s raw(SourceTypedRefProtocol.Modify who old answer value)=Some out->SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control out))=SourceDeferredCriticalStages.Finished None.
Proof.
 intros Phase Observe;pose proof(SourceDeferredCallbackResults.count_stage s raw who old answer value out Observe)as Stage.
 unfold SourceDeferredCriticalStages.tick in Stage;rewrite Phase in Stage;injection Stage as Queue;rewrite<-Queue;reflexivity.
Qed.
Theorem pop_count s raw who old answer value out key:SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control s))=SourceDeferredCriticalStages.PopCount key->
 SourceDeferredConcurrentRefs.observe_count s raw(SourceTypedRefProtocol.Modify who old answer value)=Some out->SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control out))=SourceDeferredCriticalStages.Finished(Some key).
Proof.
 intros Phase Observe;pose proof(SourceDeferredCallbackResults.count_stage s raw who old answer value out Observe)as Stage.
 unfold SourceDeferredCriticalStages.tick in Stage;rewrite Phase in Stage;injection Stage as Queue;rewrite<-Queue;reflexivity.
Qed.
End SourceDeferredCallerStages.
Print Assumptions SourceDeferredCallerStages.enqueue_tree.
Print Assumptions SourceDeferredCallerStages.pop_tree.
