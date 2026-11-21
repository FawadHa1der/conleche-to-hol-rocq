(** A successful actual mutex acquisition supplies transaction inactivity
    and ownership. Source enqueue/pop callers therefore need no separate
    inactivity, owner or enqueue-freshness hypothesis after acquiring it. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerDeferredActions SourceSchedulerRawDeferredEntry
 SourceSchedulerRawDeferredState SourceSchedulerRoutedState SourceSchedulerDeferredSync
 SourceSchedulerDeferredLock SourceSchedulerMutex SourceDeferredConcurrentRefs.
Unset Implicit Arguments.
Module SourceSchedulerDeferredLockedEntry.
Lemma acquire_owner who s out:SourceSchedulerMutex.acquire who s=Some out->SourceSchedulerMutex.owner out=Some who.
Proof.
 unfold SourceSchedulerMutex.acquire;destruct(SourceSchedulerMutex.owner s);destruct(SourceSchedulerMutex.threads s who);try discriminate;
 intro Run;injection Run as Out;subst out;reflexivity.
Qed.
Section Payload.
Context(V:Type).
Theorem idle hash base gate ds jobs s who mutex:SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->
 SourceSchedulerMutex.acquire who(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)))=Some mutex->SourceSchedulerRawDeferredState.transaction V s=None.
Proof.
 intros[Routed[Raw Related]]Acquire;unfold SourceSchedulerRawDeferredState.Related in Related;destruct(SourceSchedulerRawDeferredState.transaction V s)as[tx|]eqn:Busy;[|reflexivity].
 destruct Related as[Active Rest];pose proof(proj2(proj2(proj1 Raw)))as Own;rewrite Active in Own.
 rewrite(SourceSchedulerDeferredSync.acquire_free who _ mutex Acquire)in Own;discriminate.
Qed.
Theorem enqueue hash base gate ds jobs s who mutex kept records:SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->
 SourceSchedulerMutex.acquire who(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)))=Some mutex->SourceSchedulerRoutedState.buffers V(SourceSchedulerRawDeferredState.routing V s)who=kept++records->exists out,
 SourceSchedulerRawDeferredEntry.enqueue V who kept records(SourceSchedulerDeferredActions.sync V s mutex)=Some out /\ SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out.
Proof.
 intros Before Acquire Layout;eapply SourceSchedulerRawDeferredEntry.enqueued.
 - eapply SourceSchedulerDeferredActions.acquired;[exact Before|exact Acquire].
 - exact(idle hash base gate ds jobs s who mutex Before Acquire).
 - exact(acquire_owner who _ mutex Acquire).
 - exact Layout.
Qed.
Theorem pop hash base gate ds jobs s who mutex:SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->
 SourceSchedulerMutex.acquire who(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)))=Some mutex->exists out,
 SourceSchedulerRawDeferredEntry.pop V who(SourceSchedulerDeferredActions.sync V s mutex)=Some out /\ SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out.
Proof.
 intros Before Acquire;eapply SourceSchedulerRawDeferredEntry.popped.
 - eapply SourceSchedulerDeferredActions.acquired;[exact Before|exact Acquire].
 - exact(idle hash base gate ds jobs s who mutex Before Acquire).
 - exact(acquire_owner who _ mutex Acquire).
Qed.
End Payload.
End SourceSchedulerDeferredLockedEntry.
Print Assumptions SourceSchedulerDeferredLockedEntry.enqueue.
Print Assumptions SourceSchedulerDeferredLockedEntry.pop.
