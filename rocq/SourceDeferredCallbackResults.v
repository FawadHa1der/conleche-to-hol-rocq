(** Exact source-visible modify replies, recovered from actual raw
    release events and stage permissions. These are the values on which
    popDeferred decides whether to decrement the count. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceDeferredConcurrentRefs SourceDeferredStageCallbacks
 SourceDeferredCriticalStages SourceSchedulerDeferredLock SourceTypedRefProtocol
 SourceTypedRefSingleWriter SourceDeferredRefCalls SourceDeferredTreeValues SourceDeferredTreeBatch SourceTreeCore.
Unset Implicit Arguments.
Module SourceDeferredCallbackResults.
Theorem tree_reply s caller raw who old answer value:SourceDeferredConcurrentRefs.Valid s->
 SourceTypedRefProtocol.tick caller(SourceDeferredConcurrentRefs.tree_ref s)=Some(raw,SourceTypedRefProtocol.Modify who old answer value)->
 SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control s)=Some who /\
 match SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control s))with
 |SourceDeferredCriticalStages.EnqueueTree records=>answer=inl tt /\ value=SourceDeferredTreeBatch.run records old
 |SourceDeferredCriticalStages.PopTree=>answer=inr(fst(SourceDeferredTreeValues.pop old)) /\ value=snd(SourceDeferredTreeValues.pop old)
 |_=>False end.
Proof.
 intros Before Tick;destruct(SourceTypedRefSingleWriter.ticked SourceTreeCore.Tree SourceDeferredRefCalls.Reply(SourceDeferredStageCallbacks.tree_permit(SourceDeferredConcurrentRefs.control s))caller(SourceDeferredConcurrentRefs.tree_ref s)raw
  (SourceTypedRefProtocol.Modify who old answer value)(proj1(proj2(proj2(proj2 Before))))Tick)as[f[Permit[Result Cleared]]].
 destruct(SourceDeferredStageCallbacks.tree_owner(SourceDeferredConcurrentRefs.control s)who f Permit)as[Active Callback];split;[exact Active|].
 destruct(SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control s)))as[records|amount| |key|reply];cbn[SourceDeferredStageCallbacks.tree]in Callback;try discriminate;
 injection Callback as Function;subst f.
 - injection Result as Answer Value;split;assumption.
 - unfold SourceDeferredRefCalls.popTree in Result;injection Result as Answer Value;split;assumption.
Qed.
Theorem count_reply s caller raw who old answer value:SourceDeferredConcurrentRefs.Valid s->
 SourceTypedRefProtocol.tick caller(SourceDeferredConcurrentRefs.count_ref s)=Some(raw,SourceTypedRefProtocol.Modify who old answer value)->
 SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control s)=Some who /\
 match SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control s))with
 |SourceDeferredCriticalStages.EnqueueCount amount=>value=old+amount
 |SourceDeferredCriticalStages.PopCount _=>value=old-1
 |_=>False end.
Proof.
 intros Before Tick;destruct(SourceTypedRefSingleWriter.ticked nat unit(SourceDeferredStageCallbacks.count_permit(SourceDeferredConcurrentRefs.control s))caller(SourceDeferredConcurrentRefs.count_ref s)raw
  (SourceTypedRefProtocol.Modify who old answer value)(proj2(proj2(proj2(proj2 Before))))Tick)as[f[Permit[Result Cleared]]].
 destruct(SourceDeferredStageCallbacks.count_owner(SourceDeferredConcurrentRefs.control s)who f Permit)as[Active Callback];split;[exact Active|].
 destruct(SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control s)))as[records|amount| |key|reply];cbn[SourceDeferredStageCallbacks.count]in Callback;try discriminate;
 injection Callback as Function;subst f;injection Result as Answer Value;exact Value.
Qed.
Lemma advance_tick who s out:SourceSchedulerDeferredLock.advance who s=Some out->SourceDeferredCriticalStages.tick(SourceSchedulerDeferredLock.queue s)=Some(SourceSchedulerDeferredLock.queue out).
Proof.
 unfold SourceSchedulerDeferredLock.advance;destruct(SourceSchedulerDeferredLock.active s);[|discriminate];destruct(who=?n);[|discriminate].
 destruct(SourceDeferredCriticalStages.tick(SourceSchedulerDeferredLock.queue s))as[next|]eqn:Tick;[|discriminate];intro Run;injection Run as Out;subst out;reflexivity.
Qed.
Theorem tree_stage s raw who old answer value out:SourceDeferredConcurrentRefs.observe_tree s raw(SourceTypedRefProtocol.Modify who old answer value)=Some out->
 SourceDeferredCriticalStages.tick(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control s))=Some(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control out)).
Proof.
 unfold SourceDeferredConcurrentRefs.observe_tree;destruct(SourceSchedulerDeferredLock.advance who(SourceDeferredConcurrentRefs.control s))as[next|]eqn:Advance;[|discriminate].
 intro Run;injection Run as Out;subst out;eapply advance_tick;exact Advance.
Qed.
Theorem count_stage s raw who old answer value out:SourceDeferredConcurrentRefs.observe_count s raw(SourceTypedRefProtocol.Modify who old answer value)=Some out->
 SourceDeferredCriticalStages.tick(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control s))=Some(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control out)).
Proof.
 unfold SourceDeferredConcurrentRefs.observe_count;destruct(SourceSchedulerDeferredLock.advance who(SourceDeferredConcurrentRefs.control s))as[next|]eqn:Advance;[|discriminate].
 intro Run;injection Run as Out;subst out;eapply advance_tick;exact Advance.
Qed.
End SourceDeferredCallbackResults.
Print Assumptions SourceDeferredCallbackResults.tree_reply.
Print Assumptions SourceDeferredCallbackResults.count_reply.
