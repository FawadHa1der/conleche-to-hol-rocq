(** Every raw step during a held deferred transaction is either its
    actual source value-stage step or a stutter. Arbitrarily interleaved
    readers and notifications therefore preserve its exact completed
    batch/pop result, with no quiescent-reader boundary. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceDeferredConcurrentRefs SourceDeferredConcurrentExecution SourceDeferredConcurrentControl
 SourceDeferredCriticalStages SourceDeferredCriticalResults SourceSchedulerDeferredLock SourceTypedRefProtocol.
Unset Implicit Arguments.
Module SourceDeferredActiveTrace.
Lemma advanced owner s out:SourceSchedulerDeferredLock.advance owner s=Some out->SourceDeferredCriticalStages.Runs(SourceSchedulerDeferredLock.queue s)(SourceSchedulerDeferredLock.queue out).
Proof.
 unfold SourceSchedulerDeferredLock.advance;destruct(SourceSchedulerDeferredLock.active s)as[current|];[|discriminate];destruct(owner=?current);[|discriminate].
 destruct(SourceDeferredCriticalStages.tick(SourceSchedulerDeferredLock.queue s))as[next|]eqn:Tick;[|discriminate].
 intro Run;injection Run as Out;subst out;cbn[SourceSchedulerDeferredLock.queue];eapply SourceDeferredCriticalStages.more;[exact Tick|constructor].
Qed.
Lemma tree_observed s raw event out:SourceDeferredConcurrentRefs.observe_tree s raw event=Some out->SourceDeferredCriticalStages.Runs(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control s))(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control out)).
Proof.
 unfold SourceDeferredConcurrentRefs.observe_tree;destruct event as[|owner value|owner old answer next|owner old next].
 - intro Run;injection Run as Out;subst out;constructor.
 - intro Run;injection Run as Out;subst out;constructor.
 - destruct(SourceSchedulerDeferredLock.advance owner(SourceDeferredConcurrentRefs.control s))as[control|]eqn:Advance;[|discriminate].
   intro Run;injection Run as Out;subst out;apply advanced in Advance;exact Advance.
 - intro Run;injection Run as Out;subst out;constructor.
Qed.
Lemma count_observed s raw event out:SourceDeferredConcurrentRefs.observe_count s raw event=Some out->SourceDeferredCriticalStages.Runs(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control s))(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control out)).
Proof.
 unfold SourceDeferredConcurrentRefs.observe_count;destruct event as[|owner value|owner old answer next|owner old next].
 - intro Run;injection Run as Out;subst out;constructor.
 - intro Run;injection Run as Out;subst out;constructor.
 - destruct(SourceSchedulerDeferredLock.advance owner(SourceDeferredConcurrentRefs.control s))as[control|]eqn:Advance;[|discriminate].
   intro Run;injection Run as Out;subst out;apply advanced in Advance;exact Advance.
 - intro Run;injection Run as Out;subst out;constructor.
Qed.
Theorem one owner s out:SourceDeferredConcurrentExecution.Step s out->SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control s)=Some owner->SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control out)=Some owner->
 SourceDeferredCriticalStages.Runs(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control s))(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control out)).
Proof.
 intro Run;destruct Run as[s who raw Call|s who f raw Permit Call|s who f raw Permit Call|
 s who raw event out Tick Observe|s who raw event out Tick Observe|s who records Empty Own Fresh|
 s who Empty Own|s who out Finish|s who out Request|s who out Acquire|s who out Notify|s|s out Empty Sync];
 intros Before After;try constructor.
 - eapply tree_observed;exact Observe.
 - eapply count_observed;exact Observe.
 - rewrite Empty in Before;discriminate.
 - rewrite Empty in Before;discriminate.
 - destruct(SourceDeferredConcurrentControl.finish_shape who(SourceDeferredConcurrentRefs.control s)out Finish)as[_[Inactive _]];cbn[SourceDeferredConcurrentRefs.control]in After;rewrite Inactive in After;discriminate.
Qed.
Inductive Inside owner:SourceDeferredConcurrentRefs.State->SourceDeferredConcurrentRefs.State->Prop:=
 |done:forall s,Inside owner s s
 |more:forall s mid out,SourceDeferredConcurrentExecution.Step s mid->SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control mid)=Some owner->Inside owner mid out->Inside owner s out.
Lemma append s mid out:SourceDeferredCriticalStages.Runs s mid->SourceDeferredCriticalStages.Runs mid out->SourceDeferredCriticalStages.Runs s out.
Proof. intro Run;induction Run;intro Tail;[exact Tail|eapply SourceDeferredCriticalStages.more;[exact H|apply IHRun;exact Tail]]. Qed.
Theorem projection owner s out:Inside owner s out->SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control s)=Some owner->
 SourceDeferredCriticalStages.Runs(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control s))(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control out)).
Proof.
 intro Run;induction Run as[s|s mid out First Active Rest IH];intro Before;[constructor|].
 eapply append;[eapply one;[exact First|exact Before|exact Active]|apply IH;exact Active].
Qed.
Theorem enqueue_result owner caller records value s out final:
 SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control s)=SourceDeferredCriticalStages.enqueue records value->SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control s)=Some owner->Inside owner s out->
 SourceSchedulerDeferredLock.finish caller(SourceDeferredConcurrentRefs.control out)=Some final->SourceSchedulerDeferredLock.queue final=SourceDeferredCriticalResults.enqueue_result records value.
Proof.
 intros Initial Active Run Finish;pose proof(projection owner s out Run Active)as Trace;rewrite Initial in Trace.
 destruct(SourceDeferredConcurrentControl.finish_shape caller(SourceDeferredConcurrentRefs.control out)final Finish)as[Queue[_[answer Phase]]].
 rewrite Queue;eapply SourceDeferredCriticalResults.enqueue_exact;[exact Trace|exact Phase].
Qed.
Theorem pop_result owner caller value s out final:
 SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control s)=SourceDeferredCriticalStages.pop value->SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control s)=Some owner->Inside owner s out->
 SourceSchedulerDeferredLock.finish caller(SourceDeferredConcurrentRefs.control out)=Some final->SourceSchedulerDeferredLock.queue final=SourceDeferredCriticalResults.pop_result value.
Proof.
 intros Initial Active Run Finish;pose proof(projection owner s out Run Active)as Trace;rewrite Initial in Trace.
 destruct(SourceDeferredConcurrentControl.finish_shape caller(SourceDeferredConcurrentRefs.control out)final Finish)as[Queue[_[answer Phase]]].
 rewrite Queue;eapply SourceDeferredCriticalResults.pop_exact;[exact Trace|exact Phase].
Qed.
End SourceDeferredActiveTrace.
Print Assumptions SourceDeferredActiveTrace.enqueue_result.
Print Assumptions SourceDeferredActiveTrace.pop_result.
