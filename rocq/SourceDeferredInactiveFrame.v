(** Outside a deferred transaction, raw reader and mutex steps preserve
    the queue value. Transaction entry and unlock are separate control
    transitions; no unfinished reader is discarded. *)
From ConLeche Require Import SourceDeferredConcurrentRefs SourceDeferredConcurrentExecution
 SourceSchedulerDeferredLock SourceDeferredCriticalStages SourceTypedRefProtocol.
Unset Implicit Arguments.
Module SourceDeferredInactiveFrame.
Lemma tree_observed s raw event out:SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control s)=None->SourceDeferredConcurrentRefs.observe_tree s raw event=Some out->SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control out)=SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control s).
Proof.
 intro Inactive;unfold SourceDeferredConcurrentRefs.observe_tree;destruct event as[|owner value|owner old answer next|owner old next];
 try(intro Run;injection Run as Out;subst out;reflexivity).
 unfold SourceSchedulerDeferredLock.advance;rewrite Inactive;discriminate.
Qed.
Lemma count_observed s raw event out:SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control s)=None->SourceDeferredConcurrentRefs.observe_count s raw event=Some out->SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control out)=SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control s).
Proof.
 intro Inactive;unfold SourceDeferredConcurrentRefs.observe_count;destruct event as[|owner value|owner old answer next|owner old next];
 try(intro Run;injection Run as Out;subst out;reflexivity).
 unfold SourceSchedulerDeferredLock.advance;rewrite Inactive;discriminate.
Qed.
Theorem one s out:SourceDeferredConcurrentExecution.Step s out->SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control s)=None->SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control out)=None->SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control out)=SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control s).
Proof.
 intro Run;destruct Run as[s who raw Call|s who f raw Permit Call|s who f raw Permit Call|
 s who raw event out Tick Observe|s who raw event out Tick Observe|s who records Empty Own Fresh|
 s who Empty Own|s who out Finish|s who out Request|s who out Acquire|s who out Notify|s|s out Empty Sync];
 intros Before After;try reflexivity.
 - eapply tree_observed;[exact Before|exact Observe].
 - eapply count_observed;[exact Before|exact Observe].
 - discriminate After.
 - discriminate After.
 - unfold SourceSchedulerDeferredLock.finish in Finish;rewrite Before in Finish;discriminate.
Qed.
End SourceDeferredInactiveFrame.
Print Assumptions SourceDeferredInactiveFrame.one.
