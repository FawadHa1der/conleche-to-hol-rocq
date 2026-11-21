(** Raw deferred reference calls and mutex control in one execution.
    Reader calls may overlap every stage. Writer callbacks come from the
    actual source stage; enqueue freshness is an entry obligation already
    discharged by ready-routing ownership. Full caller-PC composition is
    a separate layer. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceDeferredConcurrentRefs SourceDeferredConcurrentControl SourceDeferredStageCallbacks
 SourceDeferredTreeRelease SourceDeferredCountRelease SourceDeferredCriticalStages SourceSchedulerDeferredLock
 SourceSchedulerMutex SourceDeferredTreeBatch SourceDeferredRefCalls SourceTreeCore SourceTypedRefProtocol SourceTypedRefHistory.
Unset Implicit Arguments.
Module SourceDeferredConcurrentExecution.
Inductive Step:SourceDeferredConcurrentRefs.State->SourceDeferredConcurrentRefs.State->Prop:=
 |read:forall s owner raw,SourceTypedRefHistory.invoke nat unit owner SourceTypedRefHistory.Get(SourceDeferredConcurrentRefs.count_ref s)=Some raw->Step s(SourceDeferredConcurrentRefs.mkState(SourceDeferredConcurrentRefs.control s)(SourceDeferredConcurrentRefs.tree_ref s)raw)
 |write_tree:forall s owner f raw,SourceDeferredStageCallbacks.tree_permit(SourceDeferredConcurrentRefs.control s)=Some(owner,f)->
   SourceTypedRefHistory.invoke SourceTreeCore.Tree SourceDeferredRefCalls.Reply owner(SourceTypedRefHistory.ModifyGet f)(SourceDeferredConcurrentRefs.tree_ref s)=Some raw->Step s(SourceDeferredConcurrentRefs.mkState(SourceDeferredConcurrentRefs.control s)raw(SourceDeferredConcurrentRefs.count_ref s))
 |write_count:forall s owner f raw,SourceDeferredStageCallbacks.count_permit(SourceDeferredConcurrentRefs.control s)=Some(owner,f)->
   SourceTypedRefHistory.invoke nat unit owner(SourceTypedRefHistory.ModifyGet f)(SourceDeferredConcurrentRefs.count_ref s)=Some raw->Step s(SourceDeferredConcurrentRefs.mkState(SourceDeferredConcurrentRefs.control s)(SourceDeferredConcurrentRefs.tree_ref s)raw)
 |tree_tick:forall s owner raw event out,SourceTypedRefProtocol.tick owner(SourceDeferredConcurrentRefs.tree_ref s)=Some(raw,event)->SourceDeferredConcurrentRefs.observe_tree s raw event=Some out->Step s out
 |count_tick:forall s owner raw event out,SourceTypedRefProtocol.tick owner(SourceDeferredConcurrentRefs.count_ref s)=Some(raw,event)->SourceDeferredConcurrentRefs.observe_count s raw event=Some out->Step s out
 |enqueue:forall s owner records,SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control s)=None->SourceSchedulerMutex.owner(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control s))=Some owner->
   SourceDeferredTreeBatch.Fresh records(SourceDeferredCriticalStages.tree(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control s)))->Step s(SourceDeferredConcurrentRefs.mkState(SourceSchedulerDeferredLock.enqueue owner records(SourceDeferredConcurrentRefs.control s))(SourceDeferredConcurrentRefs.tree_ref s)(SourceDeferredConcurrentRefs.count_ref s))
 |pop:forall s owner,SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control s)=None->SourceSchedulerMutex.owner(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control s))=Some owner->
   Step s(SourceDeferredConcurrentRefs.mkState(SourceSchedulerDeferredLock.pop owner(SourceDeferredConcurrentRefs.control s))(SourceDeferredConcurrentRefs.tree_ref s)(SourceDeferredConcurrentRefs.count_ref s))
 |finish:forall s owner out,SourceSchedulerDeferredLock.finish owner(SourceDeferredConcurrentRefs.control s)=Some out->Step s(SourceDeferredConcurrentRefs.mkState out(SourceDeferredConcurrentRefs.tree_ref s)(SourceDeferredConcurrentRefs.count_ref s))
 |request:forall s owner out,SourceSchedulerMutex.begin owner(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control s))=Some out->Step s(SourceDeferredConcurrentRefs.mkState(SourceSchedulerDeferredLock.sync(SourceDeferredConcurrentRefs.control s)out)(SourceDeferredConcurrentRefs.tree_ref s)(SourceDeferredConcurrentRefs.count_ref s))
 |acquire:forall s owner out,SourceSchedulerMutex.acquire owner(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control s))=Some out->Step s(SourceDeferredConcurrentRefs.mkState(SourceSchedulerDeferredLock.sync(SourceDeferredConcurrentRefs.control s)out)(SourceDeferredConcurrentRefs.tree_ref s)(SourceDeferredConcurrentRefs.count_ref s))
 |notify:forall s owner out,SourceSchedulerMutex.wake owner(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control s))=Some out->Step s(SourceDeferredConcurrentRefs.mkState(SourceSchedulerDeferredLock.sync(SourceDeferredConcurrentRefs.control s)out)(SourceDeferredConcurrentRefs.tree_ref s)(SourceDeferredConcurrentRefs.count_ref s))
 |notify_all:forall s,Step s(SourceDeferredConcurrentRefs.mkState(SourceSchedulerDeferredLock.sync(SourceDeferredConcurrentRefs.control s)(SourceSchedulerMutex.notify_all(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control s))))(SourceDeferredConcurrentRefs.tree_ref s)(SourceDeferredConcurrentRefs.count_ref s))
 |idle_sync:forall s out,SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control s)=None->SourceSchedulerMutex.Step(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control s))out->
   Step s(SourceDeferredConcurrentRefs.mkState(SourceSchedulerDeferredLock.sync(SourceDeferredConcurrentRefs.control s)out)(SourceDeferredConcurrentRefs.tree_ref s)(SourceDeferredConcurrentRefs.count_ref s)).
Inductive Runs:SourceDeferredConcurrentRefs.State->SourceDeferredConcurrentRefs.State->Prop:=
 |done:forall s,Runs s s
 |more:forall s mid out,Step s mid->Runs mid out->Runs s out.
Theorem one s out:SourceDeferredConcurrentRefs.Valid s->Step s out->SourceDeferredConcurrentRefs.Valid out.
Proof.
 intros Before Run;destruct Run as[s owner raw Call|s owner f raw Permit Call|s owner f raw Permit Call|
 s owner raw event out Tick Observe|s owner raw event out Tick Observe|s owner records Empty Own Fresh|
 s owner Empty Own|s owner out Finish|s owner out Request|s owner out Acquire|s owner out Notify|s|s out Empty Sync].
 - exact(proj2(SourceDeferredConcurrentRefs.read_called owner s raw Before Call)).
 - exact(proj2(SourceDeferredConcurrentRefs.tree_called owner f s raw Before Permit Call)).
 - exact(proj2(SourceDeferredConcurrentRefs.count_called owner f s raw Before Permit Call)).
 - destruct(SourceDeferredTreeRelease.ticked s owner raw event Before Tick)as[next[Observed[Valid Actual]]].
   rewrite Observe in Observed;injection Observed as Equal;subst next;exact Valid.
 - destruct(SourceDeferredCountRelease.ticked s owner raw event Before Tick)as[next[Observed[Valid Actual]]].
   rewrite Observe in Observed;injection Observed as Equal;subst next;exact Valid.
 - apply SourceDeferredConcurrentControl.enqueue_started;assumption.
 - apply SourceDeferredConcurrentControl.pop_started;assumption.
 - eapply SourceDeferredConcurrentControl.finished;[exact Before|exact Finish].
 - eapply SourceDeferredConcurrentControl.requested;[exact Before|exact Request].
 - eapply SourceDeferredConcurrentControl.acquired;[exact Before|exact Acquire].
 - eapply SourceDeferredConcurrentControl.notified;[exact Before|exact Notify].
 - apply SourceDeferredConcurrentControl.everyone;exact Before.
 - eapply SourceDeferredConcurrentControl.idle_sync;[exact Before|exact Empty|exact Sync].
Qed.
Theorem preserved s out:Runs s out->SourceDeferredConcurrentRefs.Valid s->SourceDeferredConcurrentRefs.Valid out.
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply one;eassumption]. Qed.
Theorem initialized out:Runs SourceDeferredConcurrentRefs.initial out->SourceDeferredConcurrentRefs.Valid out.
Proof. intro Run;eapply preserved;[exact Run|apply SourceDeferredConcurrentRefs.initialized]. Qed.
Theorem count_agreement out:Runs SourceDeferredConcurrentRefs.initial out->SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control out)=None->
 SourceTypedRefProtocol.Good(SourceTreeCore.size(SourceDeferredCriticalStages.tree(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control out))))(SourceDeferredConcurrentRefs.count_ref out).
Proof.
 intros Run Empty;pose proof(initialized out Run)as Valid.
 pose proof(SourceSchedulerDeferredLock.inactive_agreement(SourceDeferredConcurrentRefs.control out)(proj1 Valid)Empty)as Size.
 pose proof(proj1(proj2(proj2 Valid)))as Count;rewrite Size in Count;exact Count.
Qed.
Theorem tree_progress s owner raw event:SourceDeferredConcurrentRefs.Valid s->SourceTypedRefProtocol.tick owner(SourceDeferredConcurrentRefs.tree_ref s)=Some(raw,event)->exists out,Step s out /\ SourceDeferredConcurrentRefs.advance_tree owner s=Some(out,event).
Proof.
 intros Before Tick;destruct(SourceDeferredTreeRelease.ticked s owner raw event Before Tick)as[out[Observe[Valid Actual]]].
 exists out;split;[eapply tree_tick;[exact Tick|exact Observe]|exact Actual].
Qed.
Theorem count_progress s owner raw event:SourceDeferredConcurrentRefs.Valid s->SourceTypedRefProtocol.tick owner(SourceDeferredConcurrentRefs.count_ref s)=Some(raw,event)->exists out,Step s out /\ SourceDeferredConcurrentRefs.advance_count owner s=Some(out,event).
Proof.
 intros Before Tick;destruct(SourceDeferredCountRelease.ticked s owner raw event Before Tick)as[out[Observe[Valid Actual]]].
 exists out;split;[eapply count_tick;[exact Tick|exact Observe]|exact Actual].
Qed.
End SourceDeferredConcurrentExecution.
Print Assumptions SourceDeferredConcurrentExecution.count_agreement.
Print Assumptions SourceDeferredConcurrentExecution.count_progress.
