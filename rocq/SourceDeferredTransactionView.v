(** Exact source transaction views over the interleaved raw deferred
    references. A transaction begins from the current queue value and
    finishes with the computed batch/pop result, even when readers and
    notifications interleave throughout its held interval. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceDeferredConcurrentRefs SourceDeferredConcurrentControl SourceDeferredConcurrentExecution
 SourceDeferredCriticalStages SourceDeferredCriticalResults SourceDeferredActiveTrace SourceSchedulerDeferredLock
 SourceSchedulerMutex SourceDeferredTreeBatch SourceDeferredTreeValues SourceTreeCore.
Unset Implicit Arguments.
Module SourceDeferredTransactionView.
Inductive Action:=Enqueue(records:list nat)|Pop.
Definition start action tree:=match action with Enqueue records=>SourceDeferredCriticalStages.enqueue records tree|Pop=>SourceDeferredCriticalStages.pop tree end.
Definition result action tree:=match action with Enqueue records=>SourceDeferredCriticalResults.enqueue_result records tree|Pop=>SourceDeferredCriticalResults.pop_result tree end.
Definition Fresh action tree:=match action with Enqueue records=>SourceDeferredTreeBatch.Fresh records tree|Pop=>True end.
Definition begin action owner s:=SourceDeferredConcurrentRefs.mkState(match action with Enqueue records=>SourceSchedulerDeferredLock.enqueue owner records(SourceDeferredConcurrentRefs.control s)|Pop=>SourceSchedulerDeferredLock.pop owner(SourceDeferredConcurrentRefs.control s)end)
 (SourceDeferredConcurrentRefs.tree_ref s)(SourceDeferredConcurrentRefs.count_ref s).
Theorem begun action owner s:SourceDeferredConcurrentRefs.Valid s->SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control s)=None->SourceSchedulerMutex.owner(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control s))=Some owner->
 Fresh action(SourceDeferredCriticalStages.tree(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control s)))->SourceDeferredConcurrentRefs.Valid(begin action owner s) /\
 SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control(begin action owner s))=start action(SourceDeferredCriticalStages.tree(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control s))) /\ SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control(begin action owner s))=Some owner.
Proof.
 intros Before Empty Own Freshness;pose proof(SourceSchedulerDeferredLock.inactive_agreement(SourceDeferredConcurrentRefs.control s)(proj1 Before)Empty)as Size.
 destruct action as[records|];split.
 - apply SourceDeferredConcurrentControl.enqueue_started;assumption.
 - split;[unfold begin,start;cbn[SourceDeferredConcurrentRefs.control SourceSchedulerDeferredLock.enqueue SourceSchedulerDeferredLock.queue];rewrite Size;reflexivity|reflexivity].
 - apply SourceDeferredConcurrentControl.pop_started;assumption.
 - split;[unfold begin,start;cbn[SourceDeferredConcurrentRefs.control SourceSchedulerDeferredLock.pop SourceSchedulerDeferredLock.queue];rewrite Size;reflexivity|reflexivity].
Qed.
Theorem history owner s out:SourceDeferredActiveTrace.Inside owner s out->SourceDeferredConcurrentExecution.Runs s out.
Proof. intro Run;induction Run;[constructor|eapply SourceDeferredConcurrentExecution.more;[exact H|exact IHRun]]. Qed.
Theorem completed action value owner caller s out final:SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control s)=start action value->
 SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control s)=Some owner->SourceDeferredActiveTrace.Inside owner s out->SourceSchedulerDeferredLock.finish caller(SourceDeferredConcurrentRefs.control out)=Some final->SourceSchedulerDeferredLock.queue final=result action value.
Proof.
 destruct action as[records|];intros Initial Active Run Finish.
 - eapply SourceDeferredActiveTrace.enqueue_result;[exact Initial|exact Active|exact Run|exact Finish].
 - eapply SourceDeferredActiveTrace.pop_result;[exact Initial|exact Active|exact Run|exact Finish].
Qed.
Theorem finished action owner caller s out final:SourceDeferredConcurrentRefs.Valid s->SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control s)=None->SourceSchedulerMutex.owner(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control s))=Some owner->
 Fresh action(SourceDeferredCriticalStages.tree(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control s)))->SourceDeferredActiveTrace.Inside owner(begin action owner s)out->SourceSchedulerDeferredLock.finish caller(SourceDeferredConcurrentRefs.control out)=Some final->
 SourceDeferredConcurrentRefs.Valid(SourceDeferredConcurrentRefs.mkState final(SourceDeferredConcurrentRefs.tree_ref out)(SourceDeferredConcurrentRefs.count_ref out)) /\ SourceSchedulerDeferredLock.queue final=result action(SourceDeferredCriticalStages.tree(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control s))).
Proof.
 intros Before Empty Own Freshness Run Finish;destruct(begun action owner s Before Empty Own Freshness)as[Started[Initial Active]].
 split.
 - eapply SourceDeferredConcurrentControl.finished;[eapply SourceDeferredConcurrentExecution.preserved;[apply history with(owner:=owner);exact Run|exact Started]|exact Finish].
 - eapply completed;[exact Initial|exact Active|exact Run|exact Finish].
Qed.
Theorem result_tree action value: SourceDeferredCriticalStages.tree(result action value)=match action with
 |Enqueue records=>SourceDeferredTreeBatch.run records value|Pop=>snd(SourceDeferredTreeValues.pop value)end.
Proof. destruct action;[reflexivity|unfold result,SourceDeferredCriticalResults.pop_result;destruct(SourceDeferredTreeValues.pop value);reflexivity]. Qed.
End SourceDeferredTransactionView.
Print Assumptions SourceDeferredTransactionView.finished.
