(** The actual deferred program never reads or swaps its tree reference.
    This derives the stronger modify-only invariant from initialization
    while preserving arbitrary overlapping reads of the count reference. *)
From ConLeche Require Import SourceTypedRefModifyOnly SourceTypedRefSingleWriter SourceTypedRefProtocol SourceTypedRefHistory
 SourceDeferredConcurrentExecution SourceDeferredConcurrentRefs SourceDeferredTreeAwait SourceDeferredStageCallbacks
 SourceSchedulerDeferredLock SourceTreeCore SourceDeferredRefCalls.
Unset Implicit Arguments.
Module SourceDeferredTreeModifyOnly.
Definition Only s:=SourceTypedRefModifyOnly.Only SourceTreeCore.Tree SourceDeferredRefCalls.Reply(SourceDeferredConcurrentRefs.tree_ref s).
Theorem one s out:SourceDeferredConcurrentExecution.Step s out->Only s->Only out.
Proof.
 intro Run;destruct Run as[s owner raw Call|s owner f raw Permit Call|s owner f raw Permit Call|
 s owner raw event out Tick Observe|s owner raw event out Tick Observe|s owner records Empty Own Fresh|
 s owner Empty Own|s owner out Finish|s owner out Request|s owner out Acquire|s owner out Notify|s|s out Empty Sync];intro Before;try exact Before.
 - eapply SourceTypedRefModifyOnly.invoked;[exact Before|exact Call].
 - unfold Only;rewrite(SourceDeferredTreeAwait.observed_tree s raw event out Observe);eapply SourceTypedRefModifyOnly.ticked;[exact Before|exact Tick].
 - unfold Only;rewrite(SourceDeferredTreeAwait.observed_count s raw event out Observe);exact Before.
Qed.
Theorem history s out:SourceDeferredConcurrentExecution.Runs s out->Only s->Only out.
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply one;[exact H|exact Before]]. Qed.
Theorem initialized out:SourceDeferredConcurrentExecution.Runs SourceDeferredConcurrentRefs.initial out->Only out.
Proof. intro Run;eapply history;[exact Run|apply SourceTypedRefModifyOnly.initial]. Qed.
Theorem available s who op:SourceDeferredConcurrentRefs.Valid s->Only s->
 SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control s)=None->
 exists raw,SourceTypedRefHistory.invoke SourceTreeCore.Tree SourceDeferredRefCalls.Reply who op(SourceDeferredConcurrentRefs.tree_ref s)=Some raw.
Proof.
 intros[Control[Tree[Count[Safe CountSafe]]]]Before Inactive.
 unfold SourceDeferredStageCallbacks.tree_permit in Safe;rewrite Inactive in Safe.
 eapply SourceTypedRefModifyOnly.available;[exact Before|exact Safe].
Qed.
End SourceDeferredTreeModifyOnly.
Print Assumptions SourceDeferredTreeModifyOnly.initialized.
Print Assumptions SourceDeferredTreeModifyOnly.available.
