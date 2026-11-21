(** Lock acquisition, transaction entry and unlock preserve actual
    deferred references with arbitrary unfinished reader calls. Entry
    freshness is supplied by the already checked ready-routing ownership. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceDeferredConcurrentRefs SourceDeferredStageCallbacks SourceDeferredCriticalStages
 SourceDeferredTreeRelease SourceSchedulerDeferredLock SourceSchedulerDeferredSync SourceSchedulerMutex
 SourceDeferredRefCalls SourceDeferredTreeBatch SourceTreeCore SourceTypedRefSingleWriter.
Unset Implicit Arguments.
Module SourceDeferredConcurrentControl.
Theorem inactive_permits s:SourceSchedulerDeferredLock.Valid s->SourceSchedulerDeferredLock.active s=None->SourceDeferredStageCallbacks.tree_permit s=None /\ SourceDeferredStageCallbacks.count_permit s=None.
Proof.
 intros Before Empty;unfold SourceDeferredStageCallbacks.tree_permit,SourceDeferredStageCallbacks.count_permit;rewrite Empty;destruct(SourceDeferredStageCallbacks.tree(SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue s))), (SourceDeferredStageCallbacks.count(SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue s)));split;reflexivity.
Qed.
Theorem frame s out:SourceDeferredConcurrentRefs.Valid s->SourceSchedulerDeferredLock.Valid out->SourceSchedulerDeferredLock.queue out=SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control s)->SourceSchedulerDeferredLock.active out=SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control s)->
 SourceDeferredConcurrentRefs.Valid(SourceDeferredConcurrentRefs.mkState out(SourceDeferredConcurrentRefs.tree_ref s)(SourceDeferredConcurrentRefs.count_ref s)).
Proof.
 intros[Control[Tree[Count[TreeSafe CountSafe]]]]Next Queue Active;split;[exact Next|].
 cbn[SourceDeferredConcurrentRefs.control SourceDeferredConcurrentRefs.tree_ref SourceDeferredConcurrentRefs.count_ref];rewrite Queue;split;[exact Tree|split;[exact Count|split]].
 - unfold SourceDeferredStageCallbacks.tree_permit;rewrite Queue,Active;exact TreeSafe.
 - unfold SourceDeferredStageCallbacks.count_permit;rewrite Queue,Active;exact CountSafe.
Qed.
Theorem enqueue_started s owner records:SourceDeferredConcurrentRefs.Valid s->SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control s)=None->SourceSchedulerMutex.owner(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control s))=Some owner->
 SourceDeferredTreeBatch.Fresh records(SourceDeferredCriticalStages.tree(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control s)))->SourceDeferredConcurrentRefs.Valid(SourceDeferredConcurrentRefs.mkState(SourceSchedulerDeferredLock.enqueue owner records(SourceDeferredConcurrentRefs.control s))(SourceDeferredConcurrentRefs.tree_ref s)(SourceDeferredConcurrentRefs.count_ref s)).
Proof.
 intros Before Empty Own Fresh;destruct(inactive_permits(SourceDeferredConcurrentRefs.control s)(proj1 Before)Empty)as[NoTree NoCount].
 destruct Before as[Control[Tree[Count[TreeSafe CountSafe]]]];rewrite NoTree in TreeSafe;rewrite NoCount in CountSafe.
 split;[apply SourceSchedulerDeferredLock.enqueue_started;assumption|split;[exact Tree|split;[exact Count|split;apply SourceTypedRefSingleWriter.no_writer;assumption]]].
Qed.
Theorem pop_started s owner:SourceDeferredConcurrentRefs.Valid s->SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control s)=None->SourceSchedulerMutex.owner(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control s))=Some owner->
 SourceDeferredConcurrentRefs.Valid(SourceDeferredConcurrentRefs.mkState(SourceSchedulerDeferredLock.pop owner(SourceDeferredConcurrentRefs.control s))(SourceDeferredConcurrentRefs.tree_ref s)(SourceDeferredConcurrentRefs.count_ref s)).
Proof.
 intros Before Empty Own;destruct(inactive_permits(SourceDeferredConcurrentRefs.control s)(proj1 Before)Empty)as[NoTree NoCount].
 destruct Before as[Control[Tree[Count[TreeSafe CountSafe]]]];rewrite NoTree in TreeSafe;rewrite NoCount in CountSafe.
 split;[apply SourceSchedulerDeferredLock.pop_started;assumption|split;[exact Tree|split;[exact Count|split;apply SourceTypedRefSingleWriter.no_writer;assumption]]].
Qed.
Lemma finish_shape who s out:SourceSchedulerDeferredLock.finish who s=Some out->SourceSchedulerDeferredLock.queue out=SourceSchedulerDeferredLock.queue s /\ SourceSchedulerDeferredLock.active out=None /\
 exists answer,SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue s)=SourceDeferredCriticalStages.Finished answer.
Proof.
 unfold SourceSchedulerDeferredLock.finish;destruct(SourceSchedulerDeferredLock.active s)as[owner|];destruct(SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue s))as[records|amount| |key|answer]eqn:Phase;try discriminate.
 destruct(who=?owner);[|discriminate];destruct(SourceSchedulerMutex.unlock who(SourceSchedulerDeferredLock.mutex s))as[next|];[|discriminate].
 intro Run;injection Run as Out;subst out;split;[reflexivity|split;[reflexivity|exists answer;reflexivity]].
Qed.
Theorem finished who s out:SourceDeferredConcurrentRefs.Valid s->SourceSchedulerDeferredLock.finish who(SourceDeferredConcurrentRefs.control s)=Some out->
 SourceDeferredConcurrentRefs.Valid(SourceDeferredConcurrentRefs.mkState out(SourceDeferredConcurrentRefs.tree_ref s)(SourceDeferredConcurrentRefs.count_ref s)).
Proof.
 intros Before Run;destruct(finish_shape who(SourceDeferredConcurrentRefs.control s)out Run)as[Queue[Empty[answer Phase]]].
 destruct(SourceSchedulerDeferredLock.finished who(SourceDeferredConcurrentRefs.control s)out(proj1 Before)Run)as[Next[_ Size]].
 destruct(inactive_permits out Next Empty)as[NoTreeNext NoCountNext].
 assert(NoTree:SourceDeferredStageCallbacks.tree_permit(SourceDeferredConcurrentRefs.control s)=None)by(apply SourceDeferredTreeRelease.tree_none;rewrite Phase;reflexivity).
 assert(NoCount:SourceDeferredStageCallbacks.count_permit(SourceDeferredConcurrentRefs.control s)=None)by(apply SourceDeferredTreeRelease.count_none;rewrite Phase;reflexivity).
 destruct Before as[Control[Tree[Count[TreeSafe CountSafe]]]];rewrite NoTree in TreeSafe;rewrite NoCount in CountSafe.
 split;[exact Next|];cbn[SourceDeferredConcurrentRefs.control SourceDeferredConcurrentRefs.tree_ref SourceDeferredConcurrentRefs.count_ref];rewrite Queue;split;[exact Tree|split;[exact Count|split]].
 - rewrite NoTreeNext;exact TreeSafe.
 - rewrite NoCountNext;exact CountSafe.
Qed.
Theorem requested who s out:SourceDeferredConcurrentRefs.Valid s->SourceSchedulerMutex.begin who(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control s))=Some out->
 SourceDeferredConcurrentRefs.Valid(SourceDeferredConcurrentRefs.mkState(SourceSchedulerDeferredLock.sync(SourceDeferredConcurrentRefs.control s)out)(SourceDeferredConcurrentRefs.tree_ref s)(SourceDeferredConcurrentRefs.count_ref s)).
Proof.
 intros Before Run;apply frame;[exact Before|eapply SourceSchedulerDeferredSync.requested;[exact(proj1 Before)|exact Run]|reflexivity|reflexivity].
Qed.
Theorem acquired who s out:SourceDeferredConcurrentRefs.Valid s->SourceSchedulerMutex.acquire who(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control s))=Some out->
 SourceDeferredConcurrentRefs.Valid(SourceDeferredConcurrentRefs.mkState(SourceSchedulerDeferredLock.sync(SourceDeferredConcurrentRefs.control s)out)(SourceDeferredConcurrentRefs.tree_ref s)(SourceDeferredConcurrentRefs.count_ref s)).
Proof.
 intros Before Run;apply frame;[exact Before|eapply SourceSchedulerDeferredSync.acquired;[exact(proj1 Before)|exact Run]|reflexivity|reflexivity].
Qed.
Theorem notified who s out:SourceDeferredConcurrentRefs.Valid s->SourceSchedulerMutex.wake who(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control s))=Some out->
 SourceDeferredConcurrentRefs.Valid(SourceDeferredConcurrentRefs.mkState(SourceSchedulerDeferredLock.sync(SourceDeferredConcurrentRefs.control s)out)(SourceDeferredConcurrentRefs.tree_ref s)(SourceDeferredConcurrentRefs.count_ref s)).
Proof.
 intros Before Run;apply frame;[exact Before|eapply SourceSchedulerDeferredSync.notified;[exact(proj1 Before)|exact Run]|reflexivity|reflexivity].
Qed.
Theorem everyone s:SourceDeferredConcurrentRefs.Valid s->SourceDeferredConcurrentRefs.Valid(SourceDeferredConcurrentRefs.mkState(SourceSchedulerDeferredLock.sync(SourceDeferredConcurrentRefs.control s)(SourceSchedulerMutex.notify_all(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control s))))(SourceDeferredConcurrentRefs.tree_ref s)(SourceDeferredConcurrentRefs.count_ref s)).
Proof. intro Before;apply frame;[exact Before|apply SourceSchedulerDeferredSync.everyone;exact(proj1 Before)|reflexivity|reflexivity]. Qed.
Theorem idle_sync s out:SourceDeferredConcurrentRefs.Valid s->SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control s)=None->SourceSchedulerMutex.Step(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control s))out->
 SourceDeferredConcurrentRefs.Valid(SourceDeferredConcurrentRefs.mkState(SourceSchedulerDeferredLock.sync(SourceDeferredConcurrentRefs.control s)out)(SourceDeferredConcurrentRefs.tree_ref s)(SourceDeferredConcurrentRefs.count_ref s)).
Proof.
 intros Before Empty Run;apply frame;[exact Before|eapply SourceSchedulerDeferredSync.inactive;[exact(proj1 Before)|exact Empty|exact Run]|reflexivity|reflexivity].
Qed.
End SourceDeferredConcurrentControl.
Print Assumptions SourceDeferredConcurrentControl.finished.
Print Assumptions SourceDeferredConcurrentControl.acquired.
