(** Actual mutex requests and notifications preserve an in-flight
    deferred transaction. Competing acquisitions are blocked while it
    owns the mutex. No owner-preservation premise is supplied by callers. *)
From ConLeche Require Import SourceSchedulerMutex SourceSchedulerDeferredLock.
Unset Implicit Arguments.
Module SourceSchedulerDeferredSync.
Lemma begin_owner who s out:SourceSchedulerMutex.begin who s=Some out->
 SourceSchedulerMutex.owner out=SourceSchedulerMutex.owner s.
Proof.
 unfold SourceSchedulerMutex.begin;destruct(SourceSchedulerMutex.threads s who);try discriminate;
 intro Run;injection Run as Out;subst out;reflexivity.
Qed.
Lemma acquire_free who s out:SourceSchedulerMutex.acquire who s=Some out->SourceSchedulerMutex.owner s=None.
Proof.
 unfold SourceSchedulerMutex.acquire;destruct(SourceSchedulerMutex.owner s);destruct(SourceSchedulerMutex.threads s who);intro Run;discriminate||reflexivity.
Qed.
Theorem requested who s out:SourceSchedulerDeferredLock.Valid s->
 SourceSchedulerMutex.begin who(SourceSchedulerDeferredLock.mutex s)=Some out->
 SourceSchedulerDeferredLock.Valid(SourceSchedulerDeferredLock.sync s out).
Proof.
 intros Before Run;eapply SourceSchedulerDeferredLock.synced;[exact Before|eapply SourceSchedulerMutex.request;exact Run|].
 intros owner Active;rewrite(begin_owner who _ _ Run).
 pose proof(proj2(proj2 Before))as Status;rewrite Active in Status;exact Status.
Qed.
Theorem acquired who s out:SourceSchedulerDeferredLock.Valid s->
 SourceSchedulerMutex.acquire who(SourceSchedulerDeferredLock.mutex s)=Some out->
 SourceSchedulerDeferredLock.Valid(SourceSchedulerDeferredLock.sync s out).
Proof.
 intros Before Run;eapply SourceSchedulerDeferredLock.synced;[exact Before|eapply SourceSchedulerMutex.lock;exact Run|].
 intros owner Active;pose proof(proj2(proj2 Before))as Status;rewrite Active in Status.
 rewrite(acquire_free who _ _ Run)in Status;discriminate.
Qed.
Theorem notified who s out:SourceSchedulerDeferredLock.Valid s->
 SourceSchedulerMutex.wake who(SourceSchedulerDeferredLock.mutex s)=Some out->
 SourceSchedulerDeferredLock.Valid(SourceSchedulerDeferredLock.sync s out).
Proof.
 intros Before Run;eapply SourceSchedulerDeferredLock.synced;[exact Before|eapply SourceSchedulerMutex.notify_one;exact Run|].
 intros owner Active;destruct(SourceSchedulerMutex.awakened who _ _ (proj1 Before)Run)as[_[Same _]];rewrite Same.
 pose proof(proj2(proj2 Before))as Status;rewrite Active in Status;exact Status.
Qed.
Theorem everyone s:SourceSchedulerDeferredLock.Valid s->
 SourceSchedulerDeferredLock.Valid(SourceSchedulerDeferredLock.sync s(SourceSchedulerMutex.notify_all(SourceSchedulerDeferredLock.mutex s))).
Proof.
 intro Before;eapply SourceSchedulerDeferredLock.synced;[exact Before|constructor|].
 intros owner Active;cbn[SourceSchedulerMutex.notify_all SourceSchedulerMutex.owner].
 pose proof(proj2(proj2 Before))as Status;rewrite Active in Status;exact Status.
Qed.
Theorem inactive s out:SourceSchedulerDeferredLock.Valid s->SourceSchedulerDeferredLock.active s=None->
 SourceSchedulerMutex.Step(SourceSchedulerDeferredLock.mutex s)out->SourceSchedulerDeferredLock.Valid(SourceSchedulerDeferredLock.sync s out).
Proof.
 intros Before Empty Run;eapply SourceSchedulerDeferredLock.synced;[exact Before|exact Run|intros owner Active;rewrite Empty in Active;discriminate].
Qed.
Theorem competition_blocked s owner other:SourceSchedulerDeferredLock.Valid s->SourceSchedulerDeferredLock.active s=Some owner->
 SourceSchedulerMutex.acquire other(SourceSchedulerDeferredLock.mutex s)=None.
Proof.
 intros Before Active;pose proof(proj2(proj2 Before))as Status;rewrite Active in Status.
 unfold SourceSchedulerMutex.acquire;rewrite Status;destruct(SourceSchedulerMutex.threads(SourceSchedulerDeferredLock.mutex s)other);reflexivity.
Qed.
End SourceSchedulerDeferredSync.
Print Assumptions SourceSchedulerDeferredSync.requested.
Print Assumptions SourceSchedulerDeferredSync.competition_blocked.
