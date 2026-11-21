(** Deferred reference and transaction execution projects to the actual
    mutex primitive history. Reference releases and transaction setup do
    not create mutex callers; finite support therefore follows from the
    initialized execution rather than a separate notification assumption. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceDeferredConcurrentExecution SourceDeferredConcurrentRefs
 SourceSchedulerDeferredLock SourceSchedulerMutex SourceSchedulerMutexFinite SourceDeferredCriticalStages SourceTypedRefProtocol.
Unset Implicit Arguments.
Module SourceDeferredMutexProjection.
Lemma advanced who s out:SourceSchedulerDeferredLock.advance who s=Some out->
 SourceSchedulerDeferredLock.mutex out=SourceSchedulerDeferredLock.mutex s.
Proof.
 unfold SourceSchedulerDeferredLock.advance;destruct(SourceSchedulerDeferredLock.active s)as[current|];[|discriminate].
 destruct(who=?current);[|discriminate];destruct(SourceDeferredCriticalStages.tick(SourceSchedulerDeferredLock.queue s));[|discriminate].
 intro Run;injection Run as Out;subst out;reflexivity.
Qed.
Lemma tree_observed s raw event out:SourceDeferredConcurrentRefs.observe_tree s raw event=Some out->
 SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control out)=SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control s).
Proof.
 unfold SourceDeferredConcurrentRefs.observe_tree;destruct event as[|who value|who old answer value|who old value];
 try(intro Run;injection Run as Out;subst out;reflexivity).
 destruct(SourceSchedulerDeferredLock.advance who(SourceDeferredConcurrentRefs.control s))as[next|]eqn:Advance;[|discriminate].
 intro Run;injection Run as Out;subst out;exact(advanced who _ next Advance).
Qed.
Lemma count_observed s raw event out:SourceDeferredConcurrentRefs.observe_count s raw event=Some out->
 SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control out)=SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control s).
Proof.
 unfold SourceDeferredConcurrentRefs.observe_count;destruct event as[|who value|who old answer value|who old value];
 try(intro Run;injection Run as Out;subst out;reflexivity).
 destruct(SourceSchedulerDeferredLock.advance who(SourceDeferredConcurrentRefs.control s))as[next|]eqn:Advance;[|discriminate].
 intro Run;injection Run as Out;subst out;exact(advanced who _ next Advance).
Qed.
Definition mutex s:=SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control s).
Theorem one s out:SourceDeferredConcurrentExecution.Step s out->SourceSchedulerMutex.Runs(mutex s)(mutex out).
Proof.
 intro Run;destruct Run as[s owner raw Call|s owner f raw Permit Call|s owner f raw Permit Call|
 s owner raw event out Tick Observe|s owner raw event out Tick Observe|s owner records Empty Own Fresh|
 s owner Empty Own|s owner out Finish|s owner out Request|s owner out Acquire|s owner out Notify|s|s out Empty Sync].
 - constructor.
 - constructor.
 - constructor.
 - unfold mutex;rewrite(tree_observed s raw event out Observe);constructor.
 - unfold mutex;rewrite(count_observed s raw event out Observe);constructor.
 - constructor.
 - constructor.
 - unfold SourceSchedulerDeferredLock.finish in Finish.
   destruct(SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control s))as[current|];
   destruct(SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control s)));try discriminate.
   destruct(owner=?current);[|discriminate].
   fold(mutex s)in Finish;destruct(SourceSchedulerMutex.unlock owner(mutex s))as[next|]eqn:Unlock;[|discriminate].
   injection Finish as Out;subst out;eapply SourceSchedulerMutex.more;[eapply SourceSchedulerMutex.release;exact Unlock|constructor].
 - eapply SourceSchedulerMutex.more;[eapply SourceSchedulerMutex.request;exact Request|constructor].
 - eapply SourceSchedulerMutex.more;[eapply SourceSchedulerMutex.lock;exact Acquire|constructor].
 - eapply SourceSchedulerMutex.more;[eapply SourceSchedulerMutex.notify_one;exact Notify|constructor].
 - eapply SourceSchedulerMutex.more;[apply SourceSchedulerMutex.notify_everyone|constructor].
 - eapply SourceSchedulerMutex.more;[exact Sync|constructor].
Qed.
Lemma append s mid out:SourceSchedulerMutex.Runs s mid->SourceSchedulerMutex.Runs mid out->SourceSchedulerMutex.Runs s out.
Proof. intro Run;induction Run;intro Tail;[exact Tail|eapply SourceSchedulerMutex.more;[exact H|apply IHRun;exact Tail]]. Qed.
Theorem history s out:SourceDeferredConcurrentExecution.Runs s out->SourceSchedulerMutex.Runs(mutex s)(mutex out).
Proof. intro Run;induction Run;[constructor|eapply append;[apply one;exact H|exact IHRun]]. Qed.
Theorem finite s out:SourceDeferredConcurrentExecution.Runs s out->SourceSchedulerMutexFinite.Good(mutex s)->SourceSchedulerMutexFinite.Good(mutex out).
Proof. intros Run Before;eapply SourceSchedulerMutexFinite.history;[exact(history s out Run)|exact Before]. Qed.
Theorem initialized out:SourceDeferredConcurrentExecution.Runs SourceDeferredConcurrentRefs.initial out->SourceSchedulerMutexFinite.Good(mutex out).
Proof. intro Run;eapply finite;[exact Run|apply SourceSchedulerMutexFinite.initialized]. Qed.
End SourceDeferredMutexProjection.
Print Assumptions SourceDeferredMutexProjection.initialized.
