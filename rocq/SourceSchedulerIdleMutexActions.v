(** Concrete source mutex operations outside queue critical sections.
    Request/acquisition and notifications may overlap queue work; releasing
    or sleeping in an idle section requires no active queue transaction.
    Only the selected caller can change its own acquiring phase. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerMutex SourceSchedulerMutexCallerFrames
 SourceDeferredConcurrentRefs SourceDeferredConcurrentExecution SourceSchedulerDeferredLock.
Unset Implicit Arguments.
Module SourceSchedulerIdleMutexActions.
Inductive Operation:=Request|Acquire|Release|Wait|Wake(sleeper:nat)|NotifyAll.
Definition run operation who mutex:=match operation with
 |Request=>SourceSchedulerMutex.begin who mutex|Acquire=>SourceSchedulerMutex.acquire who mutex|Release=>SourceSchedulerMutex.unlock who mutex
 |Wait=>SourceSchedulerMutex.wait who mutex|Wake sleeper=>SourceSchedulerMutex.wake sleeper mutex|NotifyAll=>Some(SourceSchedulerMutex.notify_all mutex)end.
Definition Allowed operation s:Prop:=match operation with
 |Release|Wait=>SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control s)=None|_=>True end.
Definition replace s mutex:=SourceDeferredConcurrentRefs.mkState(SourceSchedulerDeferredLock.sync(SourceDeferredConcurrentRefs.control s)mutex)(SourceDeferredConcurrentRefs.tree_ref s)(SourceDeferredConcurrentRefs.count_ref s).
Theorem raw operation who s mutex:Allowed operation s->run operation who(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control s))=Some mutex->SourceDeferredConcurrentExecution.Step s(replace s mutex).
Proof.
 destruct operation;intros Allowed Run.
 - eapply SourceDeferredConcurrentExecution.request;exact Run.
 - eapply SourceDeferredConcurrentExecution.acquire;exact Run.
 - apply SourceDeferredConcurrentExecution.idle_sync;[exact Allowed|eapply SourceSchedulerMutex.release;exact Run].
 - apply SourceDeferredConcurrentExecution.idle_sync;[exact Allowed|eapply SourceSchedulerMutex.sleep;exact Run].
 - eapply SourceDeferredConcurrentExecution.notify;exact Run.
 - injection Run as Equal;subst mutex;apply SourceDeferredConcurrentExecution.notify_all.
Qed.
Theorem waiting_other s who out:SourceSchedulerMutex.wait who s=Some out->forall observer,observer<>who->SourceSchedulerMutex.threads out observer=SourceSchedulerMutex.threads s observer.
Proof.
 unfold SourceSchedulerMutex.wait;destruct(SourceSchedulerMutex.owner s)as[current|];destruct(SourceSchedulerMutex.threads s who);try discriminate;
 destruct(who=?current);try discriminate;intro Run;injection Run as Out;subst out;
 intros observer Different;cbn[SourceSchedulerMutex.leave SourceSchedulerMutex.threads];apply SourceSchedulerMutex.other;exact Different.
Qed.
Theorem acquiring operation who s out observer:observer<>who->run operation who s=Some out->
 SourceSchedulerMutex.threads s observer=SourceSchedulerMutex.Acquiring->SourceSchedulerMutex.threads out observer=SourceSchedulerMutex.Acquiring.
Proof.
 intros Different Run Before;destruct operation.
 - rewrite(SourceSchedulerMutexCallerFrames.requested s who out Run observer Different);exact Before.
 - rewrite(SourceSchedulerMutexCallerFrames.acquired s who out Run observer Different);exact Before.
 - rewrite(SourceSchedulerMutexCallerFrames.unlocked s who out Run observer Different);exact Before.
 - rewrite(waiting_other s who out Run observer Different);exact Before.
 - exact(SourceSchedulerMutexCallerFrames.acquiring s sleeper out observer Run Before).
 - injection Run as Equal;subst out;rewrite SourceSchedulerMutexCallerFrames.notified_all;[exact Before|rewrite Before;discriminate].
Qed.
Theorem other_awake operation who s out observer:observer<>who->run operation who s=Some out->
 SourceSchedulerMutex.threads s observer<>SourceSchedulerMutex.Sleeping->SourceSchedulerMutex.threads out observer=SourceSchedulerMutex.threads s observer.
Proof.
 intros Different Run Awake;destruct operation.
 - exact(SourceSchedulerMutexCallerFrames.requested s who out Run observer Different).
 - exact(SourceSchedulerMutexCallerFrames.acquired s who out Run observer Different).
 - exact(SourceSchedulerMutexCallerFrames.unlocked s who out Run observer Different).
 - exact(waiting_other s who out Run observer Different).
 - exact(SourceSchedulerMutexCallerFrames.woke s sleeper out Run observer Awake).
 - injection Run as Equal;subst out;apply SourceSchedulerMutexCallerFrames.notified_all;exact Awake.
Qed.
End SourceSchedulerIdleMutexActions.
Print Assumptions SourceSchedulerIdleMutexActions.raw.
Print Assumptions SourceSchedulerIdleMutexActions.acquiring.
