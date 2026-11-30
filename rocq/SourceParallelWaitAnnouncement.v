(** Actual announcement and incomplete loop iteration establish the
    physical commitWait value and released sleeping mutex used by the
    installer's notification. These facts follow from source operations. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import Syntax SourceParallelInstallBody SourceParallelWaitAnnounce SourceParallelWaitIteration
 SourceParallelWaitMutex SourceTypedRefProtocol SourceTypedRefSwapCall SourceSchedulerMutex.
Unset Implicit Arguments.
Module SourceParallelWaitAnnouncement.
Theorem announced who key s time out:SourceParallelWaitAnnounce.Run who key s time out->
 SourceTypedRefProtocol.cell(SourceParallelInstallBody.waiting out)=Some(S key).
Proof. intros(Clock & events & old & (mid & Invoke & Ticks & Cell & Reply) & Rest);exact Cell. Qed.
Section Program.
Variables(ds:list Declaration)(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem slept who key s countersBefore t0 t1 out countersAfter:
 SourceParallelWaitIteration.Call ds hash base gate jobs who key s countersBefore t0 t1 out countersAfter SourceParallelWaitIteration.Sleeping->
 SourceParallelInstallBody.waiting out=SourceParallelInstallBody.waiting s /\
 SourceSchedulerMutex.owner(SourceParallelInstallBody.mutex out)=None /\
 SourceSchedulerMutex.threads(SourceParallelInstallBody.mutex out)who=SourceSchedulerMutex.Sleeping.
Proof.
 intros(observed & answer & Read & Result & Promises & Waiting & Mutex & Branch).
 destruct answer as[packet|];[destruct Branch as[Finish Impossible];discriminate|].
 destruct Branch as(Wait & Frame & Counters & ResultEq);destruct Frame as(SamePromises & SameScheduler & SameWaiting).
 split;[rewrite SameWaiting;exact Waiting|].
 unfold SourceSchedulerMutex.wait in Wait.
 destruct(SourceSchedulerMutex.owner(SourceParallelInstallBody.mutex observed))as[owner|];[|discriminate].
 destruct(SourceSchedulerMutex.threads(SourceParallelInstallBody.mutex observed)who);try discriminate.
 destruct(who=?owner);[|discriminate];injection Wait as Equal;rewrite<-Equal.
 split;[reflexivity|cbn[SourceSchedulerMutex.leave SourceSchedulerMutex.threads];apply SourceSchedulerMutex.same].
Qed.
Theorem announced_sleep who key start time locked countersBefore t1 sleeping countersAfter:
 SourceParallelWaitAnnounce.Run who key start time locked->
 SourceParallelWaitIteration.Call ds hash base gate jobs who key locked countersBefore time t1 sleeping countersAfter SourceParallelWaitIteration.Sleeping->
 SourceTypedRefProtocol.cell(SourceParallelInstallBody.waiting sleeping)=Some(S key) /\
 SourceSchedulerMutex.owner(SourceParallelInstallBody.mutex sleeping)=None /\
 SourceSchedulerMutex.threads(SourceParallelInstallBody.mutex sleeping)who=SourceSchedulerMutex.Sleeping.
Proof.
 intros Announce Sleep;destruct(slept who key locked countersBefore time t1 sleeping countersAfter Sleep)as[Waiting Rest].
 split;[rewrite Waiting;exact(announced who key start time locked Announce)|exact Rest].
Qed.
End Program.
End SourceParallelWaitAnnouncement.
Print Assumptions SourceParallelWaitAnnouncement.announced_sleep.
