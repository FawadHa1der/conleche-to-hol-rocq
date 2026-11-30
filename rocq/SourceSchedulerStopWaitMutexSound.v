(** Every concrete mutex action projects to the checked finite control.
    In particular, the stop notifier cannot pass its lock until a worker
    holding an older false reply has released it, including by waiting. *)
From ConLeche Require Import SourceSchedulerMutex SourceSchedulerIdleMutexFacts
 SourceSchedulerStopWaitProtocol SourceSchedulerStopWaitState
 SourceSchedulerStopWaitMutexProjection SourceSchedulerStopWaitMutexExecution.
Unset Implicit Arguments.
Module SourceSchedulerStopWaitMutexSound.
Module S:=SourceSchedulerStopWaitState.
Module E:=SourceSchedulerStopWaitMutexExecution.
Module M:=SourceSchedulerMutex.
Module F:=SourceSchedulerIdleMutexFacts.
Module C:=SourceSchedulerStopWaitProtocol.
Module MP:=SourceSchedulerStopWaitMutexProjection.
Ltac projected:=unfold S.project;cbn[S.next S.with_mutex S.flag S.mutex S.worker S.notifier C.stopped C.owner C.worker C.notifier].
Theorem projection w n s out:w<>n->E.Step w n s out->S.Resources s->S.Edge(S.project w n s)(S.project w n out).
Proof.
 intros Different Run;destruct Run;intros[_[_ Valid]];unfold S.Edge.
 - left;projected;rewrite(MP.requested w n w _ _ H0);reflexivity.
 - destruct(MP.worker_acquired w n _ _ H0)as[Before[After Held]].
   right;exists(C.WorkerStep false);unfold C.tick;projected;rewrite H,Before,After;reflexivity.
 - right;exists(C.WorkerStep false);unfold C.tick;projected;rewrite H;reflexivity.
 - right;exists(C.WorkerStep false);unfold C.tick;projected;rewrite H;reflexivity.
 - destruct(MP.worker_waited w n _ _ H0)as[Before[After Sleeping]].
   right;exists(C.WorkerStep false);unfold C.tick;projected;rewrite H,Before,After;reflexivity.
 - destruct(MP.worker_acquired w n _ _ H0)as[Before[After Held]].
   right;exists(C.WorkerStep false);unfold C.tick;projected;rewrite H,Before,After;reflexivity.
 - destruct(MP.worker_unlocked w n _ _ H0)as[Before[After Released]].
   right;exists(C.WorkerStep false);unfold C.tick;projected;rewrite H,Before,After;reflexivity.
 - right;exists(C.WorkerStep false);unfold C.tick;projected;rewrite H;reflexivity.
 - left;projected;rewrite(MP.requested w n n _ _ H0);reflexivity.
 - destruct(MP.notifier_acquired w n _ _ Different H0)as[Before[After Held]].
   right;exists C.NotifierStep;unfold C.tick;projected;rewrite H,Before,After;reflexivity.
 - destruct(MP.notifier_unlocked w n _ _ Different H0)as[Before After].
   right;exists C.NotifierStep;unfold C.tick;projected;rewrite H,Before,After;reflexivity.
 - right;exists C.NotifierStep;unfold C.tick;projected;rewrite H;destruct(S.worker s);reflexivity.
 - left;projected;rewrite(MP.requested w n who _ _ H1);reflexivity.
 - destruct(F.acquired who _ _ H1)as[Before[After Held]].
   apply(MP.free w n)in Before;apply(MP.other_owner w n who _ H H0)in After.
   right;exists C.OtherAcquire;unfold C.tick;projected;rewrite Before,After;reflexivity.
 - pose proof(MP.unlock_owner who _ _ H1)as Before;pose proof(proj1(F.unlocked who _ _ H1))as After.
   apply(MP.other_owner w n who _ H H0)in Before;apply(MP.free w n)in After.
   right;exists C.OtherRelease;unfold C.tick;projected;rewrite Before,After;reflexivity.
 - pose proof(MP.wait_owner who _ _ H1)as Before;pose proof(proj1(F.sleeping who _ _ H1))as After.
   apply(MP.other_owner w n who _ H H0)in Before;apply(MP.free w n)in After.
   right;exists C.OtherRelease;unfold C.tick;projected;rewrite Before,After;reflexivity.
 - pose proof(proj1(proj2(M.awakened w _ _ Valid H0)))as Owner.
   assert(Same:MP.owner w n out=MP.owner w n(S.mutex s))by(unfold MP.owner;rewrite Owner;reflexivity).
   right;exists C.Spurious;unfold C.tick;projected;rewrite H,Same;reflexivity.
 - pose proof(proj1(proj2(M.awakened who _ _ Valid H0)))as Owner.
   left;projected;unfold MP.owner;rewrite Owner;reflexivity.
 - destruct(S.worker s)eqn:Phase;try(left;projected;rewrite Phase;reflexivity).
   right;exists C.Spurious;unfold C.tick;projected;rewrite Phase;reflexivity.
Qed.
End SourceSchedulerStopWaitMutexSound.
Print Assumptions SourceSchedulerStopWaitMutexSound.projection.
