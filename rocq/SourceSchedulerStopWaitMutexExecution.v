(** Literal mutex calls and separate source branch continuations of the
    stop/wait handshake. Environment actions may acquire, release, wait
    and notify, but cannot impersonate either selected caller. *)
From ConLeche Require Import SourceSchedulerMutex SourceSchedulerStopWaitProtocol SourceSchedulerStopWaitState.
Unset Implicit Arguments.
Module SourceSchedulerStopWaitMutexExecution.
Module S:=SourceSchedulerStopWaitState.
Module M:=SourceSchedulerMutex.
Module C:=SourceSchedulerStopWaitProtocol.
Definition notified wp:=match wp with C.Sleeping=>C.Reacquire|phase=>phase end.
Inductive Step(w n:nat):S.State->S.State->Prop:=
 |worker_request:forall s out,S.worker s=C.Acquire->M.begin w(S.mutex s)=Some out->
   Step w n s(S.with_mutex s out(S.worker s)(S.notifier s))
 |worker_acquire:forall s out,S.worker s=C.Acquire->M.acquire w(S.mutex s)=Some out->
   Step w n s(S.with_mutex s out C.ReadStop(S.notifier s))
 |worker_true:forall s,S.worker s=C.ReadTrue->Step w n s(S.next s C.Unlock)
 |worker_false:forall s,S.worker s=C.ReadFalse->Step w n s(S.next s C.ReadCount)
 |worker_wait:forall s out,S.worker s=C.Wait->M.wait w(S.mutex s)=Some out->
   Step w n s(S.with_mutex s out C.Sleeping(S.notifier s))
 |worker_reacquire:forall s out,S.worker s=C.Reacquire->M.acquire w(S.mutex s)=Some out->
   Step w n s(S.with_mutex s out C.Unlock(S.notifier s))
 |worker_unlock:forall s out,S.worker s=C.Unlock->M.unlock w(S.mutex s)=Some out->
   Step w n s(S.with_mutex s out C.Again(S.notifier s))
 |worker_again:forall s,S.worker s=C.Again->Step w n s(S.next s C.Acquire)
 |notifier_request:forall s out,S.notifier s=C.AcquireSignal->M.begin n(S.mutex s)=Some out->
   Step w n s(S.with_mutex s out(S.worker s)(S.notifier s))
 |notifier_acquire:forall s out,S.notifier s=C.AcquireSignal->M.acquire n(S.mutex s)=Some out->
   Step w n s(S.with_mutex s out(S.worker s)C.UnlockSignal)
 |notifier_unlock:forall s out,S.notifier s=C.UnlockSignal->M.unlock n(S.mutex s)=Some out->
   Step w n s(S.with_mutex s out(S.worker s)C.Notify)
 |notifier_notify:forall s,S.notifier s=C.Notify->
   Step w n s(S.with_mutex s(M.notify_all(S.mutex s))(notified(S.worker s))C.Finished)
 |other_request:forall s who out,who<>w->who<>n->M.begin who(S.mutex s)=Some out->
   Step w n s(S.with_mutex s out(S.worker s)(S.notifier s))
 |other_acquire:forall s who out,who<>w->who<>n->M.acquire who(S.mutex s)=Some out->
   Step w n s(S.with_mutex s out(S.worker s)(S.notifier s))
 |other_unlock:forall s who out,who<>w->who<>n->M.unlock who(S.mutex s)=Some out->
   Step w n s(S.with_mutex s out(S.worker s)(S.notifier s))
 |other_wait:forall s who out,who<>w->who<>n->M.wait who(S.mutex s)=Some out->
   Step w n s(S.with_mutex s out(S.worker s)(S.notifier s))
 |worker_wake:forall s out,S.worker s=C.Sleeping->M.wake w(S.mutex s)=Some out->
   Step w n s(S.with_mutex s out C.Reacquire(S.notifier s))
 |other_wake:forall s who out,who<>w->M.wake who(S.mutex s)=Some out->
   Step w n s(S.with_mutex s out(S.worker s)(S.notifier s))
 |other_notify:forall s,Step w n s(S.with_mutex s(M.notify_all(S.mutex s))(notified(S.worker s))(S.notifier s)).
Theorem primitive w n s out:Step w n s out->S.mutex out=S.mutex s \/ M.Step(S.mutex s)(S.mutex out).
Proof.
 intro Run;destruct Run;cbn[S.next S.with_mutex S.mutex];try(left;reflexivity);right.
 - eapply M.request;exact H0.
 - eapply M.lock;exact H0.
 - eapply M.sleep;exact H0.
 - eapply M.lock;exact H0.
 - eapply M.release;exact H0.
 - eapply M.request;exact H0.
 - eapply M.lock;exact H0.
 - eapply M.release;exact H0.
 - constructor.
 - eapply M.request;exact H1.
 - eapply M.lock;exact H1.
 - eapply M.release;exact H1.
 - eapply M.sleep;exact H1.
 - eapply M.notify_one;exact H0.
 - eapply M.notify_one;exact H0.
 - constructor.
Qed.
Theorem resources w n s out:Step w n s out->S.Resources s->S.Resources out.
Proof.
 intros Run[Stop[Count Mutex]];pose proof(primitive _ _ _ _ Run)as Actual.
 assert(Next:M.Valid(S.mutex out)).
 { destruct Actual as[Same|Actual];[rewrite Same;exact Mutex|eapply M.one;eassumption]. }
 destruct Run; (split;[exact Stop|split;[exact Count|exact Next]]).
Qed.
End SourceSchedulerStopWaitMutexExecution.
Print Assumptions SourceSchedulerStopWaitMutexExecution.primitive.
