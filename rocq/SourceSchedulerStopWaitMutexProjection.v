(** Actual mutex ownership projects to the selected worker/notifier
    control certificate, with all other callers represented explicitly.
    Successful primitive results determine both the old and new owner;
    no abstract lock result is supplied as an independent assumption. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerMutex SourceSchedulerIdleMutexFacts SourceSchedulerStopWaitProtocol.
Unset Implicit Arguments.
Module SourceSchedulerStopWaitMutexProjection.
Module M:=SourceSchedulerMutex.
Module F:=SourceSchedulerIdleMutexFacts.
Module C:=SourceSchedulerStopWaitProtocol.
Definition owner worker notifier s:=match M.owner s with
 |None=>C.Free|Some who=>if who=?worker then C.WorkerOwner else if who=?notifier then C.NotifierOwner else C.OtherOwner end.
Theorem free worker notifier s:owner worker notifier s=C.Free<->M.owner s=None.
Proof. unfold owner;destruct(M.owner s)as[who|];[destruct(who=?worker);try(destruct(who=?notifier));split;discriminate|split;reflexivity]. Qed.
Theorem worker_owner worker notifier s:M.owner s=Some worker->owner worker notifier s=C.WorkerOwner.
Proof. intro Own;unfold owner;rewrite Own,Nat.eqb_refl;reflexivity. Qed.
Theorem notifier_owner worker notifier s:worker<>notifier->M.owner s=Some notifier->owner worker notifier s=C.NotifierOwner.
Proof.
 intros Different Own;unfold owner;rewrite Own;assert((notifier=?worker)=false)by(apply Nat.eqb_neq;congruence);rewrite H,Nat.eqb_refl;reflexivity.
Qed.
Theorem other_owner worker notifier who s:who<>worker->who<>notifier->M.owner s=Some who->owner worker notifier s=C.OtherOwner.
Proof. intros Worker Notifier Own;apply Nat.eqb_neq in Worker,Notifier;unfold owner;rewrite Own,Worker,Notifier;reflexivity. Qed.
Theorem requested worker notifier who s out:M.begin who s=Some out->owner worker notifier out=owner worker notifier s.
Proof. intro Call;unfold owner;rewrite(proj1(F.requested who s out Call));reflexivity. Qed.
Theorem worker_acquired worker notifier s out:M.acquire worker s=Some out->
 owner worker notifier s=C.Free /\ owner worker notifier out=C.WorkerOwner /\ M.threads out worker=M.Held.
Proof.
 intro Call;destruct(F.acquired worker s out Call)as[Before[After Held]].
 split;[apply free;exact Before|split;[apply worker_owner;exact After|exact Held]].
Qed.
Theorem notifier_acquired worker notifier s out:worker<>notifier->M.acquire notifier s=Some out->
 owner worker notifier s=C.Free /\ owner worker notifier out=C.NotifierOwner /\ M.threads out notifier=M.Held.
Proof.
 intros Different Call;destruct(F.acquired notifier s out Call)as[Before[After Held]].
 split;[apply free;exact Before|split;[apply notifier_owner;assumption|exact Held]].
Qed.
Theorem wait_owner who s out:M.wait who s=Some out->M.owner s=Some who.
Proof.
 unfold M.wait;destruct(M.owner s)as[current|];destruct(M.threads s who);try discriminate;
 destruct(who=?current)eqn:Equal;try discriminate;intro Call;apply Nat.eqb_eq in Equal;subst current;reflexivity.
Qed.
Theorem unlock_owner who s out:M.unlock who s=Some out->M.owner s=Some who.
Proof.
 unfold M.unlock;destruct(M.owner s)as[current|];destruct(M.threads s who);try discriminate;
 destruct(who=?current)eqn:Equal;try discriminate;intro Call;apply Nat.eqb_eq in Equal;subst current;reflexivity.
Qed.
Theorem worker_waited worker notifier s out:M.wait worker s=Some out->
 owner worker notifier s=C.WorkerOwner /\ owner worker notifier out=C.Free /\ M.threads out worker=M.Sleeping.
Proof.
 intro Call;destruct(F.sleeping worker s out Call)as[Free Sleeping];split;[apply worker_owner;eapply wait_owner;exact Call|split;[apply free;exact Free|exact Sleeping]].
Qed.
Theorem worker_unlocked worker notifier s out:M.unlock worker s=Some out->
 owner worker notifier s=C.WorkerOwner /\ owner worker notifier out=C.Free /\ M.threads out worker=M.Released.
Proof.
 intro Call;destruct(F.unlocked worker s out Call)as[Free Released];split;[apply worker_owner;eapply unlock_owner;exact Call|split;[apply free;exact Free|exact Released]].
Qed.
Theorem notifier_unlocked worker notifier s out:worker<>notifier->M.unlock notifier s=Some out->
 owner worker notifier s=C.NotifierOwner /\ owner worker notifier out=C.Free.
Proof.
 intros Different Call;split;[apply notifier_owner;[exact Different|eapply unlock_owner;exact Call]|apply free;exact(proj1(F.unlocked notifier s out Call))].
Qed.
Theorem notified worker notifier s:owner worker notifier(M.notify_all s)=owner worker notifier s.
Proof. reflexivity. Qed.
End SourceSchedulerStopWaitMutexProjection.
Print Assumptions SourceSchedulerStopWaitMutexProjection.worker_waited.
Print Assumptions SourceSchedulerStopWaitMutexProjection.notifier_unlocked.
