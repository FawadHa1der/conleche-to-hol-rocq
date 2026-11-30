(** Actual commit-lock operations used by waitDone. Sleep releases the
    mutex and records a real sleeper; resume requires a real wake phase
    and available mutex. No wake or fairness is invented. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerMutex SourceSchedulerMutexFinite SourceCommitSignalMutex.
Unset Implicit Arguments.
Module SourceCommitMutexCalls.
Definition Lock who s out:=exists requested,SourceSchedulerMutex.begin who s=Some requested /\ SourceSchedulerMutex.acquire who requested=Some out.
Definition Held who s:=SourceSchedulerMutex.owner s=Some who /\ SourceSchedulerMutex.threads s who=SourceSchedulerMutex.Held.
Theorem lock_actual who s out:Lock who s out->SourceSchedulerMutex.Runs s out.
Proof.
 intros(requested & Begin & Acquire);eapply SourceSchedulerMutex.more;[eapply SourceSchedulerMutex.request;exact Begin|eapply SourceSchedulerMutex.more;[eapply SourceSchedulerMutex.lock;exact Acquire|constructor]].
Qed.
Theorem lock who s:SourceSchedulerMutex.Valid s->SourceSchedulerMutexFinite.Good s->SourceCommitSignalMutex.Free who s->SourceSchedulerMutex.owner s=None->exists out,
 Lock who s out /\ SourceSchedulerMutex.Valid out /\ SourceSchedulerMutexFinite.Good out /\ Held who out.
Proof.
 intros Valid Finite Ready Owner.
 set(requested:=SourceSchedulerMutex.local s who SourceSchedulerMutex.Acquiring).
 assert(Begin:SourceSchedulerMutex.begin who s=Some requested)by(unfold SourceSchedulerMutex.begin;destruct Ready as[Idle|Released];rewrite Idle||rewrite Released;reflexivity).
 set(out:=SourceSchedulerMutex.claim requested who).
 assert(Acquire:SourceSchedulerMutex.acquire who requested=Some out).
 { unfold SourceSchedulerMutex.acquire,requested,SourceSchedulerMutex.local;cbn[SourceSchedulerMutex.owner SourceSchedulerMutex.threads];rewrite SourceSchedulerMutex.same,Owner;reflexivity. }
 assert(Call:Lock who s out)by(exists requested;split;assumption).
 exists out;split;[exact Call|split;[eapply SourceSchedulerMutex.preserved;[eapply lock_actual;exact Call|exact Valid]|split]].
 - eapply SourceSchedulerMutexFinite.history;[eapply lock_actual;exact Call|exact Finite].
 - split;[reflexivity|unfold out,SourceSchedulerMutex.claim;cbn[SourceSchedulerMutex.threads];apply SourceSchedulerMutex.same].
Qed.
Theorem unlock who s:SourceSchedulerMutex.Valid s->SourceSchedulerMutexFinite.Good s->Held who s->exists out,
 SourceSchedulerMutex.unlock who s=Some out /\ SourceSchedulerMutex.Valid out /\ SourceSchedulerMutexFinite.Good out /\
 SourceSchedulerMutex.owner out=None /\ SourceCommitSignalMutex.Free who out.
Proof.
 intros Valid Finite[Owner Thread];set(out:=SourceSchedulerMutex.leave s who SourceSchedulerMutex.Released).
 assert(Call:SourceSchedulerMutex.unlock who s=Some out)by(unfold SourceSchedulerMutex.unlock;rewrite Owner,Thread,Nat.eqb_refl;reflexivity).
 exists out;split;[exact Call|split;[eapply SourceSchedulerMutex.unlocked;[exact Valid|exact Call]|split]].
 - eapply SourceSchedulerMutexFinite.one;[eapply SourceSchedulerMutex.release;exact Call|exact Finite].
 - split;[reflexivity|right;unfold out,SourceSchedulerMutex.leave;cbn[SourceSchedulerMutex.threads];apply SourceSchedulerMutex.same].
Qed.
Theorem sleep who s:SourceSchedulerMutex.Valid s->SourceSchedulerMutexFinite.Good s->Held who s->exists out,
 SourceSchedulerMutex.wait who s=Some out /\ SourceSchedulerMutex.Valid out /\ SourceSchedulerMutexFinite.Good out /\
 SourceSchedulerMutex.owner out=None /\ SourceSchedulerMutex.threads out who=SourceSchedulerMutex.Sleeping.
Proof.
 intros Valid Finite[Owner Thread];set(out:=SourceSchedulerMutex.leave s who SourceSchedulerMutex.Sleeping).
 assert(Call:SourceSchedulerMutex.wait who s=Some out)by(unfold SourceSchedulerMutex.wait;rewrite Owner,Thread,Nat.eqb_refl;reflexivity).
 destruct(SourceSchedulerMutex.waited who s out Valid Call)as(After & Unowned & Sleeping).
 exists out;split;[exact Call|split;[exact After|split;[eapply SourceSchedulerMutexFinite.one;[eapply SourceSchedulerMutex.sleep;exact Call|exact Finite]|split;assumption]]].
Qed.
Theorem resume who s:SourceSchedulerMutex.Valid s->SourceSchedulerMutexFinite.Good s->SourceSchedulerMutex.owner s=None->
 SourceSchedulerMutex.threads s who=SourceSchedulerMutex.Reacquiring->exists out,
 SourceSchedulerMutex.acquire who s=Some out /\ SourceSchedulerMutex.Valid out /\ SourceSchedulerMutexFinite.Good out /\ Held who out.
Proof.
 intros Valid Finite Owner Thread;set(out:=SourceSchedulerMutex.claim s who).
 assert(Call:SourceSchedulerMutex.acquire who s=Some out)by(unfold SourceSchedulerMutex.acquire;rewrite Owner,Thread;reflexivity).
 exists out;split;[exact Call|split;[eapply SourceSchedulerMutex.acquired;[exact Valid|exact Call]|split]].
 - eapply SourceSchedulerMutexFinite.one;[eapply SourceSchedulerMutex.lock;exact Call|exact Finite].
 - split;[reflexivity|unfold out,SourceSchedulerMutex.claim;cbn[SourceSchedulerMutex.threads];apply SourceSchedulerMutex.same].
Qed.
End SourceCommitMutexCalls.
Print Assumptions SourceCommitMutexCalls.lock.
Print Assumptions SourceCommitMutexCalls.sleep.
