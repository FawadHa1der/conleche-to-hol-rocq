(** The installer handshake's empty lock/unlock followed by notifyOne.
    Notification wakes an actual sleeper, or has a proved empty wait set.
    The construction requires the mutex to be available at acquisition;
    it makes no fairness claim about a competing holder. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerMutex SourceSchedulerMutexFinite SourceSchedulerMutexCallerFrames.
Unset Implicit Arguments.
Module SourceCommitSignalMutex.
Module M:=SourceSchedulerMutex.
Definition Free who s:=M.threads s who=M.Idle \/ M.threads s who=M.Released.
Inductive Notified:M.State->M.State->Prop:=
 |woken:forall s who out,M.wake who s=Some out->Notified s out
 |empty:forall s,(forall who,M.threads s who<>M.Sleeping)->Notified s s.
Definition Run who s out:=exists requested locked unlocked,
 M.begin who s=Some requested /\ M.acquire who requested=Some locked /\
 M.unlock who locked=Some unlocked /\ Notified unlocked out.
Theorem actual who s out:Run who s out->M.Runs s out.
Proof.
 intros(requested & locked & unlocked & Begin & Lock & Unlock & Notify).
 eapply M.more;[eapply M.request;exact Begin|eapply M.more;[eapply M.lock;exact Lock|eapply M.more;[eapply M.release;exact Unlock|]]].
 destruct Notify;[eapply M.more;[eapply M.notify_one;exact H|constructor]|eapply M.more;[apply M.notify_empty;exact H|constructor]].
Qed.
Theorem complete who s:M.Valid s->SourceSchedulerMutexFinite.Good s->Free who s->M.owner s=None->exists out,
 Run who s out /\ M.Valid out /\ SourceSchedulerMutexFinite.Good out /\ M.owner out=None /\ M.threads out who=M.Released.
Proof.
 intros Valid Finite Ready Owner.
 set(requested:=M.local s who M.Acquiring).
 assert(Begin:M.begin who s=Some requested)by(unfold M.begin;destruct Ready as[Idle|Released];rewrite Idle||rewrite Released;reflexivity).
 set(locked:=M.claim requested who).
 assert(Lock:M.acquire who requested=Some locked).
 { unfold M.acquire,requested,M.local;cbn[M.owner M.threads];rewrite M.same,Owner;reflexivity. }
 set(unlocked:=M.leave locked who M.Released).
 assert(Unlock:M.unlock who locked=Some unlocked).
 { unfold M.unlock,locked,M.claim;cbn[M.owner M.threads];rewrite M.same,Nat.eqb_refl;reflexivity. }
 assert(Prefix:M.Runs s unlocked)by(eapply M.more;[eapply M.request;exact Begin|eapply M.more;[eapply M.lock;exact Lock|eapply M.more;[eapply M.release;exact Unlock|constructor]]]).
 pose proof(M.preserved s unlocked Prefix Valid)as UnlockedValid.
 pose proof(SourceSchedulerMutexFinite.history s unlocked Prefix Finite)as UnlockedFinite.
 assert(Released:M.threads unlocked who=M.Released)by(unfold unlocked,M.leave;cbn[M.threads];apply M.same).
 destruct(SourceSchedulerMutexFinite.notify unlocked UnlockedFinite)as[(sleeper & out & Wake)|Empty].
 - assert(Notify:Notified unlocked out)by(eapply woken;exact Wake).
   assert(Whole:Run who s out)by(exists requested,locked,unlocked;split;[exact Begin|split;[exact Lock|split;assumption]]).
   exists out;split;[exact Whole|split;[eapply M.preserved;[exact(actual who s out Whole)|exact Valid]|split]].
   + eapply SourceSchedulerMutexFinite.history;[exact(actual who s out Whole)|exact Finite].
   + split;[rewrite(proj1(proj2(M.awakened sleeper unlocked out UnlockedValid Wake)));reflexivity|].
     rewrite(SourceSchedulerMutexCallerFrames.woke unlocked sleeper out Wake who);[exact Released|rewrite Released;discriminate].
 - exists unlocked;split;[exists requested,locked,unlocked;split;[exact Begin|split;[exact Lock|split;[exact Unlock|apply empty;exact Empty]]]|].
   split;[exact UnlockedValid|split;[exact UnlockedFinite|split;[reflexivity|exact Released]]].
Qed.
End SourceCommitSignalMutex.
Print Assumptions SourceCommitSignalMutex.complete.
