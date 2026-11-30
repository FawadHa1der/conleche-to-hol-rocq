(** A real installer lock/unlock/notifyOne can wake the commit caller
    already sleeping on the commit mutex. The notification selects an
    actual sleeper, and awakening still leaves reacquisition outstanding. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceCommitMutexCalls SourceCommitSignalMutex SourceSchedulerMutex
 SourceSchedulerMutexFinite SourceSchedulerMutexCallerFrames.
Unset Implicit Arguments.
Module SourceCommitSignalWake.
Module M:=SourceSchedulerMutex.
Theorem complete who sleeper s:M.Valid s->SourceSchedulerMutexFinite.Good s->SourceCommitSignalMutex.Free who s->
 M.owner s=None->M.threads s sleeper=M.Sleeping->exists out,
 SourceCommitSignalMutex.Run who s out /\ M.Valid out /\ SourceSchedulerMutexFinite.Good out /\
 M.owner out=None /\ M.threads out sleeper=M.Reacquiring /\ SourceCommitSignalMutex.Free who out.
Proof.
 intros Valid Finite Free Owner Sleeping.
 assert(Different:sleeper<>who).
 { intro Equal;subst sleeper;destruct Free as[Idle|Released];rewrite Sleeping in Idle||rewrite Sleeping in Released;discriminate. }
 destruct(SourceCommitMutexCalls.lock who s Valid Finite Free Owner)as(locked & Lock & LockedValid & LockedFinite & Held).
 destruct(SourceCommitMutexCalls.unlock who locked LockedValid LockedFinite Held)as(unlocked & Unlock & UnlockedValid & UnlockedFinite & UnlockedOwner & UnlockedFree).
 destruct Lock as(requested & Begin & Acquire).
 assert(Still:M.threads unlocked sleeper=M.Sleeping).
 { rewrite(SourceSchedulerMutexCallerFrames.unlocked locked who unlocked Unlock sleeper Different),
   (SourceSchedulerMutexCallerFrames.acquired requested who locked Acquire sleeper Different),
   (SourceSchedulerMutexCallerFrames.requested s who requested Begin sleeper Different);exact Sleeping. }
 set(out:=M.local unlocked sleeper M.Reacquiring).
 assert(Wake:M.wake sleeper unlocked=Some out)by(unfold M.wake;rewrite Still;reflexivity).
 destruct(M.awakened sleeper unlocked out UnlockedValid Wake)as(After & OutOwner & Reacquiring).
 exists out;split.
 - exists requested,locked,unlocked;split;[exact Begin|split;[exact Acquire|split;[exact Unlock|eapply SourceCommitSignalMutex.woken;exact Wake]]].
 - split;[exact After|split].
   + eapply SourceSchedulerMutexFinite.one;[eapply M.notify_one;exact Wake|exact UnlockedFinite].
   + split;[rewrite OutOwner;exact UnlockedOwner|split;[exact Reacquiring|]].
     unfold SourceCommitSignalMutex.Free;rewrite(SourceSchedulerMutexCallerFrames.woke unlocked sleeper out Wake who).
     * exact UnlockedFree.
     * destruct UnlockedFree as[Idle|Released];rewrite Idle||rewrite Released;discriminate.
Qed.
End SourceCommitSignalWake.
Print Assumptions SourceCommitSignalWake.complete.
