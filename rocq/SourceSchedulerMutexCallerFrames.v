(** A mutex request, acquisition or unlock affects only its caller's
    local phase. Notifications preserve every caller that is not asleep,
    including a queue caller waiting to acquire the mutex. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerMutex.
Unset Implicit Arguments.
Module SourceSchedulerMutexCallerFrames.
Theorem requested s who out:SourceSchedulerMutex.begin who s=Some out->forall observer,observer<>who->
 SourceSchedulerMutex.threads out observer=SourceSchedulerMutex.threads s observer.
Proof.
 unfold SourceSchedulerMutex.begin;destruct(SourceSchedulerMutex.threads s who);try discriminate;intro Run;injection Run as Out;subst out;
 intros observer Different;cbn[SourceSchedulerMutex.local SourceSchedulerMutex.threads];apply SourceSchedulerMutex.other;exact Different.
Qed.
Theorem acquired s who out:SourceSchedulerMutex.acquire who s=Some out->forall observer,observer<>who->
 SourceSchedulerMutex.threads out observer=SourceSchedulerMutex.threads s observer.
Proof.
 unfold SourceSchedulerMutex.acquire;destruct(SourceSchedulerMutex.owner s);destruct(SourceSchedulerMutex.threads s who);try discriminate;intro Run;injection Run as Out;subst out;
 intros observer Different;cbn[SourceSchedulerMutex.claim SourceSchedulerMutex.threads];apply SourceSchedulerMutex.other;exact Different.
Qed.
Theorem unlocked s who out:SourceSchedulerMutex.unlock who s=Some out->forall observer,observer<>who->
 SourceSchedulerMutex.threads out observer=SourceSchedulerMutex.threads s observer.
Proof.
 unfold SourceSchedulerMutex.unlock;destruct(SourceSchedulerMutex.owner s)as[current|];destruct(SourceSchedulerMutex.threads s who);try discriminate;
 destruct(who=?current);try discriminate;intro Run;injection Run as Out;subst out;
 intros observer Different;cbn[SourceSchedulerMutex.leave SourceSchedulerMutex.threads];apply SourceSchedulerMutex.other;exact Different.
Qed.
Theorem woke s sleeper out:SourceSchedulerMutex.wake sleeper s=Some out->forall observer,
 SourceSchedulerMutex.threads s observer<>SourceSchedulerMutex.Sleeping->SourceSchedulerMutex.threads out observer=SourceSchedulerMutex.threads s observer.
Proof.
 unfold SourceSchedulerMutex.wake;destruct(SourceSchedulerMutex.threads s sleeper)eqn:At;try discriminate;intro Run;injection Run as Out;subst out;
 intros observer Awake;cbn[SourceSchedulerMutex.local SourceSchedulerMutex.threads];apply SourceSchedulerMutex.other;intro Same;subst observer;contradiction.
Qed.
Theorem notified_all s observer:SourceSchedulerMutex.threads s observer<>SourceSchedulerMutex.Sleeping->
 SourceSchedulerMutex.threads(SourceSchedulerMutex.notify_all s)observer=SourceSchedulerMutex.threads s observer.
Proof. intro Awake;cbn[SourceSchedulerMutex.notify_all SourceSchedulerMutex.threads];destruct(SourceSchedulerMutex.threads s observer);try reflexivity;contradiction. Qed.
Theorem acquiring s sleeper out observer:SourceSchedulerMutex.wake sleeper s=Some out->SourceSchedulerMutex.threads s observer=SourceSchedulerMutex.Acquiring->
 SourceSchedulerMutex.threads out observer=SourceSchedulerMutex.Acquiring.
Proof. intros Wake Phase;rewrite(woke s sleeper out Wake observer);[exact Phase|rewrite Phase;discriminate]. Qed.
End SourceSchedulerMutexCallerFrames.
Print Assumptions SourceSchedulerMutexCallerFrames.acquiring.
