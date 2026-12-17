(** Exact limitation of the present suffix. The older PopRunning PC may
    take physical count ticks, but no rule in this particular suffix
    finishes its queue critical section. This is not a deadlock claim
    about the source program or its full worker relation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceParallelWorkerStopContention
 SourceParallelWorkerStopTicks SourceParallelWorkerStopCountRelease
 SourceParallelWorkerStopSuffix SourceParallelWorkerStopMutex
 SourceParallelWorkerRefinedFoundation SourceParallelWorkerClaimMachine
 SourceParallelRefinedNotificationTransport SourceSchedulerQueueActorHeldReadPhases
 SourceSchedulerQueueActorExecution SourceSchedulerIdleMutexFacts
 SourceDeferredMutexProjection SourceSchedulerMutex.
Unset Implicit Arguments.
Module SourceParallelWorkerStopPop.
Import SourceParallelRefinedNotificationTransport SourceParallelWorkerStopMutex
 SourceParallelWorkerStopContention.

Lemma pop_task before actor after owner birth timing low high :
 R.Step before actor after ->
 R.tasks before owner=Some (R.task birth (R.Legacy (W.PopRunning timing low high))) ->
 R.tasks after owner=Some (R.task birth (R.Legacy (W.PopRunning timing low high))).
Proof.
 intro Step. destruct Step; intro Task; try exact Task.
 all: rewrite R.updated_other; [exact Task|intro Same; subst; congruence].
Qed.

Lemma pop_lock before actor after owner birth timing low high :
 R.Step before actor after -> M.owner (R.mutex before)=Some owner ->
 R.tasks before owner=Some (R.task birth (R.Legacy (W.PopRunning timing low high))) ->
 M.owner (R.mutex after)=Some owner.
Proof.
 intro Step. destruct Step as
 [s actor b t l h At
 |s actor b t l h previous requested At Returned Request
 |s actor b t l h previous acquired At Returned Acquire
 |s actor b t l h raw At Invoke
 |s actor task raw event At Pending Fit Tick
 |s actor b t l h At TrueReply
 |s actor b t l h At Entry
 |s actor b t l h pc out At NotPending Read
 |s actor b t l h value At Pending Reply
 |s actor task raw event next At Pending Tick Observe
 |s actor b t l h sleeping At Returned FalseReply Count Inactive Wait
 |s actor b t l h value At Nonzero Returned FalseReply Count
 |s actor b t l h previous released At Returned Inactive Unlock
 |s actor b t l h previous acquired At Returned Acquire
 |s actor b t l h raw At Invoke
 |s actor b t l h answer At Reply]; intros Owner Task; try exact Owner.
 - exact (eq_trans (proj1 (SourceSchedulerIdleMutexFacts.requested actor _ requested Request)) Owner).
 - pose proof (proj1 (SourceSchedulerIdleMutexFacts.acquired actor _ acquired Acquire)).
   congruence.
 - exact (eq_trans (f_equal M.owner (proj1 (L.stable R.Packet actor _ _ Read))) Owner).
 - exact (eq_trans (f_equal M.owner (SourceDeferredMutexProjection.count_observed
     (X.raw R.Packet (R.queue s)) raw event next Observe)) Owner).
 - unfold M.wait in Wait. rewrite Owner in Wait.
   destruct (M.threads (R.mutex s) actor); try discriminate.
   destruct (actor=?owner) eqn:Same; [apply Nat.eqb_eq in Same;congruence|discriminate].
 - unfold M.unlock in Unlock. rewrite Owner in Unlock.
   destruct (M.threads (R.mutex s) actor); try discriminate.
   destruct (actor=?owner) eqn:Same; [apply Nat.eqb_eq in Same;congruence|discriminate].
 - pose proof (proj1 (SourceSchedulerIdleMutexFacts.acquired actor _ acquired Acquire)).
   congruence.
Qed.

Definition waiting s :=
 match SS.pc s with
 | SS.SetBegin | SS.SetPending | SS.LockBegin | SS.LockPending => True
 | _ => False
 end.
Definition held actor birth timing low high s :=
 M.owner (SS.mutex s)=Some actor /\
 SS.tasks s actor=Some (R.task birth (R.Legacy (W.PopRunning timing low high))) /\
 waiting s.

Lemma held_step actor birth timing low high before ticker after :
 SS.Step before ticker after -> held actor birth timing low high before ->
 held actor birth timing low high after.
Proof.
 intro Step. destruct Step as
 [s raw At Call|s raw At Tick|s raw old At Tick|s raw At Request
 |s raw At Acquire|s raw At Unlock|s At|s who out Nonzero Actual];
   intros [Owner [Task Phase]].
 - split; [exact Owner|split; [exact Task|exact I]].
 - split; [exact Owner|split; [exact Task|exact I]].
 - split; [exact Owner|split; [exact Task|exact I]].
 - split; [|split; [exact Task|exact I]].
   exact (eq_trans (proj1 (SourceSchedulerIdleMutexFacts.requested 0 _ raw Request)) Owner).
 - pose proof (proj1 (SourceSchedulerIdleMutexFacts.acquired 0 _ raw Acquire)).
   congruence.
 - unfold waiting in Phase. rewrite At in Phase. contradiction.
 - unfold waiting in Phase. rewrite At in Phase. contradiction.
 - split.
   + unfold SS.mutex. rewrite SS.view_lift.
     exact (pop_lock _ _ _ actor birth timing low high Actual Owner Task).
   + split; [exact (pop_task _ _ _ actor birth timing low high Actual Task)|exact Phase].
Qed.

Lemma held_runs actor birth timing low high before ticks after :
 SS.Runs before ticks after -> held actor birth timing low high before ->
 held actor birth timing low high after.
Proof.
 intro Run. induction Run as [s|s ticker mid actors out Step Rest IH]; intro Before.
 - exact Before.
 - exact (IH (held_step actor birth timing low high _ _ _ Step Before)).
Qed.

Theorem criterion hash base gate ds jobs s :
 SS.Valid hash base gate ds jobs s -> SS.pc s=SS.SetBegin ->
 ((exists actors out, SS.Runs s actors out /\ SS.pc out=SS.Next) <-> NoPopOwner (SS.view s)).
Proof.
 intros Valid Begin. split.
 - intros (actors & out & Run & Next) actor birth timing low high Owner Task.
   assert (Before : held actor birth timing low high s).
   { split; [exact Owner|split; [exact Task|unfold waiting;rewrite Begin;exact I]]. }
   destruct (held_runs actor birth timing low high _ _ _ Run Before) as [_ [_ Phase]].
   unfold waiting in Phase. rewrite Next in Phase. contradiction.
 - intro Allowed.
   destruct (stop_enabled hash base gate ds jobs s Valid Begin Allowed)
     as (actors & out & _ & Run & Next & _).
   exists actors,out. split; assumption.
Qed.
End SourceParallelWorkerStopPop.
Print Assumptions SourceParallelWorkerStopTicks.lift_ticks.
Print Assumptions SourceParallelWorkerStopCountRelease.idle_owner.
Print Assumptions SourceParallelWorkerStopContention.stop_enabled.
Print Assumptions SourceParallelWorkerStopContention.initialized.
Print Assumptions SourceParallelWorkerStopPop.criterion.
