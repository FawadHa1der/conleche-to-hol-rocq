(** ParInstall.lean, nextReady (561-565) and stopWorkers (691-695).
    The store alone leaves workers with a stale false reply able to wait.
    Once main holds the mutex, no such locked reader can remain. From then
    on a new locked read can only return true. Thus notifyAll excludes
    sleeping tasks even after arbitrary further suffix worker steps.
    The theorem concerns finite histories of the existing refined machine.
    It does not assume fairness or assert that main reaches the call site. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import Syntax SourceDeferredBase
 SourceParallelWorkerStopSuffix SourceParallelWorkerStopSuffixInvariant
 SourceParallelWorkerRefinedFoundation SourceParallelWorkerClaimMachine
 SourceParallelRefinedMainQueueInvariant SourceParallelRefinedQueueCountInvariant
 SourceParallelRefinedNotificationTransport SourceSchedulerMutex
 SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefThreadFrames
 SourceTypedRefReplyEvent.
Unset Implicit Arguments.
Module SourceParallelWorkerStopNoMiss.
(* Reuse R, W, G without exporting nested copies. *)
Import SourceParallelRefinedNotificationTransport.
Module SS:=SourceParallelWorkerStopSuffix.
Module SI:=SourceParallelWorkerStopSuffixInvariant.
Module M:=SourceSchedulerMutex.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module F:=SourceTypedRefThreadFrames.

Definition permitted (notified:bool) (reply:P.Phase bool unit) (t:option R.Task) :=
 match t with
 | Some task =>
   match R.taskPC task with
   | R.Idle _ _ _ R.LockedStopPending => reply <> P.Returned (inl false)
   | R.Idle _ _ _ (R.HeldCount _) => False
   | R.Idle _ _ _ R.Sleeping => notified = false
   | _ => True
   end
 | None => True
 end.

Definition Safe notified (s:R.State) := forall actor,
 permitted notified (P.threads (R.ref s) actor) (R.tasks s actor).

Lemma selected notified s actor t :
 Safe notified s -> R.tasks s actor=Some t ->
 permitted notified (P.threads (R.ref s) actor) (Some t).
Proof. intros Before At. rewrite <- At. apply Before. Qed.

(** A stale false reply is allowed for an unrelated, earlier invocation.
    Only an outstanding locked read or the count path can lead to wait. *)
Lemma main_held hash base gate ds jobs s :
 SourceParallelRefinedMainQueueInvariant.Valid SourceParallelRefinedMainQueueInvariant.HeldMain hash base gate ds jobs s -> Safe false s.
Proof.
 intros Queue actor.
 destruct (Nat.eq_dec actor 0) as [->|Nonzero].
 - rewrite (SourceParallelRefinedMainQueueInvariant.absent _ _ _ _ _ _ _ Queue). exact I.
 - destruct (R.tasks s actor) as [[birth pc]|] eqn:At; [|exact I].
   pose proof (G.task_at _ _ _ At (SourceParallelRefinedMainQueueInvariant.workers _ _ _ _ _ _ _ Queue actor Nonzero)) as Fit.
   destruct pc as [old|timing low high idle]; [exact I|].
   assert (NoOwner : G.Protected s actor -> False).
   { intro Held. apply Nonzero.
     exact (SourceParallelRefinedMainQueueInvariant.held_unique _ _ _ _ _ _ _ actor 0 Queue Held
       (SourceParallelRefinedMainQueueInvariant.phase _ _ _ _ _ _ _ Queue)). }
   destruct idle; try exact I; try reflexivity.
   + exfalso. apply NoOwner. exact (proj2 Fit).
   + exfalso. apply NoOwner. exact (proj1 (proj2 Fit)).
Qed.

Lemma tick_reply (raw out:P.State bool unit) actor event observer :
 P.Good true raw -> P.tick actor raw=Some(out,event) ->
 P.threads out observer=P.Returned(inl false) ->
 P.threads raw observer=P.Returned(inl false).
Proof.
 intros Good Tick Reply.
 destruct (SourceTypedRefReplyEvent.tick bool unit raw actor out event observer false Tick Reply)
   as [Old|Release]; [exact Old|].
 destruct (P.refinement bool unit true raw actor out event Good Tick) as [next [Observed _]].
 destruct Release as [Read|[new Swap]]; subst event;
   cbn [P.Observe] in Observed; destruct Observed as [Equal _]; discriminate.
Qed.

Lemma foreign before actor after : R.Step before actor after ->
 forall other, other<>actor ->
 P.threads (R.ref after) other=P.threads (R.ref before) other.
Proof.
 intro Run. destruct Run; intros other Different; try reflexivity.
 - eapply F.invoke_other; [eassumption|exact Different].
 - eapply F.tick_other; [eassumption|exact Different].
 - eapply F.invoke_other; [eassumption|exact Different].
Qed.

Lemma worker_selected notified before actor after :
 R.Step before actor after -> P.Good true (R.ref before) -> Safe notified before ->
 permitted notified (P.threads (R.ref after) actor) (R.tasks after actor).
Proof.
 intro Run. destruct Run as
 [s actor birth timing low high At
 |s actor birth timing low high previous requested At Returned Request
 |s actor birth timing low high previous acquired At Returned Acquire
 |s actor birth timing low high raw At Invoke
 |s actor task raw event At Pending Fit Tick
 |s actor birth timing low high At TrueReply
 |s actor birth timing low high At Entry
 |s actor birth timing low high pc out At NotPending Read
 |s actor birth timing low high value At Pending Reply
 |s actor task raw event next At Pending Tick Observe
 |s actor birth timing low high sleeping At Returned FalseReply Count Inactive Wait
 |s actor birth timing low high value At Nonzero Returned FalseReply Count
 |s actor birth timing low high previous released At Returned Inactive Unlock
 |s actor birth timing low high previous acquired At Returned Acquire
 |s actor birth timing low high raw At Invoke
 |s actor birth timing low high answer At Reply];
 intros Good Before; try rewrite R.updated_same; try exact I.
 - change (P.threads raw actor<>P.Returned(inl false)).
   rewrite (F.invoke_owner bool unit _ _ _ _ Invoke). discriminate.
 - change (permitted notified (P.threads raw actor) (R.tasks s actor)).
   rewrite At. pose proof (selected _ _ _ _ Before At) as Old.
   destruct task as [birth [old|timing low high idle]]; [exact Old|].
   destruct idle; try exact Old.
   intro Reply. apply Old. exact (tick_reply _ _ _ _ _ Good Tick Reply).
 - exfalso. exact ((selected _ _ _ _ Before At) (proj1 Entry)).
 - exfalso. exact (selected _ _ _ _ Before At).
 - exfalso. exact (selected _ _ _ _ Before At).
 - exact (Before actor).
 - exfalso. exact (selected _ _ _ _ Before At).
Qed.

Lemma worker notified before actor after :
 R.Step before actor after -> P.Good true (R.ref before) -> Safe notified before ->
 Safe notified after.
Proof.
 intros Run Good Before other. destruct (Nat.eq_dec other actor) as [->|Different].
 - exact (worker_selected _ _ _ _ Run Good Before).
 - rewrite (R.step_other _ _ _ Run other Different), (foreign _ _ _ Run other Different).
   apply Before.
Qed.

Lemma notify s : Safe false s -> Safe true (SourceParallelRefinedNotificationTransport.wake_all_state s).
Proof.
 intros Before actor. specialize (Before actor).
 change (permitted true (P.threads (R.ref s) actor)
           (option_map SourceParallelRefinedNotificationTransport.wake_task (R.tasks s actor))).
 destruct (R.tasks s actor) as [[birth [old|timing low high idle]]|] eqn:At; try exact I.
 try rewrite At in Before.
 destruct idle; try exact I; exact Before.
Qed.

Definition synchronized s :=
 match SS.pc s with
 | SS.Unlock | SS.NotifyAll => Safe false (SS.view s)
 | SS.Next => Safe true (SS.view s)
 | _ => True
 end.

Lemma interleaved s actor out :
 R.Step (SS.view s) actor out -> SS.StopValue s -> synchronized s ->
 synchronized (SS.lift s out (SS.pc s)).
Proof.
 intros Actual Written Before.
 unfold synchronized in *. change (SS.pc (SS.lift s out (SS.pc s))) with (SS.pc s).
 rewrite SS.view_lift.
 destruct (SS.pc s) eqn:At; try exact I.
 all: try rewrite At in Before.
 all: exact (worker _ _ _ _ Actual
   (SI.stop_written s Written ltac:(rewrite At;discriminate)
                              ltac:(rewrite At;discriminate)) Before).
Qed.

Theorem synchronized_step hash base gate ds jobs before actor after :
 SS.Step before actor after -> SS.Valid hash base gate ds jobs before ->
 synchronized before -> synchronized after.
Proof.
 intro Step. destruct Step as
 [s raw At Invoke|s raw At Tick|s raw old At Tick|s raw At Request
 |s raw At Acquire|s raw At Unlock|s At|s actor out Nonzero Actual];
 intros Valid Before; try exact I.
 - pose proof (SI.acquire_preserved hash base gate ds jobs s raw At Acquire Valid) as Acquired.
   exact (main_held _ _ _ _ _ _ (proj1 Acquired)).
 - unfold synchronized in Before. rewrite At in Before. exact Before.
 - unfold synchronized in Before. rewrite At in Before. exact (notify _ Before).
 - exact (interleaved _ _ _ Actual (proj2 (proj2 (proj2 Valid))) Before).
Qed.

Theorem synchronized_history hash base gate ds jobs before actors after :
 SS.Runs before actors after -> SS.Valid hash base gate ds jobs before ->
 synchronized before -> synchronized after.
Proof.
 intro Run. induction Run as [s|s actor mid actors out First Rest IH]; intros Valid Before.
 - exact Before.
 - apply IH.
   + exact (SI.preserved_step _ _ _ _ _ _ _ _ First Valid).
   + exact (synchronized_step _ _ _ _ _ _ _ _ First Valid Before).
Qed.

(** Next is the branch on resolveAll, after notifyAll. Workers can take
    arbitrarily many suffix steps while main remains at this branch. *)
Theorem no_missed_stop hash base gate ds jobs before actors after :
 SS.Runs before actors after -> SS.Valid hash base gate ds jobs before ->
 SS.pc before=SS.SetBegin -> SS.pc after=SS.Next ->
 P.Good true (SS.ref after) /\
 (forall actor, M.threads (SS.mutex after) actor<>M.Sleeping) /\
 (forall actor birth timing low high,
    SS.tasks after actor<>Some (R.task birth (R.Idle timing low high R.Sleeping))).
Proof.
 intros Run Valid Begin Done.
 assert (Start:synchronized before) by (unfold synchronized; rewrite Begin; exact I).
 pose proof (synchronized_history _ _ _ _ _ _ _ _ Run Valid Start) as EndSafe.
 unfold synchronized in EndSafe. rewrite Done in EndSafe.
 pose proof (SI.preserved _ _ _ _ _ _ _ _ Run Valid) as EndValid.
 pose proof (SI.old_queue_projection hash base gate ds jobs after EndValid
    ltac:(rewrite Done;reflexivity)) as Queue.
 assert (Awake:forall actor birth timing low high,
   R.tasks (SS.view after) actor<>Some (R.task birth (R.Idle timing low high R.Sleeping))).
 { intros actor birth timing low high At.
   pose proof (selected _ _ _ _ EndSafe At) as Impossible.
   change (true=false) in Impossible. discriminate. }
 split.
 - exact (SI.stop_written after (proj2 (proj2 (proj2 EndValid)))
           ltac:(rewrite Done;discriminate) ltac:(rewrite Done;discriminate)).
 - split; [|exact Awake].
   intros actor Asleep.
   destruct (SourceParallelRefinedNotificationTransport.task_sleeping _ actor (proj2 Queue actor) Asleep)
     as [birth [timing [low [high At]]]].
   exact (Awake _ _ _ _ _ At).
Qed.

Theorem initialized_no_missed_stop
 (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate jobs sharedId:nat) (noMark:bool)
 stride programs prior old later entry cleanup caller actors after :
 W.Runs ds hash base gate jobs sharedId noMark
   (W.initial ds hash base gate jobs stride programs) prior old ->
 R.Runs (R.embed old) later entry ->
 SS.Runs (SS.at_set_begin entry cleanup caller) actors after ->
 SS.pc after=SS.Next ->
 P.Good true (SS.ref after) /\
 (forall actor, M.threads (SS.mutex after) actor<>M.Sleeping) /\
 (forall actor birth timing low high,
    SS.tasks after actor<>Some (R.task birth (R.Idle timing low high R.Sleeping))).
Proof.
 intros Prefix Later Run Done.
 pose proof (SI.initialized_entry_fit mode fuel pins ds hash parts base gate jobs sharedId
   noMark stride programs prior old later entry cleanup caller Prefix Later) as Valid.
 exact (no_missed_stop _ _ _ _ _ _ _ _ Run Valid eq_refl Done).
Qed.
End SourceParallelWorkerStopNoMiss.
Print Assumptions SourceParallelWorkerStopNoMiss.no_missed_stop.
Print Assumptions SourceParallelWorkerStopNoMiss.initialized_no_missed_stop.
