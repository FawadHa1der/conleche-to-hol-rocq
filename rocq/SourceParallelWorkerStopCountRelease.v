(** Schedule an idle mutex holder through its real stop Get, any held-count
    path, and wait or unlock. The incoming cell may be empty in either Get. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceParallelWorkerStopSuffix
 SourceParallelWorkerStopSuffixInvariant SourceParallelWorkerStopMutex
 SourceParallelWorkerStopCleanup SourceParallelWorkerStopTicks
 SourceParallelWorkerRefinedFoundation SourceParallelWorkerClaimMachine
 SourceParallelRefinedNotificationTransport SourceParallelRefinedQueueCountInvariant
 SourceParallelRefinedStopInvariant SourceParallelHeldEntryRuntime
 SourceSchedulerQueueActorHeldReadPhases SourceSchedulerQueueActorState
 SourceSchedulerQueueActorCountTicks SourceTypedRefProtocol SourceTypedRefHistory
 SourceTypedRefQuiet SourceTypedRefAwait SourceSchedulerMutex.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelWorkerStopCountRelease.
Import SourceParallelRefinedNotificationTransport SourceParallelWorkerStopMutex
 SourceParallelWorkerStopTicks.

Lemma weaken s m n : Within s m -> m<=n -> Within s n.
Proof.
 intros (ticks & ready & Bound & Rest) Le.
 exists ticks,ready. split; [exact (Nat.le_trans _ _ _ Bound Le)|exact Rest].
Qed.

Lemma prepend s actors mid n : SS.Runs s actors mid ->
 Within mid n -> Within s (length actors+n).
Proof.
 intros Prefix (ticks & ready & Bound & Tail & Rest).
 exists (actors++ticks),ready. split; [rewrite app_length;lia|].
 split; [exact (SourceParallelWorkerStopCleanup.append _ _ _ Prefix _ _ Tail)|exact Rest].
Qed.

Definition countRef s := L.ref R.Packet (SS.queue s).

Lemma pending_count hash base gate ds jobs s actor birth timing low high :
 SS.Valid hash base gate ds jobs s -> SS.pc s=SS.SetBegin ->
 SS.tasks s actor=Some (R.task birth (R.Idle timing low high (R.HeldCount L.PendingRead))) ->
 Within s 9.
Proof.
 intros Valid Begin Task.
 destruct (selected hash base gate ds jobs s actor _ Valid Begin Task)
   as [Nonzero [Queue _]].
 pose proof (proj1 (G.selected_read hash base gate ds jobs (SS.view s) actor
   birth timing low high L.PendingRead Queue Task)) as Read.
 pose proof (L.pending_fit R.Packet actor hash base gate ds jobs (SS.queue s) Read) as Fit.
 pose proof (Q.shared_valid R.Packet hash base gate ds jobs (SS.queue s) (proj1 Read)) as Shared.
 pose proof (proj1 (proj2 (proj2 (proj1 (proj2 Shared))))) as Good.
 destruct (get_progress nat (countRef s) actor
   (SourceSchedulerQueueActorCountTicks.value R.Packet (SS.queue s)) Good Fit)
   as (events & last & value & Ticks & Bound & Reply).
 destruct (lift_ticks nat countRef hash base gate ds jobs (count_step hash base gate ds jobs)
   _ _ _ Ticks s Valid Begin eq_refl) as (mid & Run & At & Tasks & Ref).
 pose proof (SourceParallelWorkerStopSuffixInvariant.preserved hash base gate ds jobs
   _ _ _ Run Valid) as Next.
 assert (Release:Within mid 4).
 { eapply (open_mutex hash base gate ds jobs mid actor birth timing low high
     (R.HeldCount L.PendingRead) Next At).
   - rewrite Tasks. exact Task.
   - cbn [CanRelease]. exists value. rewrite <- Ref in Reply. exact Reply. }
 eapply weaken; [exact (prepend _ _ _ 4 Run Release)|rewrite map_length;lia].
Qed.

Lemma dispatch_count hash base gate ds jobs s actor birth timing low high :
 SS.Valid hash base gate ds jobs s -> SS.pc s=SS.SetBegin ->
 SS.tasks s actor=Some (R.task birth (R.Idle timing low high (R.HeldCount L.DispatchRead))) ->
 Within s 10.
Proof.
 intros Valid Begin Task.
 destruct (selected hash base gate ds jobs s actor _ Valid Begin Task)
   as [Nonzero [Queue [Local _]]].
 pose proof (proj2 (proj1 (proj2 (proj1 Queue)) actor)) as Quiet.
 unfold Q.caller in Quiet. rewrite Local in Quiet.
 change (SourceTypedRefQuiet.Quiet nat unit (P.threads (countRef s) actor)) in Quiet.
 destruct (SourceTypedRefQuiet.available nat unit (countRef s) actor
   SourceTypedRefHistory.Get Quiet) as [raw Call].
 pose proof (L.invoke R.Packet actor (SS.queue s) raw Local Call) as Invoke.
 pose proof (R.read_local (SS.view s) actor birth timing low high L.DispatchRead _
    Task ltac:(discriminate) Invoke) as Step.
 eapply (advance hash base gate ds jobs s actor _ _ 9 Valid Begin Nonzero Step).
 intros mid Next At Updated.
 exact (pending_count hash base gate ds jobs mid actor birth timing low high Next At Updated).
Qed.

Lemma ready_count hash base gate ds jobs s actor birth timing low high :
 SS.Valid hash base gate ds jobs s -> SS.pc s=SS.SetBegin ->
 SS.tasks s actor=Some (R.task birth (R.Idle timing low high (R.HeldCount L.ReadyRead))) ->
 Within s 11.
Proof.
 intros Valid Begin Task.
 destruct (selected hash base gate ds jobs s actor _ Valid Begin Task)
   as [Nonzero [_ [Local _]]].
 pose proof (L.dispatch R.Packet actor (SS.queue s) Local) as Dispatch.
 pose proof (R.read_local (SS.view s) actor birth timing low high L.ReadyRead _
    Task ltac:(discriminate) Dispatch) as Step.
 eapply (advance hash base gate ds jobs s actor _ _ 10 Valid Begin Nonzero Step).
 intros mid Next At Updated.
 exact (dispatch_count hash base gate ds jobs mid actor birth timing low high Next At Updated).
Qed.

Lemma stop_reply hash base gate ds jobs s actor birth timing low high answer :
 SS.Valid hash base gate ds jobs s -> SS.pc s=SS.SetBegin ->
 SS.tasks s actor=Some (R.task birth (R.Idle timing low high R.LockedStopPending)) ->
 P.threads (SS.ref s) actor=P.Returned (inl answer) -> Within s 12.
Proof.
 intros Valid Begin Task Reply.
 destruct answer.
 - eapply weaken; [exact (open_mutex hash base gate ds jobs s actor birth timing low high
     R.LockedStopPending Valid Begin Task Reply)|lia].
 - destruct (selected hash base gate ds jobs s actor _ Valid Begin Task)
     as [Nonzero [_ [Returned [Held [_ NoTxn]]]]].
   assert (Ready:SourceParallelHeldEntryRuntime.Ready actor (R.legacy_view (SS.view s))).
   { split; [exact Reply|split; [exact Returned|split; [exact Held|exact NoTxn]]]. }
   pose proof (R.held_entry (SS.view s) actor birth timing low high Task Ready) as Step.
   eapply (advance hash base gate ds jobs s actor _ _ 11 Valid Begin Nonzero Step).
   intros mid Next At Updated.
   exact (ready_count hash base gate ds jobs mid actor birth timing low high Next At Updated).
Qed.

Lemma pending_stop hash base gate ds jobs s actor birth timing low high :
 SS.Valid hash base gate ds jobs s -> SS.pc s=SS.SetBegin ->
 SS.tasks s actor=Some (R.task birth (R.Idle timing low high R.LockedStopPending)) ->
 Within s 17.
Proof.
 intros Valid Begin Task.
 pose proof (SourceParallelWorkerStopSuffixInvariant.old_stop_projection
   hash base gate ds jobs s Valid ltac:(rewrite Begin;discriminate) actor) as Fit.
 change (S.Required (S.busy (SS.tasks s) actor) (SS.ref s) actor) in Fit.
 unfold S.busy in Fit. rewrite Task in Fit.
 destruct (proj1 (proj2 (proj2 (proj2 Valid)))) as [old Good].
 destruct (get_progress bool (SS.ref s) actor old Good Fit)
   as (events & last & value & Ticks & Bound & Reply).
 destruct (lift_ticks bool SS.ref hash base gate ds jobs (stop_step hash base gate ds jobs)
   _ _ _ Ticks s Valid Begin eq_refl) as (mid & Run & At & Tasks & Ref).
 pose proof (SourceParallelWorkerStopSuffixInvariant.preserved hash base gate ds jobs
   _ _ _ Run Valid) as Next.
 rewrite <- Ref in Reply.
 pose proof (stop_reply hash base gate ds jobs mid actor birth timing low high value Next At
   ltac:(rewrite Tasks; exact Task) Reply) as Release.
 eapply weaken; [exact (prepend _ _ _ 12 Run Release)|rewrite map_length;lia].
Qed.

Lemma begin_stop hash base gate ds jobs s actor birth timing low high :
 SS.Valid hash base gate ds jobs s -> SS.pc s=SS.SetBegin ->
 SS.tasks s actor=Some (R.task birth (R.Idle timing low high R.LockedStopBegin)) ->
 Within s 18.
Proof.
 intros Valid Begin Task.
 destruct (selected hash base gate ds jobs s actor _ Valid Begin Task) as [Nonzero _].
 pose proof (SourceParallelWorkerStopSuffixInvariant.old_stop_projection
   hash base gate ds jobs s Valid ltac:(rewrite Begin;discriminate) actor) as Fit.
 change (S.Required (S.busy (SS.tasks s) actor) (SS.ref s) actor) in Fit.
 unfold S.busy in Fit. rewrite Task in Fit.
 destruct (SourceTypedRefQuiet.available bool unit (SS.ref s) actor
   SourceTypedRefHistory.Get Fit) as [raw Call].
 pose proof (R.locked_invoke (SS.view s) actor birth timing low high raw Task Call) as Step.
 eapply (advance hash base gate ds jobs s actor _ _ 17 Valid Begin Nonzero Step).
 intros mid Next At Updated.
 exact (pending_stop hash base gate ds jobs mid actor birth timing low high Next At Updated).
Qed.

Theorem idle_owner hash base gate ds jobs s actor birth timing low high pc :
 SS.Valid hash base gate ds jobs s -> SS.pc s=SS.SetBegin ->
 M.owner (SS.mutex s)=Some actor ->
 SS.tasks s actor=Some (R.task birth (R.Idle timing low high pc)) -> Within s 18.
Proof.
 intros Valid Begin Owner Task.
 destruct (selected hash base gate ds jobs s actor _ Valid Begin Task) as [_ [Queue Fit]].
 pose proof (proj1 (G.mutex_valid hash base gate ds jobs (SS.view s) Queue actor) Owner) as Held.
 destruct pc as [| | | |phase| | |].
 - destruct (proj2 Fit) as [Idle|Released]; congruence.
 - rewrite (proj2 Fit) in Held; discriminate.
 - exact (begin_stop hash base gate ds jobs s actor birth timing low high Valid Begin Task).
 - eapply weaken; [exact (pending_stop hash base gate ds jobs s actor birth timing low high
     Valid Begin Task)|lia].
 - destruct phase as [| | |value|value].
   + eapply weaken; [exact (ready_count hash base gate ds jobs s actor birth timing low high
       Valid Begin Task)|lia].
   + eapply weaken; [exact (dispatch_count hash base gate ds jobs s actor birth timing low high
       Valid Begin Task)|lia].
   + eapply weaken; [exact (pending_count hash base gate ds jobs s actor birth timing low high
       Valid Begin Task)|lia].
   + exact (resume_read hash base gate ds jobs s actor birth timing low high value 15 Valid Begin Task).
   + exact (done_read hash base gate ds jobs s actor birth timing low high value 16 Valid Begin Task).
 - exact (unlock hash base gate ds jobs s actor birth timing low high 17 Valid Begin Task).
 - rewrite (proj2 Fit) in Held; discriminate.
 - rewrite (proj2 Fit) in Held; discriminate.
Qed.
End SourceParallelWorkerStopCountRelease.
