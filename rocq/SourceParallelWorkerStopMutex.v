(** At SetBegin an idle worker can still own the mutex. A completed
    count read leads to either wait or unlock. Both operations release
    the mutex, so main can then run the existing stop schedule. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceParallelWorkerStopSuffix
 SourceParallelWorkerStopSuffixInvariant SourceParallelWorkerStopCleanup
 SourceParallelWorkerStopRun SourceParallelRefinedNotificationTransport
 SourceParallelRefinedMainQueueInvariant SourceParallelRefinedQueueCountInvariant
 SourceParallelWorkerRefinedFoundation SourceSchedulerQueueActorHeldReadPhases
 SourceSchedulerMutex SourceTypedRefProtocol.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelWorkerStopMutex.
Import SourceParallelRefinedNotificationTransport.
Module SS:=SourceParallelWorkerStopSuffix.
Module P:=SourceTypedRefProtocol.

(** Test the actual worker PC and replies. No lock availability,
    ownership, queue inactivity or completed execution is assumed. *)
Definition CanRelease s actor pc : Prop :=
 match pc with
 | R.UnlockBegin => True
 | R.LockedStopPending => P.threads (SS.ref s) actor=P.Returned (inl true)
 | R.HeldCount L.PendingRead =>
     exists value,P.threads (L.ref R.Packet (SS.queue s)) actor=P.Returned (inl value)
 | R.HeldCount (L.ResumeRead _) | R.HeldCount (L.DoneRead _) => True
 | _ => False
 end.

Definition Within s n :=
 exists ticks ready, length ticks<=n /\ SS.Runs s ticks ready /\
   SS.pc ready=SS.SetBegin /\ M.owner (SS.mutex ready)=None.

Lemma selected hash base gate ds jobs s actor task :
 SS.Valid hash base gate ds jobs s -> SS.pc s=SS.SetBegin ->
 SS.tasks s actor=Some task ->
 actor<>0 /\ G.Invariant hash base gate ds jobs (SS.view s) /\
 G.PCFit (SS.view s) actor (R.taskPC task).
Proof.
 intros Valid Begin Task.
 pose proof (SourceParallelWorkerStopSuffixInvariant.old_queue_projection
   hash base gate ds jobs s Valid ltac:(rewrite Begin; reflexivity)) as Queue.
 split.
 - intro Equal. subst actor.
   pose proof (SourceParallelRefinedMainQueueInvariant.absent _ _ _ _ _ _ _ (proj1 Valid)) as Absent.
   change (SS.tasks s 0=None) in Absent. rewrite Absent in Task. discriminate.
 - split; [exact Queue|exact (G.task_at (SS.view s) actor task Task (proj2 Queue actor))].
Qed.

Lemma last_step s actor out n :
 SS.pc s=SS.SetBegin -> actor<>0 -> R.Step (SS.view s) actor out ->
 M.owner (R.mutex out)=None -> Within s (Datatypes.S n).
Proof.
 intros Begin Nonzero Step Free.
 exists [actor],(SS.lift s out (SS.pc s)). split; [cbn [length];lia|split].
 - eapply SS.more; [exact (SS.worker s actor out Nonzero Step)|constructor].
 - split; [exact Begin|]. unfold SS.mutex. rewrite SS.view_lift. exact Free.
Qed.

Lemma advance hash base gate ds jobs s actor task runtime n :
 SS.Valid hash base gate ds jobs s -> SS.pc s=SS.SetBegin -> actor<>0 ->
 R.Step (SS.view s) actor (R.updated (SS.view s) actor task runtime) ->
 (forall mid, SS.Valid hash base gate ds jobs mid -> SS.pc mid=SS.SetBegin ->
    SS.tasks mid actor=Some task -> Within mid n) ->
 Within s (Datatypes.S n).
Proof.
 intros Valid Begin Nonzero Step Continue.
 set (mid:=SS.lift s (R.updated (SS.view s) actor task runtime) (SS.pc s)).
 assert (Next:SS.Valid hash base gate ds jobs mid).
 { exact (SourceParallelWorkerStopSuffixInvariant.worker_preserved
     hash base gate ds jobs s actor _ Step Nonzero Valid). }
 destruct (Continue mid Next Begin (R.updated_same (SS.view s) actor task runtime))
   as (ticks & ready & Bound & Run & Rest).
 exists (actor::ticks),ready. split; [cbn [length];lia|split; [|exact Rest]].
 eapply SS.more with (mid:=mid); [exact (SS.worker s actor _ Nonzero Step)|exact Run].
Qed.

Lemma unlock hash base gate ds jobs s actor birth timing low high n :
 SS.Valid hash base gate ds jobs s -> SS.pc s=SS.SetBegin ->
 SS.tasks s actor=Some (R.task birth (R.Idle timing low high R.UnlockBegin)) ->
 Within s (Datatypes.S n).
Proof.
 intros Valid Begin Task.
 destruct (selected hash base gate ds jobs s actor _ Valid Begin Task)
   as [Nonzero [Queue [[previous Local] Protected]]].
 pose proof (G.held_owner hash base gate ds jobs (SS.view s) actor Queue Protected) as Owner.
 assert (Unlock:M.unlock actor (R.mutex (SS.view s))=
   Some (M.leave (R.mutex (SS.view s)) actor M.Released)).
 { unfold M.unlock. rewrite Owner,(proj1 Protected),Nat.eqb_refl. reflexivity. }
 exact (last_step s actor _ n Begin Nonzero
   (R.unlock (SS.view s) actor birth timing low high previous _ Task Local
     (proj1 (proj2 Protected)) Unlock) eq_refl).
Qed.

Lemma done_read hash base gate ds jobs s actor birth timing low high value n :
 SS.Valid hash base gate ds jobs s -> SS.pc s=SS.SetBegin ->
 SS.tasks s actor=Some (R.task birth (R.Idle timing low high (R.HeldCount (L.DoneRead value)))) ->
 Within s (Datatypes.S (Datatypes.S n)).
Proof.
 intros Valid Begin Task.
 destruct (selected hash base gate ds jobs s actor _ Valid Begin Task)
   as [Nonzero [Queue [Local [Protected [_ [Count Stop]]]]]].
 destruct value as [|value].
 - pose proof (G.held_owner hash base gate ds jobs (SS.view s) actor Queue Protected) as Owner.
   assert (Wait:M.wait actor (R.mutex (SS.view s))=
     Some (M.leave (R.mutex (SS.view s)) actor M.Sleeping)).
   { unfold M.wait. rewrite Owner,(proj1 Protected),Nat.eqb_refl. reflexivity. }
   exact (last_step s actor _ (Datatypes.S n) Begin Nonzero
     (R.zero_wait (SS.view s) actor birth timing low high _ Task Local Stop Count
       (proj1 (proj2 Protected)) Wait) eq_refl).
 - pose proof (R.nonzero_unlock (SS.view s) actor birth timing low high (Datatypes.S value)
     Task ltac:(discriminate) Local Stop Count) as Step.
   eapply (advance hash base gate ds jobs s actor _ _ (Datatypes.S n) Valid Begin Nonzero Step).
   intros mid Next At Updated. exact (unlock hash base gate ds jobs mid actor birth timing low high n Next At Updated).
Qed.

Lemma resume_read hash base gate ds jobs s actor birth timing low high value n :
 SS.Valid hash base gate ds jobs s -> SS.pc s=SS.SetBegin ->
 SS.tasks s actor=Some (R.task birth (R.Idle timing low high (R.HeldCount (L.ResumeRead value)))) ->
 Within s (Datatypes.S (Datatypes.S (Datatypes.S n))).
Proof.
 intros Valid Begin Task.
 destruct (selected hash base gate ds jobs s actor _ Valid Begin Task) as [Nonzero [_ [Local _]]].
 pose proof (L.finish R.Packet actor (SS.queue s) value Local) as Finish.
 pose proof (R.read_local (SS.view s) actor birth timing low high (L.ResumeRead value) _
   Task ltac:(discriminate) Finish) as Step.
 eapply (advance hash base gate ds jobs s actor _ _ (Datatypes.S (Datatypes.S n)) Valid Begin Nonzero Step).
 intros mid Next At Updated.
 exact (done_read hash base gate ds jobs mid actor birth timing low high value n Next At Updated).
Qed.

Theorem open_mutex hash base gate ds jobs s actor birth timing low high pc :
 SS.Valid hash base gate ds jobs s -> SS.pc s=SS.SetBegin ->
 SS.tasks s actor=Some (R.task birth (R.Idle timing low high pc)) -> CanRelease s actor pc ->
 exists ticks ready, length ticks<=4 /\ SS.Runs s ticks ready /\
   SS.pc ready=SS.SetBegin /\ M.owner (SS.mutex ready)=None.
Proof.
 intros Valid Begin Task Ready.
 change (Within s 4).
 destruct (selected hash base gate ds jobs s actor _ Valid Begin Task) as [Nonzero [_ Fit]].
 destruct pc as [| | | |phase| | |]; cbn [CanRelease] in Ready; try contradiction.
 - pose proof (R.locked_true (SS.view s) actor birth timing low high Task Ready) as Step.
   eapply (advance hash base gate ds jobs s actor _ _ 3 Valid Begin Nonzero Step).
   intros mid Next At Updated. exact (unlock hash base gate ds jobs mid actor birth timing low high 2 Next At Updated).
 - destruct phase as [| | |value|value]; cbn [CanRelease] in Ready; try contradiction.
   + destruct Ready as [value Reply].
     pose proof (R.read_resume (SS.view s) actor birth timing low high value Task (proj1 Fit) Reply) as Step.
     eapply (advance hash base gate ds jobs s actor _ _ 3 Valid Begin Nonzero Step).
     intros mid Next At Updated.
     exact (resume_read hash base gate ds jobs mid actor birth timing low high value 0 Next At Updated).
   + exact (resume_read hash base gate ds jobs s actor birth timing low high value 1 Valid Begin Task).
   + exact (done_read hash base gate ds jobs s actor birth timing low high value 2 Valid Begin Task).
 - exact (unlock hash base gate ds jobs s actor birth timing low high 3 Valid Begin Task).
Qed.

Theorem stop_after_reader hash base gate ds jobs s actor birth timing low high pc :
 SS.Valid hash base gate ds jobs s -> SS.pc s=SS.SetBegin ->
 SS.tasks s actor=Some (R.task birth (R.Idle timing low high pc)) -> CanRelease s actor pc ->
 exists actors out, length actors<=12 /\ SS.Runs s actors out /\
   SS.pc out=SS.Next /\ P.cell (SS.ref out)=Some true.
Proof.
 intros Valid Begin Task Ready.
 destruct (open_mutex hash base gate ds jobs s actor birth timing low high pc Valid Begin Task Ready)
   as (ticks & mid & Bound & Prefix & At & Free).
 pose proof (SourceParallelWorkerStopSuffixInvariant.preserved hash base gate ds jobs _ _ _ Prefix Valid) as Next.
 destruct (SourceParallelWorkerStopRun.stop_enabled hash base gate ds jobs mid Next At Free)
   as (actors & out & TailBound & Tail & Done).
 exists (ticks++actors),out. split; [rewrite app_length;lia|].
 split; [exact (SourceParallelWorkerStopCleanup.append _ _ _ Prefix _ _ Tail)|exact Done].
Qed.
End SourceParallelWorkerStopMutex.
Print Assumptions SourceParallelWorkerStopMutex.open_mutex.
Print Assumptions SourceParallelWorkerStopMutex.stop_after_reader.
