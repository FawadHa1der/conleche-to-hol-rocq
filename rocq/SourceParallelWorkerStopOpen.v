(** Before main invokes Swap, a worker may hold the current stop value
    for a Get. Schedule just that reader until it puts the same value
    back. This constructs one finite execution and requires no fairness. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceParallelWorkerStopSuffix
 SourceParallelRefinedNotificationTransport SourceParallelRefinedStopWorkerFrames
 SourceParallelRefinedStopInvariant SourceParallelWorkerRefinedFoundation
 SourceSchedulerMutex SourceTypedRefProtocol SourceTypedRefGetCall SourceTypedRefAwait.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelWorkerStopOpen.
Import SourceParallelRefinedNotificationTransport.
Module SS:=SourceParallelWorkerStopSuffix.
Module M:=SourceSchedulerMutex.
Module P:=SourceTypedRefProtocol.

Lemma pending pc : S.pending pc=true -> R.StopPending pc.
Proof.
 destruct pc as [legacy|timing low high idle]; [destruct legacy|destruct idle];
   cbn [S.pending R.StopPending]; intro H; try discriminate; exact I.
Qed.

Lemma available_unowned (raw:P.State bool unit) actor :
 SourceTypedRefGetCall.Available bool unit actor raw ->
 P.owned (P.threads raw actor)=None.
Proof.
 intros [Idle|[answer Reply]]; [rewrite Idle|rewrite Reply]; reflexivity.
Qed.

Lemma holder s actor old :
 SourceParallelRefinedStopWorkerFrames.Workers (SS.view s) ->
 SourceTypedRefGetCall.Available bool unit 0 (SS.ref s) ->
 P.owned (P.threads (SS.ref s) actor)=Some old ->
 exists t flag, actor<>0 /\ SS.tasks s actor=Some t /\
   R.StopPending (R.taskPC t) /\ P.threads (SS.ref s) actor=P.HeldGet old flag.
Proof.
 intros Workers Main Own.
 assert (Nonzero:actor<>0).
 { intro Equal. subst actor. rewrite (available_unowned _ _ Main) in Own. discriminate. }
 pose proof (Workers actor Nonzero) as Fit.
 change (S.Required (S.busy (SS.tasks s) actor) (SS.ref s) actor) in Fit.
 revert Fit. destruct (S.busy (SS.tasks s) actor) eqn:Busy; intro Fit.
 - change (S.Fits (SS.ref s) actor) in Fit.
   unfold S.busy in Busy. revert Busy.
   destruct (SS.tasks s actor) as [t|]; intro Busy; [|discriminate].
   unfold S.Fits in Fit. revert Own Fit.
   destruct (P.threads (SS.ref s) actor) as [| |f|value flag|f value|reply|next];
     intros Own Fit; cbn [P.owned] in Own; try discriminate.
   + injection Own as Equal. subst value. exists t,flag.
     split; [exact Nonzero|split; [reflexivity|split; [apply pending;exact Busy|reflexivity]]].
   + exact (False_rect _ Fit).
 - rewrite (available_unowned (SS.ref s) actor Fit) in Own. discriminate.
Qed.

Definition copied s actor old:=SS.stopped s
 (P.update (SS.ref s) actor (P.HeldGet old true)) (SS.pc s).
Definition released s actor old:=SS.stopped s
 (P.mkState (Some old) (P.replace (P.threads (SS.ref s)) actor (P.Returned (inl old)))) (SS.pc s).

Lemma reader_step s actor t old flag raw event :
 actor<>0 -> SS.tasks s actor=Some t -> R.StopPending (R.taskPC t) ->
 P.threads (SS.ref s) actor=P.HeldGet old flag ->
 P.tick actor (SS.ref s)=Some (raw,event) ->
 SS.Step s actor (SS.stopped s raw (SS.pc s)).
Proof.
 intros Nonzero Task Pending Held Tick. unfold SS.stopped.
 apply SS.worker; [exact Nonzero|].
 eapply R.stop_tick with (t:=t) (event:=event); [exact Task|exact Pending| |exact Tick].
 change (S.Fits (SS.ref s) actor). unfold S.Fits. rewrite Held. exact I.
Qed.

Lemma release s actor t old :
 actor<>0 -> SS.tasks s actor=Some t -> R.StopPending (R.taskPC t) ->
 P.threads (SS.ref s) actor=P.HeldGet old true ->
 SS.Step s actor (released s actor old).
Proof.
 intros Nonzero Task Pending Held. unfold released.
 eapply reader_step with (event:=@P.Read bool unit actor old);
   [exact Nonzero|exact Task|exact Pending|exact Held|].
 unfold P.tick. rewrite Held. reflexivity.
Qed.

Lemma duplicate s actor t old :
 actor<>0 -> SS.tasks s actor=Some t -> R.StopPending (R.taskPC t) ->
 P.threads (SS.ref s) actor=P.HeldGet old false ->
 SS.Step s actor (copied s actor old).
Proof.
 intros Nonzero Task Pending Held. unfold copied.
 eapply reader_step with (event:=@P.Silent bool unit);
   [exact Nonzero|exact Task|exact Pending|exact Held|].
 unfold P.tick. rewrite Held. reflexivity.
Qed.

Theorem open_cell hash base gate ds jobs s :
 SS.Valid hash base gate ds jobs s -> SS.pc s=SS.SetBegin ->
 exists ticks ready old, length ticks <= 2 /\ SS.Runs s ticks ready /\
   SS.pc ready=SS.SetBegin /\ P.cell (SS.ref ready)=Some old /\ SS.mutex ready=SS.mutex s.
Proof.
 intros [_ [Workers [Main [[old Good] _]]]] At.
 unfold SS.MainStop in Main. rewrite At in Main.
 unfold P.Good in Good. revert Good.
 destruct (P.cell (SS.ref s)) as [value|] eqn:Cell; intro Good.
 - destruct Good as [Equal _]. subst value. exists [],s,old.
   split; [repeat constructor|split; [constructor|split; [exact At|split; [exact Cell|reflexivity]]]].
 - destruct Good as [actor [Own _]].
   destruct (holder s actor old Workers Main Own) as [t [flag [Nonzero [Task [Pending Held]]]]].
   destruct flag.
   + exists [actor],(released s actor old),old. split; [repeat constructor|split].
     * eapply SS.more; [exact (release s actor t old Nonzero Task Pending Held)|constructor].
     * split; [exact At|split;reflexivity].
   + assert (Copied:P.threads (SS.ref (copied s actor old)) actor=P.HeldGet old true).
     { unfold copied. rewrite SS.stopped_ref. unfold P.update. cbn [P.threads]. apply P.same. }
     exists [actor;actor],(released (copied s actor old) actor old),old.
     split; [repeat constructor|split].
     * eapply SS.more; [exact (duplicate s actor t old Nonzero Task Pending Held)|].
       eapply SS.more; [exact (release (copied s actor old) actor t old Nonzero Task Pending Copied)|constructor].
     * split; [exact At|split;reflexivity].
Qed.
End SourceParallelWorkerStopOpen.
Print Assumptions SourceParallelWorkerStopOpen.open_cell.
