(** A completed raw Get is lifted to actual worker steps at SetBegin.
    Every event is scheduled under the physical ticker's own task PC.
    This includes the case where a different worker must release the cell. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceParallelWorkerStopSuffix
 SourceParallelWorkerStopSuffixInvariant SourceParallelWorkerStopMutex
 SourceParallelWorkerStopOpen SourceParallelWorkerRefinedFoundation
 SourceParallelWorkerClaimMachine SourceParallelRefinedNotificationTransport
 SourceParallelRefinedQueueCountInvariant SourceParallelRefinedMainQueueInvariant
 SourceParallelRefinedStopInvariant SourceSchedulerQueueActorHeldReadInterference
 SourceSchedulerQueueActorHeldReadPhases SourceSchedulerQueueActorState
 SourceSchedulerQueueActorExecution SourceSchedulerCountReadCaller
 SourceSchedulerCountModifyCaller SourceDeferredCountRelease SourceDeferredCountAwait
 SourceTypedRefProtocol SourceTypedRefQuiet SourceTypedRefAwait SourceTypedRefTickRuns
 SourceTypedRefGetProgress.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelWorkerStopTicks.
Import SourceParallelRefinedNotificationTransport SourceParallelWorkerStopMutex.

Lemma get_progress (V:Type) (raw:P.State V unit) actor old :
 P.Good old raw ->
 SourceTypedRefAwait.Fits V unit (SourceTypedRefAwait.Get V unit) (P.threads raw actor) ->
 exists events last value, SourceTypedRefTickRuns.Runs V unit raw events last /\
   length events <= 5 /\ P.threads last actor = P.Returned (inl value).
Proof.
 intros Good Fit.
 destruct (P.threads raw actor) as [| |f|value copied|f value|[value|u]|next] eqn:At;
   cbn [SourceTypedRefAwait.Fits] in Fit; try contradiction.
 - exact (SourceTypedRefGetProgress.complete V unit raw actor old Good At).
 - destruct (SourceTypedRefTickRuns.reader V unit raw actor value copied At)
     as (events & last & Run & Bound & _ & Reply & _).
   exists events,last,value. split; [exact Run|split; [lia|exact Reply]].
 - exists [],raw,value. split; [constructor|split; [repeat constructor|exact At]].
Qed.

Definition pending_local (s:R.State) actor :=
 match Q.actors R.Packet (R.queue s) actor with
 | Q.Reading (SourceSchedulerCountReadCaller.Pending _)
 | Q.Counting (SourceSchedulerCountModifyCaller.Pending _ _) => True
 | _ => False
 end.

Lemma active_task s actor :
 G.TaskFit s actor -> pending_local s actor ->
 exists t, R.tasks s actor=Some t /\ R.CountPending (R.taskPC t).
Proof.
 intros Fit Busy.
 assert (Nonterminal : G.Returned s actor -> False).
 { intros [answer At]. unfold pending_local in Busy.
   change (Q.actors R.Packet (R.queue s) actor=Q.Ready (G.DP.Return answer)) in At.
   rewrite At in Busy. contradiction. }
 unfold G.TaskFit in Fit.
 destruct (R.tasks s actor) as [[birth pc]|]; [|exact (False_rect _ (Nonterminal (proj1 Fit)))].
 exists (R.task birth pc). split; [reflexivity|].
 cbn [R.taskPC] in Fit |- *.
 destruct pc as [legacy|timing low high idle].
 - destruct legacy; try exact I; exact (False_rect _ (Nonterminal (proj1 Fit))).
 - destruct idle as [| | | |phase| | |];
     try exact (False_rect _ (Nonterminal (proj1 Fit))).
   pose proof (proj1 Fit) as At.
   change (Q.actors R.Packet (R.queue s) actor=L.wanted phase) in At.
   unfold pending_local in Busy. rewrite At in Busy.
   destruct phase; exact Busy.
Qed.

Lemma count_step hash base gate ds jobs s ticker raw event :
 SS.Valid hash base gate ds jobs s -> SS.pc s=SS.SetBegin ->
 P.tick ticker (L.ref R.Packet (SS.queue s))=Some (raw,event) ->
 exists out, SS.Step s ticker out /\ SS.pc out=SS.SetBegin /\
   SS.tasks out=SS.tasks s /\ L.ref R.Packet (SS.queue out)=raw.
Proof.
 intros Valid Begin Tick.
 pose proof (SourceParallelWorkerStopSuffixInvariant.old_queue_projection
   hash base gate ds jobs s Valid ltac:(rewrite Begin; reflexivity)) as Queue.
 destruct Queue as [[Good [Quiet _]] All].
 assert (Busy:pending_local (SS.view s) ticker).
 { unfold pending_local.
   destruct (SourceSchedulerQueueActorHeldReadInterference.tick_pending
     R.Packet (R.queue (SS.view s)) ticker raw event Quiet Tick)
     as [[next At]|[op [next At]]]; rewrite At; exact I. }
 destruct (active_task _ ticker (All ticker) Busy) as [t [Task Pending]].
 assert (Nonzero:ticker<>0).
 { intro Eq. subst ticker.
   rewrite (SourceParallelRefinedMainQueueInvariant.absent _ _ _ _ _ _ _ (proj1 Valid))
     in Task. discriminate. }
 pose proof (Q.shared_valid R.Packet hash base gate ds jobs (SS.queue s) Good) as Shared.
 destruct (SourceDeferredCountRelease.ticked (X.raw R.Packet (SS.queue s))
   ticker raw event (proj1 (proj2 Shared)) Tick) as [next [Observe _]].
 pose proof (R.count_tick (SS.view s) ticker t raw event next Task Pending Tick Observe) as Step.
 eexists. split; [exact (SS.worker s ticker _ Nonzero Step)|].
 split; [exact Begin|split; [reflexivity|]].
 exact (SourceDeferredCountAwait.observed_count (X.raw R.Packet (SS.queue s))
   raw event next Observe).
Qed.

Lemma stop_step hash base gate ds jobs s ticker raw event :
 SS.Valid hash base gate ds jobs s -> SS.pc s=SS.SetBegin ->
 P.tick ticker (SS.ref s)=Some (raw,event) ->
 exists out, SS.Step s ticker out /\ SS.pc out=SS.SetBegin /\
   SS.tasks out=SS.tasks s /\ SS.ref out=raw.
Proof.
 intros Valid Begin Tick.
 pose proof (SourceParallelWorkerStopSuffixInvariant.old_stop_projection
  hash base gate ds jobs s Valid ltac:(rewrite Begin;discriminate) ticker) as Fit.
 change (S.Required (S.busy (SS.tasks s) ticker) (SS.ref s) ticker) in Fit.
 unfold S.busy in Fit.
 assert (Busy : match SS.tasks s ticker with
   | Some t => S.pending (R.taskPC t) | None => false end = true).
 { destruct (SS.tasks s ticker) as [t|]; [destruct (S.pending (R.taskPC t))|];
     try reflexivity;
     rewrite (SourceTypedRefQuiet.no_tick bool unit (SS.ref s) ticker Fit) in Tick;
     discriminate. }
 destruct (SS.tasks s ticker) as [t|] eqn:Task; [|discriminate].
 rewrite Busy in Fit.
 assert (Nonzero:ticker<>0).
 { intro Eq. subst ticker. change (R.tasks (SS.view s) 0=Some t) in Task.
   rewrite (SourceParallelRefinedMainQueueInvariant.absent _ _ _ _ _ _ _ (proj1 Valid))
     in Task. discriminate. }
 pose proof (R.stop_tick (SS.view s) ticker t raw event Task
    (SourceParallelWorkerStopOpen.pending (R.taskPC t) Busy) Fit Tick) as Step.
 eexists. split; [exact (SS.worker s ticker _ Nonzero Step)|].
 split; [exact Begin|split; reflexivity].
Qed.

(** The only lifting premise is a one-step simulation, proved above for
    both physical references. No independent choice of event label. *)
Lemma lift_ticks (V:Type) (ref:SS.State->P.State V unit) hash base gate ds jobs
 (one:forall s ticker raw event, SS.Valid hash base gate ds jobs s -> SS.pc s=SS.SetBegin ->
   P.tick ticker (ref s)=Some (raw,event) ->
   exists out, SS.Step s ticker out /\ SS.pc out=SS.SetBegin /\
     SS.tasks out=SS.tasks s /\ ref out=raw)
 first events last :
 SourceTypedRefTickRuns.Runs V unit first events last ->
 forall s, SS.Valid hash base gate ds jobs s -> SS.pc s=SS.SetBegin -> ref s=first ->
 exists out, SS.Runs s (map fst events) out /\ SS.pc out=SS.SetBegin /\
   SS.tasks out=SS.tasks s /\ ref out=last.
Proof.
 intro Run.
 induction Run as [raw|raw ticker event mid events last Tick Rest IH];
   intros s Valid Begin Ref.
 - exists s. split; [constructor|split; [exact Begin|split; [reflexivity|exact Ref]]].
 - rewrite <- Ref in Tick.
   destruct (one s ticker mid event Valid Begin Tick) as (next & Step & At & Tasks & Cell).
   pose proof (SourceParallelWorkerStopSuffixInvariant.preserved_step hash base gate ds jobs
     _ _ _ Step Valid) as Next.
   destruct (IH next Next At Cell) as (out & Tail & Done & Final & EndRef).
   exists out. split; [cbn [map fst];eapply SS.more; [exact Step|exact Tail]|].
   split; [exact Done|split; [exact (eq_trans Final Tasks)|exact EndRef]].
Qed.
End SourceParallelWorkerStopTicks.
