(** Packet meaning after Main resolved the outstanding task's promise.
    The fresh-take history does not cross cleanup. Instead, the worker
    query invariant and publication history are monotone under the
    actual promise-array trace. This also covers in-progress workers
    other than the one selected here. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceDeferredBase SourceIOEffects SourceStats
 SourceParallelSelectedStopped SourceParallelSelectedResolve SourceParallelSelectedPublish
 SourceParallelSelectedRelease SourceParallelSelectedDrain
 SourceParallelWorkerStopCleanup SourceParallelWorkerStopSuffix SourceParallelWorkerStopCaller
 SourceParallelRefinedNotificationTransport SourceParallelWorkerRefinedFoundation
 SourceParallelWorkerClaimMachine SourceParallelWorkerStopReachable
 SourceParallelRuntimeCleanupTrace SourceParallelRuntimeCleanupState
 SourceParallelCallerMachine SourceParallelInstallBody SourceParallelWorkerTaskStore
 SourcePromiseCallerScheduler SourcePromiseClaimedScheduler SourcePromiseFineSchedulerExecution
 SourcePromiseFineSchedulerProjection SourcePromiseFineSchedulerTrace SourcePromiseFineGlobalTrace SourcePromiseFineGlobalInvariant
 SourcePromiseFineGlobalExecution SourcePromiseFineInvariant SourcePromiseFineHistory
 SourcePromiseFineHistoryLater SourcePromiseArrayHistory SourcePromiseProtocol
 SourceInstallComputedArray SourceInstallPublicationControl SourceInstallRecordState
 SourceSchedulerQueueActorCounterTicks SourceSchedulerQueueActorPacketOrigin
 SourceSchedulerQueueActorHeldReadPhases SourceSchedulerReadFramedProgress SourceTypedRefProtocol.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceParallelSelectedExact.
Import SourceParallelRefinedNotificationTransport SourceParallelWorkerStopCleanup.
Local Notation caller := (C.caller W.Value).
Definition project s:=Fine.project (PS.shared s).
Definition state runtime:=project (caller runtime).

Lemma refined_step s actor out :
 R.Step s actor out -> state (R.common out)=state (R.common s).
Proof.
 intro Run. destruct Run as
 [s actor birth timing low high At
 |s actor birth timing low high previous requested At Returned Request
 |s actor birth timing low high previous acquired At Returned Acquire
 |s actor birth timing low high raw At Invoke
 |s actor t raw event At Pending Fit Tick
 |s actor birth timing low high At TrueReply
 |s actor birth timing low high At Entry
 |s actor birth timing low high pc out At NotPending Read
 |s actor birth timing low high value At Pending Reply
 |s actor t raw event next At Pending Tick Observe
 |s actor birth timing low high sleeping At Returned FalseReply Count Inactive Wait
 |s actor birth timing low high value At Nonzero Returned FalseReply Count
 |s actor birth timing low high previous released At Returned Inactive Unlock
 |s actor birth timing low high previous acquired At Returned Acquire
 |s actor birth timing low high raw At Invoke
 |s actor birth timing low high answer At Reply];try reflexivity.
 assert (Same:SourceSchedulerQueueActorCounterTicks.routing Body.Packet (L.runtime Body.Packet out)=
   SourceSchedulerQueueActorCounterTicks.routing Body.Packet (R.queue s)).
 { exact (proj1 (proj2 (L.stable Body.Packet actor _ _ Read))). }
 unfold state,project,Fine.project. f_equal.
 change (SourceSchedulerQueueActorPacketOrigin.records Body.Packet (L.runtime Body.Packet out)=SourceSchedulerQueueActorPacketOrigin.records Body.Packet (R.queue s)).
 unfold SourceSchedulerQueueActorPacketOrigin.records,SourceSchedulerQueueActorCounterTicks.scheduler. rewrite Same. reflexivity.
Qed.

Lemma refined s actors out :
 R.Runs s actors out -> state (R.common out)=state (R.common s).
Proof.
 intro Run. induction Run as [s|s actor mid actors out Step Rest IH].
 - reflexivity.
 - rewrite IH. exact (refined_step _ _ _ Step).
Qed.

Lemma stop s actors out :
 SS.Runs s actors out -> state (SS.common out)=state (SS.common s).
Proof.
 intro Run. induction Run as [s|s actor mid actors out Step Rest IH].
 - reflexivity.
 - rewrite IH. destruct Step as [s raw At Invoke|s raw At Tick|s raw old At Tick|
     s raw At Call|s raw At Call|s raw At Call|s At|s actor out Nonzero Worker];try reflexivity.
   exact (refined_step _ _ _ Worker).
Qed.

Lemma completed packet :
 P.Good (SourceInstallRecordState.Done Body.Packet packet)
   (SourceInstallPublicationControl.reference Body.Packet (SourceParallelSelectedPublish.published packet)).
Proof.
 split;[reflexivity|]. intros [|[|i]];reflexivity.
Qed.

Section Program.
Variables (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate jobs:nat).
Local Notation valid := (SourcePromiseFineGlobalInvariant.Valid mode fuel pins ds hash parts (length ds)).
Local Notation history := (PS.Runs mode fuel pins ds hash parts base gate jobs).
Local Notation expected := (SourcePromiseFineHistory.expected mode fuel pins ds hash parts).

Theorem cleanup before after :
 CT.Trace W.Value before after ->
 valid (state before) -> valid (state after).
Proof.
 intros Run [Good [Workers [events Records]]].
 pose proof (CT.projected W.Value _ _ Run) as Progress.
 rewrite (CT.frame W.Value _ _ Run). split.
 - exact (proj1 (AH.history D.Slot _ _ Progress Good)).
 - split.
   + intro owner. exact (SourcePromiseFineInvariant.later mode fuel pins ds hash parts _ owner _ _
       (Workers owner) Progress).
   + exists events. exact (SourcePromiseFineHistoryLater.history mode fuel pins ds hash parts _ _ _ _ _
       Records Progress).
Qed.

Theorem preserved before after :
 history before after -> valid (project before) -> valid (project after).
Proof.
 intros Run Start.
 destruct (PS.actual mode fuel pins ds hash parts base gate jobs _ _ Run)
   as [visits Actual].
 destruct (SourcePromiseClaimedScheduler.history mode fuel pins ds hash parts base gate jobs
   _ _ _ Actual) as [Shared _].
 destruct (SourcePromiseFineSchedulerTrace.projected mode fuel pins ds hash parts base gate jobs
   _ _ _ Shared) as (path & Projected & Members).
 exact (SourcePromiseFineGlobalTrace.valid mode fuel pins ds hash parts (length ds) _ _ _ Projected Start).
Qed.

Lemma initialized stride programs sharedId noMark actors old :
 W.Runs ds hash base gate jobs sharedId noMark
   (W.initial ds hash base gate jobs stride programs) actors old ->
 valid (state (W.common old)).
Proof.
 intro Run. eapply preserved with (before:=PS.initial ds hash base gate jobs).
 - exact (W.caller_history mode fuel pins ds hash parts base gate jobs sharedId noMark
     _ _ _ Run).
 - change (valid (Fine.project (Fine.initial ds hash base gate jobs))).
   rewrite SourcePromiseFineSchedulerProjection.initial. apply SourcePromiseFineGlobalInvariant.initial.
Qed.

Theorem exact_cell after key cell packet :
 0<parts -> valid (project after) ->
 nth_error (SourceParallelSelectedResolve.records after) key=Some cell ->
 P.Good (SourceInstallRecordState.Done Body.Packet packet) (SourceInstallPublicationControl.reference Body.Packet cell) ->
 packet=expected (SourceParallelSelectedResolve.array after) key.
Proof.
 intros Positive [_ [_ [events Run]]] At Good.
 pose proof (SourcePromiseFineHistory.history mode fuel pins ds hash parts _ _ _ _ Positive Run) as History.
 exact (SourceInstallComputedArray.completed Body.Packet (expected (SourceParallelSelectedResolve.array after))
   (length ds) events _ key cell packet History At Good).
Qed.
End Program.

Section Selected.
Variables (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (d:Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate sharedId:nat).
Local Notation ds := (d::[]).
Local Notation valid := (SourcePromiseFineGlobalInvariant.Valid mode fuel pins ds hash parts (length ds)).
Local Notation packet := (SourceParallelSelectedResolve.packet d hash parts).
Local Notation expected := (SourcePromiseFineHistory.expected mode fuel pins ds hash parts).

Theorem interrupted tStart k total times ms ns flush error stopped :
 SourceParallelSelectedStopped.Interrupted mode fuel pins d hash parts base gate sharedId true tStart k total
   times ms ns flush error stopped ->
 valid (state stopped).
Proof.
 intros (old & entry & failed & text & Run & Main & Task & Wait & Lock & Entry &
   Report & Loop & Caught & written & actors & mid & Stop & First & Second & Walk & EffectsNow).
 destruct (SourceParallelWorkerStopCaller.loop_frame mode fuel pins ds hash parts base gate 2 (Datatypes.S k) total
   0 _ _ _ _ _ _ _ Loop eq_refl) as [Caller _].
 eapply cleanup;[exact (proj1 EffectsNow)|].
 rewrite (stop _ _ _ Stop).
 change (valid (state failed)). unfold state. rewrite Caller.
 change (valid (state (R.common entry))). rewrite (refined _ _ _ Lock).
 exact (initialized mode fuel pins ds hash parts base gate 2 _ _ _ _ _ _ Run).
Qed.

Theorem exact_packet tStart k total times ms ns flush error stopped result after :
 0<parts ->
 SourceParallelSelectedStopped.Interrupted mode fuel pins d hash parts base gate sharedId true tStart k total
   times ms ns flush error stopped ->
 SourceParallelSelectedRelease.Completed mode fuel pins d hash parts base gate (caller stopped) result after ->
 valid (project after) /\ packet result=expected (SourceParallelSelectedResolve.array after) 0.
Proof.
 intros Positive RaceRun [Body [Path [Cells Rest]]].
 pose proof (preserved mode fuel pins ds hash parts base gate 2 _ _ Path
   (interrupted _ _ _ _ _ _ _ _ _ _ RaceRun)) as Valid.
 split;[exact Valid|].
 eapply exact_cell with (cell:=SourceParallelSelectedPublish.published (packet result)).
 - exact Positive.
 - exact Valid.
 - rewrite Cells. reflexivity.
 - apply completed.
Qed.

Theorem exact_drain tStart k total times ms ns flush error ts te :
 0<parts -> exists stopped entry mid result runtime after,
 SourceParallelSelectedStopped.Interrupted mode fuel pins d hash parts base gate sharedId true tStart k total
   times ms ns flush error stopped /\
 SourceParallelSelectedDrain.Integrated mode fuel pins d hash parts base gate sharedId tStart k stopped entry
   mid result (SourceStats.add SourceStats.empty 0 ts te) runtime after /\
 SourceParallelSelectedDrain.External mode fuel pins d hash parts base gate sharedId tStart k total times ms ns
   flush error entry mid /\
 valid (state (SourceParallelWorkerTaskStore.runtime after)) /\
 packet result=expected (slots (SourceParallelWorkerTaskStore.runtime after)) 0.
Proof.
 intro Positive.
 destruct (SourceParallelSelectedDrain.drained_fault mode fuel pins d hash parts base gate sharedId
   tStart k total times ms ns flush error ts te Positive)
   as (stopped & entry & mid & result & runtime & after & RaceRun & Integrated & External).
 pose proof Integrated as Copy.
 destruct Copy as (Registered & Timing & Control & Waited & Actual & Complete & _).
 exists stopped,entry,mid,result,runtime,after.
 split;[exact RaceRun|split;[exact Integrated|split;[exact External|]]].
 exact (exact_packet _ _ _ _ _ _ _ _ _ _ _ _ Positive RaceRun Complete).
Qed.
End Selected.
End SourceParallelSelectedExact.
Print Assumptions SourceParallelSelectedExact.cleanup SourceParallelSelectedExact.exact_drain.
