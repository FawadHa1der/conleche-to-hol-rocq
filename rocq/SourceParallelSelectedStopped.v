(** Carry an outstanding installation through Main's first failing
    heartbeat, the occupied-mutex stop and Main's promise walk. The
    waiting worker reaches Returning. The worker that already won
    tryTake keeps both its own InstallBoundary and the record ticket. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceDeferredBase SourceStats SourceIOEffects
 SourceParallelRefinedNotificationTransport SourceParallelWorkerClaimMachine
 SourceParallelWorkerRefinedFoundation SourceParallelWorkerStopReachable
 SourceParallelWorkerStopRaceCatch SourceParallelInstallSpawnPrefix
 SourceParallelInstallTaskOrigins SourceParallelRuntimeControlledLoop
 SourceParallelRuntimeControlledReport SourceParallelInstallHeartbeat
 SourceParallelPostCommitIO SourcePublishedCommit SourcePromiseReportedProgram
 SourceParallelCallerMachine SourceParallelSelectedClaim
 SourceParallelWorkerStopCaller SourceParallelWorkerStopCleanup
 SourceParallelWorkerStopSuffix SourceParallelRuntimeCleanupTrace
 SourceParallelRuntimeCleanupState SourceSchedulerMutex
 SourcePromiseCallerScheduler SourcePromiseFinePhase SourcePromiseFineSchedulerExecution
 SourceSchedulerQueueActorState SourceSchedulerQueueActorPacketOrigin
 SourceSchedulerQueueActorCounterTicks SourceSchedulerQueueActorHeldReadPhases
 SourceSchedulerReadFramedProgress SourceSchedulerGlobalState SourceSchedulerRoutedState SourceSchedulerRawDeferredState
 SourceParallelInstallBody SourceTypedRefProtocol.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceParallelSelectedStopped.
Import SourceParallelRefinedNotificationTransport SourceParallelWorkerStopCleanup.
Local Notation caller := (C.caller W.Value).

Definition installing birth :=
 R.task birth (R.Legacy (W.InstallBoundary SourceStats.empty None 1 1 0)).
Definition Active s birth :=
 R.tasks s 1=Some (installing birth) /\ SourceParallelSelectedClaim.live_record (caller (R.common s)).

Lemma held s actor out :
 R.Step s actor out ->
 SourceParallelSelectedClaim.live_record (caller (R.common s)) -> SourceParallelSelectedClaim.live_record (caller (R.common out)).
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
 |s actor birth timing low high answer At Reply];intro Status;try exact Status.
 destruct Status as (Records & Idle & PendingNow & Wait & Empty).
 assert (Same:SourceSchedulerQueueActorCounterTicks.routing Body.Packet (L.runtime Body.Packet out)=
   SourceSchedulerQueueActorCounterTicks.routing Body.Packet (R.queue s)).
 { exact (proj1 (proj2 (L.stable Body.Packet actor _ _ Read))). }
 split.
 - change (SourceSchedulerQueueActorPacketOrigin.records Body.Packet (L.runtime Body.Packet out)=[SourceParallelSelectedClaim.held]).
   unfold SourceSchedulerQueueActorPacketOrigin.records,SourceSchedulerQueueActorCounterTicks.scheduler. rewrite Same. exact Records.
 - split;[exact Idle|split;[exact PendingNow|split;[exact Wait|]]].
   change (SourceParallelSelectedClaim.buffer (L.runtime Body.Packet out)=[]). unfold SourceParallelSelectedClaim.buffer.
   rewrite Same. exact Empty.
Qed.

Lemma untouched s actor out birth :
 R.Step s actor out -> R.tasks s 1=Some (installing birth) ->
 R.tasks out 1=Some (installing birth).
Proof.
 intros Run At. destruct (Nat.eq_dec 1 actor) as [Same|Other].
 - subst actor. exfalso. destruct Run;rewrite At in H;
     try discriminate;injection H as Eq;subst t;exact H0.
 - rewrite (R.step_other _ _ _ Run 1 Other). exact At.
Qed.

Lemma active s actors out birth :
 R.Runs s actors out -> Active s birth -> Active out birth.
Proof.
 intro Run. induction Run as [s|s actor mid actors out Step Rest IH];intro Before.
 - exact Before.
 - apply IH. destruct Before as [Task Ticket].
   exact (conj (untouched _ _ _ _ Step Task) (held _ _ _ Step Ticket)).
Qed.

Lemma preserve s actor out birth :
 SS.Step s actor out -> Active (SS.view s) birth -> Active (SS.view out) birth.
Proof.
 intro Run. destruct Run as [s raw At Invoke|s raw At Tick|s raw old At Tick|
   s raw At Call|s raw At Call|s raw At Call|s At|s actor out Nonzero Step];
   intro Before;try exact Before.
 - destruct Before as [Task Ticket]. split;[|exact Ticket].
   change (option_map wake_task (R.tasks (SS.view s) 1)=Some (installing birth)).
   rewrite Task. reflexivity.
 - rewrite SS.view_lift.
   destruct Before as [Task Ticket].
   exact (conj (untouched _ _ _ _ Step Task) (held _ _ _ Step Ticket)).
Qed.

Lemma suffix s actors out birth :
 SS.Runs s actors out -> Active (SS.view s) birth -> Active (SS.view out) birth.
Proof.
 intro Run. induction Run as [s|s actor mid actors out Step Rest IH];intro Before.
 - exact Before.
 - apply IH. exact (preserve _ _ _ _ Step Before).
Qed.

Section Workers.
Variables (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (d:Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate sharedId:nat) (noMark:bool)
 (tStart k total:nat) (times:SourceParallelPostCommitIO.Times)
 (ms ns:nat) (flush:bool) (error:Text).
Local Notation ds := (d::[]).
Local Notation stride := (Datatypes.S k).
Local Notation initial := (W.initial ds hash base gate 2 stride SourceParallelWorkerStopReachable.idle_programs).
Local Notation history := (W.Runs ds hash base gate 2 sharedId noMark initial).
Local Notation birth := (fun lane => SourceParallelInstallTaskOrigins.origin lane SourceParallelInstallTaskOrigins.Dedicated (SourceParallelInstallTaskOrigins.worker sharedId noMark lane)).
Local Notation first := (W.task (birth 0) (W.InstallBoundary SourceStats.empty None 1 1 0)).
Local Notation second := (W.task (birth 1) (W.WaitBoundary SourceStats.empty 2 1)).
Local Notation prefix := SourceParallelSelectedClaim.schedule.
Local Notation t0 := (SourceParallelPostCommitIO.t0 times).
Local Notation start := (fun entry => SourceParallelInstallSpawnPrefix.countersNew (R.common entry)).
Local Notation events := (SourceParallelWorkerStopReachable.first_trace d total t0 ms ns flush error).
Local Notation program := (SourcePromiseReportedProgram.run mode fuel pins
 (SourcePublishedCommit.counters ds hash parts) ds).
Local Notation caught := (SourceParallelWorkerStopRaceCatch.Caught mode fuel pins d [] hash parts base gate 2 sharedId
 noMark tStart).

Definition Interrupted out :=
 exists old entry failed text,
 history prefix old /\ W.mainPC old=SourceParallelInstallSpawnPrefix.RegisterDrain tStart [0;1] /\
 W.workers old 1=Some first /\ W.workers old 2=Some second /\
 R.Runs (R.embed old) [2;2;2] entry /\ Active entry (birth 0) /\
 SourceParallelRuntimeControlledReport.Call 0 ns (SourceParallelInstallHeartbeat.label ds)
   (start entry) failed text /\
 SourceParallelRuntimeControlledLoop.Run mode fuel pins ds hash parts base gate 2 0 stride total
   t0 program (start entry) (events text) failed [] (Fault error) /\
 caught entry [0;1] 2 (birth 1) SourceStats.empty 2 1 failed out /\
 exists written actors mid,
 SS.Runs (SourceParallelWorkerStopCaller.incoming entry tStart [0;1] written failed true SS.ExceptionalStop)
   actors mid /\
 SS.tasks mid 1=Some (installing (birth 0)) /\
 SS.tasks mid 2=Some (R.task (birth 1) (R.Legacy (W.Returning SourceStats.empty 2 1))) /\
 Cleanup mid out /\ Effects mid out.

Theorem interrupted :
 exists out,Interrupted out /\ SourceParallelSelectedClaim.live_record (caller out) /\
 Serial 1 out /\ CT.stopped W.Value out.
Proof.
 destruct (SourceParallelSelectedClaim.installed_boundary d hash base gate sharedId noMark tStart k)
   as (old & Run & Main & Task & Wait & Free & Held).
 destruct (SourceParallelWorkerStopRaceCatch.exhausted_fault mode fuel pins d [] hash parts base gate 2 sharedId noMark
   tStart k total times ms ns flush error prefix old [0;1] 2 (birth 1) SourceStats.empty 2 1
   Run Main Wait Free)
   as (entry & failed & text & out & Lock & Registered & Locked & Report & Loop & Caught).
 assert (Entry:Active entry (birth 0)).
 { eapply active;[exact Lock|]. split;[exact (R.embedded_task_at old 1 _ Task)|exact Held]. }
 pose proof Caught as Copy.
 destruct Copy as (writes & written & Register & firstActors & blocked & mid & visits &
   Bound & Nonzero & Block & PC & Owner & Busy & Release & Trace & Site & All &
   Returned & Walk & EffectsNow & SerialNow & Stopped & Full).
 pose proof (append _ _ _ Block _ _ Release) as Stop.
 destruct (SourceParallelWorkerStopCaller.loop_frame mode fuel pins ds hash parts base gate 2 stride total 0
   t0 program (start entry) (events text) failed [] (Fault error) Loop eq_refl)
   as [Caller _].
 assert (Begin:Active (SS.view
   (SourceParallelWorkerStopCaller.incoming entry tStart [0;1] written failed true SS.ExceptionalStop)) (birth 0)).
 { split;[exact (proj1 Entry)|]. change (SourceParallelSelectedClaim.live_record (caller failed)).
   rewrite Caller. exact (proj2 Entry). }
 destruct (suffix _ _ _ _ Stop Begin) as [First Live].
 exists out. split.
 - exists old,entry,failed,text. split;[exact Run|split;[exact Main|split;[exact Task|]]].
   split;[exact Wait|split;[exact Lock|split;[exact Entry|split;[exact Report|]]]].
   split;[exact Loop|split;[exact Caught|]].
   exists written. eexists. exists mid. split;[exact Stop|].
   exact (conj First (conj Returned (conj Walk EffectsNow))).
 - split;[|exact (conj SerialNow Stopped)].
   rewrite (CT.frame W.Value _ _ (proj1 EffectsNow)). exact Live.
Qed.
End Workers.
End SourceParallelSelectedStopped.
Print Assumptions SourceParallelSelectedStopped.interrupted.
