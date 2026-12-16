(** The actual timing enclosure for the outstanding install. Reuse the
    initialized live-machine prefix underlying Main's report. Stop,
    cleanup and the caller-only installation steps leave that component
    alone. The two real live calls reattach to the current runtime. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceDeferredBase SourceIOEffects SourceStats
 SourceParallelSelectedStopped SourceParallelSelectedResolve SourceParallelSelectedRelease
 SourceParallelRefinedNotificationTransport SourceParallelWorkerClaimMachine
 SourceParallelWorkerStopCleanup SourceParallelWorkerStopSuffix
 SourceParallelWorkerStopCaller SourceParallelWorkerStopReachable
 SourceParallelWorkerStopRaceCatch SourceParallelWorkerRefinedFoundation
 SourceParallelCallerMachine SourceParallelPostCommitIO SourceParallelRuntimeCleanupTrace
 SourceParallelInstallSpawnPrefix SourceParallelInstallHeartbeat SourceParallelInstallTiming
 SourcePromiseInstallerControlled SourcePromiseCallerScheduler
 SourceParallelRuntimeMachine SourceParallelRuntimeControlledInstall
 SourceParallelRuntimeAppend SourceParallelRuntimeControlledTiming
 SourceParallelRuntimeTimedLive SourceParallelRuntimeControlledReport
 SourceParallelRuntimeControlledLive SourceParallelRuntimeMixedLive
 SourceParallelRuntimeLiveControl SourceParallelRuntimeLiveProgress
 SourceLiveMachine SourceLiveCommandHistory SourceLiveProgramBounds SourceLiveCommands.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceParallelSelectedTiming.
Import SourceParallelRefinedNotificationTransport SourceParallelWorkerStopCleanup.
Local Notation caller := (C.caller W.Value).
Local Notation live := (C.live W.Value).
Local Notation attach := (SourceParallelRuntimeLiveProgress.attached W.Value).
Local Notation enabled := SourceParallelRuntimeTimedLive.enabled.
Local Notation guarded := (SourceParallelRuntimeControlledLive.Guarded 1).
Local Notation idle := (SourceLiveMachine.Running W.Value (SourceLiveCommands.Return SourceParallelRuntimeMixedLive.Done)).

Lemma no_more events code :
 SourceLiveCommandHistory.Runs W.Value (SourceLiveCommands.Return SourceParallelRuntimeMixedLive.Done) events code -> code=SourceLiveCommands.Return SourceParallelRuntimeMixedLive.Done.
Proof. intro Run. inversion Run;subst;[reflexivity|]. match goal with
 | First:SourceLiveCommandHistory.Step _ (SourceLiveCommands.Return _) _ _ |- _ => inversion First end.
Qed.

Lemma report_idle before after now label text :
 SourceParallelRuntimeControlledReport.Call 0 now label before after text ->
 SourceLiveMachine.actors W.Value (live before) 1=idle -> SourceLiveMachine.actors W.Value (live after) 1=idle.
Proof.
 intros (previous & visits & At & Run & Frame & Returned) Ready.
 destruct (SourceLiveCommandHistory.history W.Value _ _ _ Run 1) as [events History].
 unfold SourceParallelRuntimeMachine.entered in History. cbn [C.live] in History.
 rewrite SourceLiveCommandHistory.local_other in History by discriminate.
 change (SourceLiveMachine.actors SourceParallelRuntimeMixedLive.Value (C.live SourceParallelRuntimeMixedLive.Value before) 1=idle) in Ready.
 rewrite Ready in History.
 pose proof (no_more events _ History) as Equal.
 change (SourceLiveCommandHistory.erase W.Value (SourceLiveMachine.actors W.Value (live after) 1)=SourceLiveCommands.Return SourceParallelRuntimeMixedLive.Done) in Equal.
 destruct (SourceLiveMachine.actors W.Value (live after) 1) as [program|f i next|f i next|f i n next];
   cbn [SourceLiveCommandHistory.erase] in Equal;try discriminate. rewrite Equal. reflexivity.
Qed.

Lemma live_stop s actors out :
 SS.Runs s actors out -> live (SS.common out)=live (SS.common s).
Proof.
 intro Run. induction Run as [s|s actor mid actors out First Rest IH].
 - reflexivity.
 - rewrite IH. destruct First as [s raw At Invoke|s raw At Tick|s raw old At Tick|
     s raw At Call|s raw At Call|s raw At Call|s At|s actor out Nonzero Worker];try reflexivity.
   destruct Worker;reflexivity.
Qed.

Lemma transfer active program before after current :
 live current=live before -> guarded active program before after ->
 guarded active program current (attach current (live after)).
Proof.
 unfold SourceParallelRuntimeControlledLive.Guarded. destruct active.
 - intros Same (previous & visits & At & Run & Frame & Returned).
   change (C.live SourceParallelRuntimeMixedLive.Value current=C.live SourceParallelRuntimeMixedLive.Value before) in Same.
   exists previous,visits. split;[rewrite Same;exact At|split].
   + unfold SourceParallelRuntimeMachine.entered. cbn [C.live]. rewrite Same. exact Run.
   + split;[reflexivity|exact Returned].
 - intros Same Equal. subst after. rewrite <-Same. apply SourceParallelRuntimeLiveProgress.attached_same.
Qed.

Section Program.
Variables (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (d:Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate:nat).
Local Notation ds := (d::[]).
Local Notation trace := (SourceParallelRuntimeMachine.Trace W.Value mode fuel pins ds hash parts base gate 2).
Local Notation fresh := (fun k=>C.initial W.Value ds hash base gate 2 (Datatypes.S k) SourceParallelWorkerStopReachable.idle_programs).
Local Notation join := (SourceParallelRuntimeAppend.append W.Value mode fuel pins ds hash parts base gate 2).
Local Notation run := (SourceParallelRuntimeControlledLive.actual mode fuel pins ds hash parts base gate 2 1).
Local Notation call := (SourceParallelRuntimeControlledLive.complete mode fuel pins ds hash parts base gate 2 1).
Local Notation packet := (SourceParallelSelectedResolve.packet d hash parts).
Local Notation timed := (SourceParallelRuntimeControlledTiming.Executed mode fuel pins ds hash parts base gate 2 1 0 0).

Lemma live_prefix sharedId tStart k total times ms ns flush error stopped :
 SourceParallelSelectedStopped.Interrupted mode fuel pins d hash parts base gate sharedId true tStart k total
   times ms ns flush error stopped ->
 exists previous visits,trace (fresh k) visits previous /\ live stopped=live previous /\
 SourceLiveMachine.actors W.Value (live previous) 1=idle.
Proof.
 intros (old & entry & failed & text & Run & Main & Task & Wait & Lock & Entry &
   Actual & Loop & Caught & written & actors & mid & Stop & First & Second & Walk & EffectsNow).
 assert (Same:live (fresh k)=live (SourceParallelInstallSpawnPrefix.countersNew (R.common entry))).
 { change (live (fresh k)=live (R.common entry)).
   rewrite (SourceParallelWorkerStopRaceCatch.refined_live _ _ _ Lock),R.embedded_common,
     (SourceParallelWorkerStopRaceCatch.claim_live _ _ _ _ _ _ _ _ _ _ Run). reflexivity. }
 pose proof (SourceParallelWorkerStopRaceCatch.reattach _ failed (fresh k) _ _ _ Same Actual) as Reported.
 destruct (SourceParallelRuntimeControlledReport.actual mode fuel pins ds hash parts base gate 2 0 _ _ _ _ _ Reported)
   as [visits Trace].
 exists (attach (fresh k) (live failed)),visits. split;[exact Trace|split].
 - rewrite (CT.frame W.Value _ _ (proj1 EffectsNow)).
   change (live (SS.common mid)=live failed). rewrite (live_stop _ _ _ Stop). reflexivity.
 - exact (report_idle _ _ _ _ _ Reported eq_refl).
Qed.

Lemma live_calls k before ts te previous visits :
 trace (fresh k) visits previous -> live before=live previous ->
 SourceLiveMachine.actors W.Value (live previous) 1=idle ->
 exists begun ended,
 guarded (enabled before) (SourceLiveCommands.begin 0 0 ts) before begun /\
 caller begun=caller before /\ C.stop W.Value begun=C.stop W.Value before /\
 forall body,live body=live begun ->
 guarded (enabled before) (SourceLiveCommands.idle 0) body (attach body ended).
Proof.
 intros Prefix Same Ready.
 destruct (call (enabled before) (SourceLiveCommands.begin 0 0 ts) (Datatypes.S k) SourceParallelWorkerStopReachable.idle_programs
   visits previous SourceParallelRuntimeMixedLive.Done Prefix Ready (SourceLiveProgramBounds.begin _ _ 0 0 ts))
   as (first & Begin & Returned).
 assert (Idle:SourceLiveMachine.actors W.Value (live first) 1=idle).
 { destruct (enabled before) eqn:Toggle;try rewrite Toggle in Returned;exact Returned. }
 destruct (run _ _ _ _ Begin) as (start & Start).
 destruct (join _ _ _ Prefix _ _ Start) as (joined & Joined & _).
 destruct (call (enabled before) (SourceLiveCommands.idle 0) (Datatypes.S k) SourceParallelWorkerStopReachable.idle_programs
   joined first SourceParallelRuntimeMixedLive.Done Joined Idle (SourceLiveProgramBounds.idle _ _ 0))
   as (last & EndCall & Finished).
 exists (attach before (live first)),(live last).
 split;[exact (transfer _ _ _ _ _ Same Begin)|split;[reflexivity|split;[reflexivity|]]].
 intros body Body. exact (transfer _ _ _ _ body Body EndCall).
Qed.

Theorem timed_fault sharedId tStart k total times ms ns flush error ts te :
 0<parts -> exists stopped result after visits,
 SourceParallelSelectedStopped.Interrupted mode fuel pins d hash parts base gate sharedId true tStart k total
   times ms ns flush error stopped /\
 CT.stopped W.Value stopped /\
 timed stopped SourceStats.empty after (SourceStats.add SourceStats.empty 0 ts te)
   (packet result) None /\
 trace stopped visits after /\
 SourceParallelSelectedRelease.Completed mode fuel pins d hash parts base gate (caller stopped) result (caller after) /\
 CT.stopped W.Value after /\
 Q.stored D.Slot (SourceParallelSelectedResolve.ignored result)=Some (Some D.empty).
Proof.
 intro Positive.
 destruct (SourceParallelSelectedRelease.installed_fault mode fuel pins d hash parts base gate sharedId
   tStart k total times ms ns flush error Positive)
   as (stopped & result & installed & path & RaceRun & Stopped & [Body Frame] & Run &
     Complete & Still & Stored).
 destruct (live_prefix _ _ _ _ _ _ _ _ _ _ RaceRun)
   as (previous & visits & Prefix & Same & Idle).
 destruct (live_calls k stopped ts te previous visits Prefix Same Idle)
   as (begun & ended & Begin & Caller & Stop & Finish).
 set (middle:=C.scheduled W.Value begun (caller installed)).
 pose proof (Finish middle eq_refl) as EndCall.
 destruct (run _ _ _ _ Begin) as [first Start].
 destruct (run _ _ _ _ EndCall) as [last EndTrace].
 assert (Path:PS.Runs mode fuel pins ds hash parts base gate 2 (caller begun) (caller installed)).
 { rewrite Caller. exact (proj1 (proj2 Complete)). }
 destruct (C.lift W.Value mode fuel pins ds hash parts base gate 2 _ _ Path begun eq_refl)
   as [inner Inside].
 pose proof (SourceParallelRuntimeMachine.included W.Value mode fuel pins ds hash parts base gate 2 _ _ _ Inside) as Middle.
 destruct (join _ _ _ Start _ _ Middle) as (joined & Joined & _).
 destruct (join _ _ _ Joined _ _ EndTrace) as (allVisits & All & _).
 exists stopped,result,(attach middle ended),allVisits.
 split;[exact RaceRun|split;[exact Stopped|split]].
 - exists ts,te,begun,middle.
   split;[apply SourceParallelInstallTiming.clock_reply|split;[exact Begin|split]].
   + split;[|reflexivity]. change (SourcePromiseInstallerControlled.Executed mode fuel pins
       ds hash parts base gate 2 1 0 (caller begun) (caller installed) (packet result) None).
     rewrite Caller. exact Body.
   + split;[apply SourceParallelInstallTiming.clock_reply|exact (conj EndCall eq_refl)].
 - split;[exact All|split;[exact Complete|split;[|exact Stored]]].
   change (CT.stopped W.Value begun). unfold CT.stopped. rewrite Stop. exact Stopped.
Qed.
End Program.
End SourceParallelSelectedTiming.
Print Assumptions SourceParallelSelectedTiming.timed_fault.
