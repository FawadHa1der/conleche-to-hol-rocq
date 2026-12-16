(** Final read of the registered closure and both stored waits after an
    in-flight installation. The worker task table is projected at the
    next loop boundary: the first actor just returned from installTimed,
    while the second was already Returning. No uninterrupted task Round
    is postulated for the earlier interleaving. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceDeferredBase SourceStats SourceIOEffects
 SourceParallelSelectedClaim SourceParallelSelectedStopped SourceParallelSelectedResolve SourceParallelSelectedRelease
 SourceParallelSelectedTiming SourceParallelSelectedPrefix
 SourceParallelRefinedNotificationTransport SourceParallelWorkerClaimMachine
 SourceParallelWorkerRefinedFoundation SourceParallelWorkerStopSuffix
 SourceParallelWorkerStopSuffixInvariant SourceParallelWorkerStopCleanup
 SourceParallelWorkerStopCaller SourceParallelWorkerStopReachable
 SourceParallelWorkerStopStored SourceParallelWorkerStopDrain SourceParallelWorkerStopFinish
 SourceParallelRefinedStopInvariant SourceParallelRefinedStopWorkerFrames
 SourceParallelInstallTaskOrigins SourceParallelInstallSpawnPrefix SourceParallelCallerMachine
 SourceParallelRuntimeAppend SourceParallelRuntimeMachine SourceParallelRuntimeControlledTiming SourceParallelRuntimeControlledLive
 SourceParallelRuntimeControlledInstall SourceParallelRuntimeControlledStopRead
 SourceParallelRuntimeReferences SourceParallelRuntimeLiveProgress
 SourceParallelRuntimeCleanupTrace SourceParallelWorkerTaskStore
 SourceParallelStoredTaskEffects SourceParallelMainStoredDrain
 SourceParallelTaskReport SourceParallelTaskEffects SourceParallelReadWorkerSelection
 SourceParallelReadNextReadyProgram SourceParallelRuntimeNextReadyCursor
 SourceParallelRuntimeNextReadyPrelude SourceSchedulerNextReadyControl SourceSchedulerWorkerControl
 SourceTypedRefProtocol SourceTypedRefGetCall SourceTypedRefOccupiedGet SourceTypedRefReadOnlyValue
 SourceParallelPostCommitIO SourceProcessMain SourceProcessEffects
 SourceParallelRuntimeControlledReport SourceParallelRuntimeControlledLoop
 SourceParallelInstallHeartbeat SourcePromiseReportedProgram SourcePublishedCommit SourceIOMain.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceParallelSelectedDrain.
Import SourceParallelRefinedNotificationTransport SourceParallelWorkerStopCleanup.
Local Notation caller := (C.caller W.Value).
Local Notation stop := (C.stop W.Value).
Local Notation handles := ([0;1]).
Local Notation stats := SourceStats.WStats.

Definition next timing actor task :=
 match R.taskPC task with
 |R.Legacy (W.InstallBoundary _ _ low high _)=>
   Some (SourceParallelWorkerTaskStore.Working (R.origin task) actor (SourceParallelWorkerTaskStore.Loop timing None low high))
 |R.Legacy (W.Returning value low high)=>
   Some (SourceParallelWorkerTaskStore.Working (R.origin task) actor (SourceParallelWorkerTaskStore.Returning value low high))
 |_=>None
 end.

Definition resumed mid timing : SourceParallelWorkerTaskStore.Table := fun i=>
 if Nat.ltb i 2 then
   match SS.tasks mid (Datatypes.S i) with
   |Some task=>next timing (Datatypes.S i) task
   |None=>None
   end
 else None.

Definition observed timing :=
 [SourceParallelTaskEffects.Waited 0 (inr timing); SourceParallelTaskEffects.Waited 1 (inr SourceStats.empty)].

Definition Ready runtime :=
 P.Good true (stop runtime) /\ P.cell (stop runtime)=Some true /\
 G.Available bool unit 1 (stop runtime).

Lemma final_read runtime :
 Ready runtime -> exists out,
 SourceParallelRuntimeControlledStopRead.Call W.Value 1 runtime out true /\ Ready out /\ SourceParallelWorkerStopDrain.Frame runtime out.
Proof.
 intros (Good & Full & Available).
 destruct (SourceTypedRefOccupiedGet.complete bool unit 1 (stop runtime)
   true Good Full Available) as (events & raw & Read & Bound & Valid & Cell & Back & Others).
 exists (SourceParallelRuntimeReferences.stop_changed W.Value runtime raw).
 split;[split;[exists events;exact Read|reflexivity]|].
 split;[exact (conj Valid (conj Cell Back))|repeat split;reflexivity].
Qed.

Section Program.
Variables (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (d:Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate sharedId:nat).
Local Notation ds := (d::[]).
Local Notation initial := (fun k=>C.initial W.Value ds hash base gate 2 (Datatypes.S k) SourceParallelWorkerStopReachable.idle_programs).
Local Notation origin := (SourceParallelWorkerStopDrain.birth sharedId true).
Local Notation timed := (SourceParallelRuntimeControlledTiming.Executed mode fuel pins ds hash parts base gate 2 1 0 0).
Local Notation trace := (SourceParallelRuntimeMachine.Trace W.Value mode fuel pins ds hash parts base gate 2).
Local Notation packet := (SourceParallelSelectedResolve.packet d hash parts).
Local Notation runs := (SourceParallelStoredTaskEffects.Runs mode fuel pins ds hash parts base gate 2 sharedId).
Local Notation step := (SourceParallelWorkerTaskStore.Step mode fuel pins ds hash parts base gate 2 sharedId).
Local Notation site := (SS.ExceptionalStop).
Local Notation installed := (SourceParallelSelectedStopped.installing (origin 0)).
Local Notation returned := (R.task (origin 1) (R.Legacy (W.Returning SourceStats.empty 2 1))).

Lemma preserves_stop before after result timing :
 timed before SourceStats.empty after timing (packet result) None ->
 stop after=stop before.
Proof.
 intros (ts & te & begun & middle & Start & Begin & [Body Frame] & EndClock & Idle & Added).
 rewrite (SourceParallelRuntimeControlledLive.frame 1 _ _ _ _ Idle).
 change (stop middle=stop before). rewrite Frame.
 change (stop begun=stop before). rewrite (SourceParallelRuntimeControlledLive.frame 1 _ _ _ _ Begin). reflexivity.
Qed.

Definition External tStart k total times ms ns flush error entry mid :=
 let start:=SourceParallelInstallSpawnPrefix.countersNew (R.common entry) in
 let t0:=SourceParallelPostCommitIO.t0 times in
 let program:=SourcePromiseReportedProgram.run mode fuel pins (SourcePublishedCommit.counters ds hash parts) ds in
 exists old failed text actors,
 W.Runs ds hash base gate 2 sharedId true
   (W.initial ds hash base gate 2 (Datatypes.S k) SourceParallelWorkerStopReachable.idle_programs)
   SourceParallelSelectedClaim.schedule old /\
 W.mainPC old=SourceParallelInstallSpawnPrefix.RegisterDrain tStart handles /\
 R.Runs (R.embed old) [2;2;2] entry /\
 R.tasks entry 1=Some installed /\
 SS.Runs (SourceParallelWorkerStopCaller.incoming entry tStart handles (SS.drainRef mid) failed true site) actors mid /\
 SourceParallelRuntimeControlledReport.Call 0 ns (SourceParallelInstallHeartbeat.label ds)
   start failed text /\
 SourceParallelRuntimeControlledLoop.Run mode fuel pins ds hash parts base gate 2 0 (Datatypes.S k) total
   t0 program start (SourceParallelWorkerStopReachable.first_trace d total t0 ms ns flush error text) failed [] (Fault error) /\
 forall tail reply,
 Runs (SourceIOMain.main (SourceParallelWorkerStopFinish.first_io d total t0 text tail))
   (SourceIOMain.trace ((Response MonoNanos (inr tStart)::SourceParallelWorkerStopReachable.first_trace d total t0 ms ns flush error text)++
     map embedEvent (SourceParallelWorkerStopFinish.diagnostic error reply)) (inr tt)) (Halted 3).

Definition Registered tStart k stopped entry mid :=
 SourceParallelSelectedPrefix.registered mode fuel pins ds hash parts base gate 2 sharedId true
   (initial k) entry tStart handles (SS.drainRef mid) /\
 SS.origins mid=R.origins entry /\
 SS.tasks mid 1=Some installed /\ SS.tasks mid 2=Some returned /\
 SS.resolveAll mid=true /\ SS.site mid=site /\
 Cleanup mid stopped /\ Effects mid stopped /\ Ready stopped.

Lemma registered tStart k total times ms ns flush error stopped :
 SourceParallelSelectedStopped.Interrupted mode fuel pins d hash parts base gate sharedId true tStart k total
   times ms ns flush error stopped ->
 CT.stopped W.Value stopped ->
 exists entry mid,Registered tStart k stopped entry mid /\
   External tStart k total times ms ns flush error entry mid.
Proof.
 intros (old & entry & failed & text & Run & Main & Task & Wait & Lock & Entry &
   Report & Loop & Caught & _) Stopped.
 destruct Caught as (writes & written & Register & firstActors & blocked & mid & visits &
   Bound & Nonzero & Block & PC & Owner & Busy & ReleaseRun & Trace & Site & All &
   Second & Walk & EffectsNow & SerialNow & Full & Readable).
 pose proof (append _ _ _ Block _ _ ReleaseRun) as Stop.
 pose proof (SourceParallelSelectedPrefix.register mode fuel pins ds hash parts base gate 2 sharedId true
   (Datatypes.S k) SourceParallelWorkerStopReachable.idle_programs _ old 2 _ _ _ _ entry tStart handles writes written
   Run Wait Lock Register) as Registration.
 pose proof (SI.initialized_entry_fit mode fuel pins ds hash parts base gate 2 sharedId
   true (Datatypes.S k) SourceParallelWorkerStopReachable.idle_programs _ old [2;2;2] entry true site Run Lock) as Valid.
 pose proof (SourceParallelWorkerStopCaller.loop_frame mode fuel pins ds hash parts base gate 2 (Datatypes.S k) total
   0 _ _ _ _ _ _ _ Loop eq_refl) as Frame.
 destruct (SourceParallelWorkerStopCaller.transport hash base gate ds 2 entry tStart handles written failed true site
   Frame Valid) as [Start _].
 assert (Begin:SourceParallelSelectedStopped.Active
   (SS.view (SourceParallelWorkerStopCaller.incoming entry tStart handles written failed true site)) (origin 0)).
 { split;[exact (proj1 Entry)|].
   change (SourceParallelSelectedClaim.live_record (caller failed)).
   rewrite (proj1 Frame). exact (proj2 Entry). }
 destruct (SourceParallelSelectedStopped.suffix _ _ _ _ Stop Begin) as [First Ticket].
 change (SS.tasks mid 1=Some installed) in First.
 destruct (SI.preserved hash base gate ds 2 _ _ _ Stop Start) as [_ [Workers _]].
 pose proof (Workers 1 ltac:(discriminate)) as Fit.
 change (S.Required (S.busy (SS.tasks mid) 1) (SS.ref mid) 1) in Fit.
 unfold S.busy in Fit. rewrite First in Fit.
 assert (Origins:forall s actors last,SS.Runs s actors last->SS.origins last=SS.origins s).
 { intros s actors last Steps. induction Steps as [s|s actor a actors last Head Rest IH].
   - reflexivity.
   - rewrite IH. exact (proj1 (proj2 (proj2 (SS.step_resources _ _ _ Head)))). }
 exists entry,mid. split.
 2:{ unfold External. exists old,failed,text. eexists.
     split;[exact Run|split;[exact Main|split;[exact Lock|split;[exact (proj1 Entry)|]]]].
     split;[rewrite (proj1 (SourceParallelWorkerStopStored.kept _ _ _ Stop));exact Stop|].
     split;[exact Report|split;[exact Loop|]].
     intros tail reply. eapply SourceParallelWorkerStopFinish.typed_exit. apply SourceParallelWorkerStopFinish.first_io_fails. }
 split.
 - rewrite (proj1 (SourceParallelWorkerStopStored.kept _ _ _ Stop)). exact Registration.
 - split;[exact (Origins _ _ _ Stop)|].
   split;[exact First|split;[exact Second|split;[exact All|split;[exact Site|]]]].
   split;[exact Walk|split;[exact EffectsNow|]].
   split;[exact (proj1 (proj1 (proj2 EffectsNow)))|split;[exact Stopped|]].
   rewrite (CT.frame W.Value _ _ (proj1 EffectsNow)). exact Fit.
Qed.

Lemma return_round timing before after :
 SourceParallelRuntimeControlledStopRead.Call SourceParallelWorkerTaskStore.Value 1 before after true ->
 SourceParallelWorkerTaskStore.Round mode fuel pins ds hash parts base gate 2 1 0 true
   (SourceParallelWorkerTaskStore.Loop timing None 1 1) before (SourceParallelReadWorkerSelection.events None SourceParallelWorkerStopDrain.search)
   (SourceParallelWorkerTaskStore.Returning timing 1 1) after.
Proof.
 intro Read. eapply SourceParallelWorkerTaskStore.returning with (search:=SourceParallelWorkerStopDrain.search).
 apply SourceParallelReadWorkerSelection.searched.
 eapply SourceParallelReadNextReadyProgram.more with
   (first:=SourceParallelWorkerStopDrain.search) (last:=[]) (next:=after) (middle:=SourceSchedulerNextReadyControl.mkState 1 1 (SourceSchedulerNextReadyControl.Returned None)).
 - apply SourceParallelReadNextReadyProgram.cursor.
   apply SourceParallelRuntimeNextReadyCursor.finished.
   exists after,true. split;[exact Read|split;[reflexivity|split;reflexivity]].
 - constructor.
Qed.

Definition Waited mid timing runtime after :=
 runs (SS.origins mid) 0 (SourceParallelTaskReport.drain handles) (SourceParallelWorkerTaskStore.state runtime (resumed mid timing))
   (observed timing) after tt /\
 SourceParallelWorkerTaskStore.tasks after 0=Some (SourceParallelWorkerTaskStore.Completed (origin 0) (inr timing)) /\
 SourceParallelWorkerTaskStore.tasks after 1=Some (SourceParallelWorkerTaskStore.Completed (origin 1) (inr SourceStats.empty)) /\
 SourceParallelRuntimeControlledStopRead.Call SourceParallelWorkerTaskStore.Value 1 runtime (SourceParallelWorkerTaskStore.runtime after) true /\
 SourceParallelWorkerStopDrain.Frame runtime (SourceParallelWorkerTaskStore.runtime after) /\ Ready (SourceParallelWorkerTaskStore.runtime after).

Lemma wait mid timing runtime :
 SS.tasks mid 1=Some installed -> SS.tasks mid 2=Some returned ->
 Ready runtime -> exists after,Waited mid timing runtime after.
Proof.
 intros First Second ReadyNow.
 destruct (final_read runtime ReadyNow) as (out & Read & Good & Frame).
 set (initialTable:=SourceParallelWorkerTaskStore.state runtime (resumed mid timing)).
 set (waiting:=SourceParallelWorkerTaskStore.updated initialTable 0
   (SourceParallelWorkerTaskStore.Working (origin 0) 1 (SourceParallelWorkerTaskStore.Returning timing 1 1)) out).
 set (firstCell:=SourceParallelWorkerTaskStore.Completed (origin 0) (inr timing)).
 set (secondCell:=SourceParallelWorkerTaskStore.Completed (origin 1) (inr SourceStats.empty)).
 set (first:=SourceParallelWorkerTaskStore.updated waiting 0 firstCell out).
 set (both:=SourceParallelWorkerTaskStore.updated first 1 secondCell out).
 assert (Run:step (SS.origins mid) initialTable
     (SourceParallelWorkerTaskStore.Advanced 0 (SourceParallelReadWorkerSelection.events None SourceParallelWorkerStopDrain.search)) waiting).
 { unfold waiting. eapply SourceParallelWorkerTaskStore.advance with (pc:=SourceParallelWorkerTaskStore.Loop timing None 1 1).
   - change (resumed mid timing 0=Some (SourceParallelWorkerTaskStore.Working (origin 0) 1 (SourceParallelWorkerTaskStore.Loop timing None 1 1))).
     change (match SS.tasks mid 1 with
       |Some task=>next timing 1 task|None=>None end=
        Some (SourceParallelWorkerTaskStore.Working (origin 0) 1 (SourceParallelWorkerTaskStore.Loop timing None 1 1))).
     rewrite First. reflexivity.
   - exact (return_round timing runtime out Read). }
 assert (Reply1:step (SS.origins mid) waiting (SourceParallelWorkerTaskStore.Published 0 timing) first).
 { unfold first,firstCell. eapply SourceParallelWorkerTaskStore.publish with (owner:=1) (low:=1) (high:=1).
   unfold waiting. cbn [SourceParallelWorkerTaskStore.updated SourceParallelWorkerTaskStore.tasks]. apply SourceParallelWorkerTaskStore.put_same. }
 assert (Reply2:step (SS.origins mid) first (SourceParallelWorkerTaskStore.Published 1 SourceStats.empty) both).
 { unfold both,secondCell. eapply SourceParallelWorkerTaskStore.publish with (owner:=2) (low:=2) (high:=1).
   unfold first,waiting,initialTable. cbn [SourceParallelWorkerTaskStore.updated SourceParallelWorkerTaskStore.tasks].
   rewrite !SourceParallelWorkerTaskStore.put_other by discriminate. unfold resumed.
   change (match SS.tasks mid 2 with
     |Some task=>next timing 2 task|None=>None end=
      Some (SourceParallelWorkerTaskStore.Working (origin 1) 2 (SourceParallelWorkerTaskStore.Returning SourceStats.empty 2 1))).
   rewrite Second. reflexivity. }
 assert (Stored1:SourceParallelWorkerTaskStore.tasks first 0=Some firstCell).
 { unfold first. cbn [SourceParallelWorkerTaskStore.updated SourceParallelWorkerTaskStore.tasks]. apply SourceParallelWorkerTaskStore.put_same. }
 assert (Kept1:SourceParallelWorkerTaskStore.tasks both 0=Some firstCell).
 { unfold both. cbn [SourceParallelWorkerTaskStore.updated SourceParallelWorkerTaskStore.tasks]. rewrite SourceParallelWorkerTaskStore.put_other by discriminate. exact Stored1. }
 assert (Stored2:SourceParallelWorkerTaskStore.tasks both 1=Some secondCell).
 { unfold both. cbn [SourceParallelWorkerTaskStore.updated SourceParallelWorkerTaskStore.tasks]. apply SourceParallelWorkerTaskStore.put_same. }
 exists both. split.
 - eapply SourceParallelStoredTaskEffects.progress;[exact Run|]. eapply SourceParallelStoredTaskEffects.progress;[exact Reply1|].
   cbn [SourceParallelTaskReport.drain observed]. eapply SourceParallelStoredTaskEffects.wait_stored;[exact Stored1|].
   eapply SourceParallelStoredTaskEffects.progress;[exact Reply2|]. eapply SourceParallelStoredTaskEffects.wait_stored;[exact Stored2|constructor].
 - exact (conj Kept1 (conj Stored2 (conj Read (conj Frame Good)))).
Qed.

Definition Integrated tStart k stopped entry mid result timing runtime after :=
 Registered tStart k stopped entry mid /\
 timed stopped SourceStats.empty runtime timing (packet result) None /\
 SourceSchedulerWorkerControl.advance stats 1 (SourceSchedulerWorkerControl.mkState stats SourceStats.empty None 1 1 (SourceSchedulerWorkerControl.Install 0))
   (SourceSchedulerWorkerControl.Installed stats None timing)=Some (SourceParallelWorkerTaskStore.control (SourceParallelWorkerTaskStore.Loop timing None 1 1)) /\
 Waited mid timing runtime after /\
 (exists visits,trace stopped visits (SourceParallelWorkerTaskStore.runtime after)) /\
 SourceParallelSelectedRelease.Completed mode fuel pins d hash parts base gate (caller stopped) result
   (caller (SourceParallelWorkerTaskStore.runtime after)) /\
 Q.stored D.Slot (SourceParallelSelectedResolve.ignored result)=Some (Some D.empty) /\
 SourceProcessEffects.Runs (SourceProcessMain.finish 3) (SourceProcessMain.flushTrace++[(SourceProcessEffects.ReadDrain,inr tt);(SourceProcessEffects.CallDrain,inr tt)])
   (SourceProcessEffects.Halted 3).

Theorem drained_fault tStart k total times ms ns flush error ts te :
 0<parts -> exists stopped entry mid result runtime after,
 SourceParallelSelectedStopped.Interrupted mode fuel pins d hash parts base gate sharedId true tStart k total
   times ms ns flush error stopped /\
 Integrated tStart k stopped entry mid result (SourceStats.add SourceStats.empty 0 ts te)
   runtime after /\
 External tStart k total times ms ns flush error entry mid.
Proof.
 intro Positive.
 destruct (SourceParallelSelectedTiming.timed_fault mode fuel pins d hash parts base gate sharedId tStart k total
   times ms ns flush error ts te Positive)
   as (stopped & result & runtime & visits & RaceRun & Stopped & Installed & Trace &
     Complete & Still & Stored).
 destruct (registered _ _ _ _ _ _ _ _ _ _ RaceRun Stopped) as (entry & mid & Reached & ExitTrace).
 pose proof Reached as Facts.
 destruct Facts as (Registration & Origins & First & Second & All & Site & Walk & EffectsNow & ReadyNow).
 assert (Safe:Ready runtime).
 { unfold Ready. rewrite (preserves_stop _ _ _ _ Installed). exact ReadyNow. }
 set (timing:=SourceStats.add SourceStats.empty 0 ts te).
 destruct (wait mid timing runtime First Second Safe) as [after Both].
 pose proof Both as Done.
 destruct Done as (Drained & Reply1 & Reply2 & Read & [Caller _] & _).
 destruct Registration as (events & Steps & Own & Ordered & ticks & reference & Get & Short).
 rewrite Origins in Drained.
 set (e:=SourceParallelInstallSpawnPrefix.entry tStart handles (SourceParallelInstallSpawnPrefix.countersNew (R.common entry))
   (R.origins entry) (SS.drainRef mid)).
 destruct (SourceParallelMainStoredDrain.stored_finish mode fuel pins ds hash parts base gate 2 0 sharedId true
   (initial k) [] _ e [] (SS.drainRef mid) 0 ticks reference (SourceParallelTaskReport.drain handles)
   (SourceParallelWorkerTaskStore.state runtime (resumed mid timing)) (observed timing) after tt 3
   Steps (SourceTypedRefReadOnlyValue.done SourceParallelMainStoredDrain.Drain unit (SS.drainRef mid)) Get Drained)
   as (_ & replies & Keys & Events & Value & StoredReplies & Exit).
 exists stopped,entry,mid,result,runtime,after. split;[exact RaceRun|split;[|exact ExitTrace]].
 split;[exact Reached|split;[exact Installed|split;[reflexivity|split;[exact Both|]]]].
 split.
 - destruct (SourceParallelRuntimeControlledStopRead.actual W.Value mode fuel pins ds hash parts base gate 2 1
     _ _ _ Read) as [tail Tail].
   destruct (SourceParallelRuntimeAppend.append W.Value mode fuel pins ds hash parts base gate 2
     _ _ _ Trace _ _ Tail) as (allVisits & Whole & _).
   exists allVisits. exact Whole.
 - split;[rewrite Caller;exact Complete|exact (conj Stored Exit)].
Qed.
End Program.
End SourceParallelSelectedDrain.
Print Assumptions SourceParallelSelectedDrain.drained_fault.
