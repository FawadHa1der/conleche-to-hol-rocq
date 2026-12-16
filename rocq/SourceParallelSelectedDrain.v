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
Module Race:=SourceParallelSelectedStopped.
Module Resume:=SourceParallelSelectedResolve.
Module Timed:=SourceParallelSelectedTiming.
Module Release:=SourceParallelSelectedRelease.
Module Prefix:=SourceParallelSelectedPrefix.
Module SP:=SourceParallelInstallSpawnPrefix.
Module SC:=SourceParallelWorkerStopCaller.
Module SR:=SourceParallelWorkerStopReachable.
Module SD:=SourceParallelWorkerStopDrain.
Module ST:=SourceParallelWorkerStopStored.
Module T:=SourceParallelWorkerTaskStore.
Module E:=SourceParallelTaskEffects.
Module TE:=SourceParallelStoredTaskEffects.
Module Dn:=SourceParallelTaskReport.
Module MS:=SourceParallelMainStoredDrain.
Module RO:=SourceTypedRefReadOnlyValue.
Module WC:=SourceSchedulerWorkerControl.
Module WS:=SourceParallelReadWorkerSelection.
Module NC:=SourceSchedulerNextReadyControl.
Module StopRead:=SourceParallelRuntimeControlledStopRead.
Module Timing:=SourceParallelRuntimeControlledTiming.
Module Controlled:=SourceParallelRuntimeControlledLive.
Module PM:=SourceProcessMain.
Module PE:=SourceProcessEffects.
Module Finish:=SourceParallelWorkerStopFinish.
Module IM:=SourceIOMain.
Local Notation caller := (C.caller W.Value).
Local Notation stop := (C.stop W.Value).
Local Notation handles := ([0;1]).
Local Notation stats := SourceStats.WStats.

Definition next timing actor task :=
 match R.taskPC task with
 |R.Legacy (W.InstallBoundary _ _ low high _)=>
   Some (T.Working (R.origin task) actor (T.Loop timing None low high))
 |R.Legacy (W.Returning value low high)=>
   Some (T.Working (R.origin task) actor (T.Returning value low high))
 |_=>None
 end.

Definition resumed mid timing : T.Table := fun i=>
 if Nat.ltb i 2 then
   match SS.tasks mid (Datatypes.S i) with
   |Some task=>next timing (Datatypes.S i) task
   |None=>None
   end
 else None.

Definition observed timing :=
 [E.Waited 0 (inr timing); E.Waited 1 (inr SourceStats.empty)].

Definition Ready runtime :=
 P.Good true (stop runtime) /\ P.cell (stop runtime)=Some true /\
 G.Available bool unit 1 (stop runtime).

Lemma final_read runtime :
 Ready runtime -> exists out,
 StopRead.Call W.Value 1 runtime out true /\ Ready out /\ SD.Frame runtime out.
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
Local Notation initial := (fun k=>C.initial W.Value ds hash base gate 2 (Datatypes.S k) SR.idle_programs).
Local Notation origin := (SD.birth sharedId true).
Local Notation timed := (Timing.Executed mode fuel pins ds hash parts base gate 2 1 0 0).
Local Notation trace := (SourceParallelRuntimeMachine.Trace W.Value mode fuel pins ds hash parts base gate 2).
Local Notation packet := (Resume.packet d hash parts).
Local Notation runs := (TE.Runs mode fuel pins ds hash parts base gate 2 sharedId).
Local Notation step := (T.Step mode fuel pins ds hash parts base gate 2 sharedId).
Local Notation site := (SS.ExceptionalStop).
Local Notation installed := (Race.installing (origin 0)).
Local Notation returned := (R.task (origin 1) (R.Legacy (W.Returning SourceStats.empty 2 1))).

Lemma preserves_stop before after result timing :
 timed before SourceStats.empty after timing (packet result) None ->
 stop after=stop before.
Proof.
 intros (ts & te & begun & middle & Start & Begin & [Body Frame] & EndClock & Idle & Added).
 rewrite (Controlled.frame 1 _ _ _ _ Idle).
 change (stop middle=stop before). rewrite Frame.
 change (stop begun=stop before). rewrite (Controlled.frame 1 _ _ _ _ Begin). reflexivity.
Qed.

Definition External tStart k total times ms ns flush error entry mid :=
 let start:=SP.countersNew (R.common entry) in
 let t0:=SourceParallelPostCommitIO.t0 times in
 let program:=SourcePromiseReportedProgram.run mode fuel pins (SourcePublishedCommit.counters ds hash parts) ds in
 exists old failed text actors,
 W.Runs ds hash base gate 2 sharedId true
   (W.initial ds hash base gate 2 (Datatypes.S k) SR.idle_programs)
   SourceParallelSelectedClaim.schedule old /\
 W.mainPC old=SP.RegisterDrain tStart handles /\
 R.Runs (R.embed old) [2;2;2] entry /\
 R.tasks entry 1=Some installed /\
 SS.Runs (SC.incoming entry tStart handles (SS.drainRef mid) failed true site) actors mid /\
 SourceParallelRuntimeControlledReport.Call 0 ns (SourceParallelInstallHeartbeat.label ds)
   start failed text /\
 SourceParallelRuntimeControlledLoop.Run mode fuel pins ds hash parts base gate 2 0 (Datatypes.S k) total
   t0 program start (SR.first_trace d total t0 ms ns flush error text) failed [] (Fault error) /\
 forall tail reply,
 Runs (IM.main (Finish.first_io d total t0 text tail))
   (IM.trace ((Response MonoNanos (inr tStart)::SR.first_trace d total t0 ms ns flush error text)++
     map embedEvent (Finish.diagnostic error reply)) (inr tt)) (Halted 3).

Definition Registered tStart k stopped entry mid :=
 Prefix.registered mode fuel pins ds hash parts base gate 2 sharedId true
   (initial k) entry tStart handles (SS.drainRef mid) /\
 SS.origins mid=R.origins entry /\
 SS.tasks mid 1=Some installed /\ SS.tasks mid 2=Some returned /\
 SS.resolveAll mid=true /\ SS.site mid=site /\
 Cleanup mid stopped /\ Effects mid stopped /\ Ready stopped.

Lemma registered tStart k total times ms ns flush error stopped :
 Race.Interrupted mode fuel pins d hash parts base gate sharedId true tStart k total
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
 pose proof (Prefix.register mode fuel pins ds hash parts base gate 2 sharedId true
   (Datatypes.S k) SR.idle_programs _ old 2 _ _ _ _ entry tStart handles writes written
   Run Wait Lock Register) as Registration.
 pose proof (SI.initialized_entry_fit mode fuel pins ds hash parts base gate 2 sharedId
   true (Datatypes.S k) SR.idle_programs _ old [2;2;2] entry true site Run Lock) as Valid.
 pose proof (SC.loop_frame mode fuel pins ds hash parts base gate 2 (Datatypes.S k) total
   0 _ _ _ _ _ _ _ Loop eq_refl) as Frame.
 destruct (SC.transport hash base gate ds 2 entry tStart handles written failed true site
   Frame Valid) as [Start _].
 assert (Begin:Race.Active
   (SS.view (SC.incoming entry tStart handles written failed true site)) (origin 0)).
 { split;[exact (proj1 Entry)|].
   change (SourceParallelSelectedClaim.live_record (caller failed)).
   rewrite (proj1 Frame). exact (proj2 Entry). }
 destruct (Race.suffix _ _ _ _ Stop Begin) as [First Ticket].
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
     split;[rewrite (proj1 (ST.kept _ _ _ Stop));exact Stop|].
     split;[exact Report|split;[exact Loop|]].
     intros tail reply. eapply Finish.typed_exit. apply Finish.first_io_fails. }
 split.
 - rewrite (proj1 (ST.kept _ _ _ Stop)). exact Registration.
 - split;[exact (Origins _ _ _ Stop)|].
   split;[exact First|split;[exact Second|split;[exact All|split;[exact Site|]]]].
   split;[exact Walk|split;[exact EffectsNow|]].
   split;[exact (proj1 (proj1 (proj2 EffectsNow)))|split;[exact Stopped|]].
   rewrite (CT.frame W.Value _ _ (proj1 EffectsNow)). exact Fit.
Qed.

Lemma return_round timing before after :
 StopRead.Call T.Value 1 before after true ->
 T.Round mode fuel pins ds hash parts base gate 2 1 0 true
   (T.Loop timing None 1 1) before (WS.events None SD.search)
   (T.Returning timing 1 1) after.
Proof.
 intro Read. eapply T.returning with (search:=SD.search).
 apply WS.searched.
 eapply SourceParallelReadNextReadyProgram.more with
   (first:=SD.search) (last:=[]) (next:=after) (middle:=NC.mkState 1 1 (NC.Returned None)).
 - apply SourceParallelReadNextReadyProgram.cursor.
   apply SourceParallelRuntimeNextReadyCursor.finished.
   exists after,true. split;[exact Read|split;[reflexivity|split;reflexivity]].
 - constructor.
Qed.

Definition Waited mid timing runtime after :=
 runs (SS.origins mid) 0 (Dn.drain handles) (T.state runtime (resumed mid timing))
   (observed timing) after tt /\
 T.tasks after 0=Some (T.Completed (origin 0) (inr timing)) /\
 T.tasks after 1=Some (T.Completed (origin 1) (inr SourceStats.empty)) /\
 StopRead.Call T.Value 1 runtime (T.runtime after) true /\
 SD.Frame runtime (T.runtime after) /\ Ready (T.runtime after).

Lemma wait mid timing runtime :
 SS.tasks mid 1=Some installed -> SS.tasks mid 2=Some returned ->
 Ready runtime -> exists after,Waited mid timing runtime after.
Proof.
 intros First Second ReadyNow.
 destruct (final_read runtime ReadyNow) as (out & Read & Good & Frame).
 set (initialTable:=T.state runtime (resumed mid timing)).
 set (waiting:=T.updated initialTable 0
   (T.Working (origin 0) 1 (T.Returning timing 1 1)) out).
 set (firstCell:=T.Completed (origin 0) (inr timing)).
 set (secondCell:=T.Completed (origin 1) (inr SourceStats.empty)).
 set (first:=T.updated waiting 0 firstCell out).
 set (both:=T.updated first 1 secondCell out).
 assert (Run:step (SS.origins mid) initialTable
     (T.Advanced 0 (WS.events None SD.search)) waiting).
 { unfold waiting. eapply T.advance with (pc:=T.Loop timing None 1 1).
   - change (resumed mid timing 0=Some (T.Working (origin 0) 1 (T.Loop timing None 1 1))).
     change (match SS.tasks mid 1 with
       |Some task=>next timing 1 task|None=>None end=
        Some (T.Working (origin 0) 1 (T.Loop timing None 1 1))).
     rewrite First. reflexivity.
   - exact (return_round timing runtime out Read). }
 assert (Reply1:step (SS.origins mid) waiting (T.Published 0 timing) first).
 { unfold first,firstCell. eapply T.publish with (owner:=1) (low:=1) (high:=1).
   unfold waiting. cbn [T.updated T.tasks]. apply T.put_same. }
 assert (Reply2:step (SS.origins mid) first (T.Published 1 SourceStats.empty) both).
 { unfold both,secondCell. eapply T.publish with (owner:=2) (low:=2) (high:=1).
   unfold first,waiting,initialTable. cbn [T.updated T.tasks].
   rewrite !T.put_other by discriminate. unfold resumed.
   change (match SS.tasks mid 2 with
     |Some task=>next timing 2 task|None=>None end=
      Some (T.Working (origin 1) 2 (T.Returning SourceStats.empty 2 1))).
   rewrite Second. reflexivity. }
 assert (Stored1:T.tasks first 0=Some firstCell).
 { unfold first. cbn [T.updated T.tasks]. apply T.put_same. }
 assert (Kept1:T.tasks both 0=Some firstCell).
 { unfold both. cbn [T.updated T.tasks]. rewrite T.put_other by discriminate. exact Stored1. }
 assert (Stored2:T.tasks both 1=Some secondCell).
 { unfold both. cbn [T.updated T.tasks]. apply T.put_same. }
 exists both. split.
 - eapply TE.progress;[exact Run|]. eapply TE.progress;[exact Reply1|].
   cbn [Dn.drain observed]. eapply TE.wait_stored;[exact Stored1|].
   eapply TE.progress;[exact Reply2|]. eapply TE.wait_stored;[exact Stored2|constructor].
 - exact (conj Kept1 (conj Stored2 (conj Read (conj Frame Good)))).
Qed.

Definition Integrated tStart k stopped entry mid result timing runtime after :=
 Registered tStart k stopped entry mid /\
 timed stopped SourceStats.empty runtime timing (packet result) None /\
 WC.advance stats 1 (WC.mkState stats SourceStats.empty None 1 1 (WC.Install 0))
   (WC.Installed stats None timing)=Some (T.control (T.Loop timing None 1 1)) /\
 Waited mid timing runtime after /\
 (exists visits,trace stopped visits (T.runtime after)) /\
 Release.Completed mode fuel pins d hash parts base gate (caller stopped) result
   (caller (T.runtime after)) /\
 Q.stored D.Slot (Resume.ignored result)=Some (Some D.empty) /\
 PE.Runs (PM.finish 3) (PM.flushTrace++[(PE.ReadDrain,inr tt);(PE.CallDrain,inr tt)])
   (PE.Halted 3).

Theorem drained_fault tStart k total times ms ns flush error ts te :
 0<parts -> exists stopped entry mid result runtime after,
 Race.Interrupted mode fuel pins d hash parts base gate sharedId true tStart k total
   times ms ns flush error stopped /\
 Integrated tStart k stopped entry mid result (SourceStats.add SourceStats.empty 0 ts te)
   runtime after /\
 External tStart k total times ms ns flush error entry mid.
Proof.
 intro Positive.
 destruct (Timed.timed_fault mode fuel pins d hash parts base gate sharedId tStart k total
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
 set (e:=SP.entry tStart handles (SP.countersNew (R.common entry))
   (R.origins entry) (SS.drainRef mid)).
 destruct (MS.stored_finish mode fuel pins ds hash parts base gate 2 0 sharedId true
   (initial k) [] _ e [] (SS.drainRef mid) 0 ticks reference (Dn.drain handles)
   (T.state runtime (resumed mid timing)) (observed timing) after tt 3
   Steps (RO.done MS.Drain unit (SS.drainRef mid)) Get Drained)
   as (_ & replies & Keys & Events & Value & StoredReplies & Exit).
 exists stopped,entry,mid,result,runtime,after. split;[exact RaceRun|split;[|exact ExitTrace]].
 split;[exact Reached|split;[exact Installed|split;[reflexivity|split;[exact Both|]]]].
 split.
 - destruct (StopRead.actual W.Value mode fuel pins ds hash parts base gate 2 1
     _ _ _ Read) as [tail Tail].
   destruct (SourceParallelRuntimeAppend.append W.Value mode fuel pins ds hash parts base gate 2
     _ _ _ Trace _ _ Tail) as (allVisits & Whole & _).
   exists allVisits. exact Whole.
 - split;[rewrite Caller;exact Complete|exact (conj Stored Exit)].
Qed.
End Program.
End SourceParallelSelectedDrain.
Print Assumptions SourceParallelSelectedDrain.drained_fault.
