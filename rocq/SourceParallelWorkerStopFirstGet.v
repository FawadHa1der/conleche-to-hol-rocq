(** The first acquisition on a nonempty input can reach SelfInstall
    with no foreign steps. The occupied Free reference is read, duplicated
    and put back, then claimed by the actual tryTake callback. We lift the
    ticks into the caller scheduler, use the controlled installer, return
    its continuation to the queue, and update the actual commit counters.

    This is a finite source execution with Main selected first and live
    instrumentation disabled. It does not establish arbitrary interference
    or that every execution completes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceDeferredBase SourceDependencyGraph SourceStats
 SourceParallelWorkerStopAcquired SourceParallelWorkerStopReachable
 SourceParallelWorkerStopCleanup SourceParallelRefinedNotificationTransport
 SourceParallelWorkerClaimMachine SourceParallelCallerMachine SourceParallelInstallBody
 SourceParallelInstallTiming SourceParallelRuntimeMixedLive SourceParallelRuntimeTimedLive
 SourceParallelRuntimeControlledTiming SourceParallelRuntimeControlledSelfTiming
 SourceParallelRuntimeControlledInstall SourceParallelRuntimeControlledLive
 SourceParallelRuntimeControlledGet SourceParallelRuntimeControlledAcquire
 SourceParallelRuntimeControlledCommit SourceParallelRuntimeControlledDefer
 SourceParallelRuntimeCounterControl SourceParallelRuntimeSelfControl
 SourceParallelRuntimeReferences SourceParallelRuntimeSelfTiming
 SourcePromiseCallerScheduler SourcePromiseCallerPhysical SourcePromiseAcquirePrelude
 SourcePromiseClaimAcquired SourcePromiseFineSchedulerExecution SourcePromiseFinePhase
 SourcePromiseRecordCall SourcePromiseRecordCommand SourcePromiseRecordTicks
 SourcePromiseRecordProgress SourcePromiseRecordProtocol SourcePromisePublishFootprint
 SourcePromiseInstallerResources SourcePromiseInstallerControlled
 SourcePromiseInstallerRetainedResources SourcePromiseCallerControlledDefer
 SourceInstallCallerControl SourceInstallPublicationControl SourceInstallPublicationArray
 SourceInstallRecordState SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefTickRuns
 SourceSchedulerQueueActorPublicationStep SourceSchedulerQueueActorAmbientExecution
 SourceSchedulerQueueActorPacketOrigin ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelWorkerStopFirstGet.
Import SourceParallelRefinedNotificationTransport SourceParallelWorkerStopCleanup.
Local Notation RecordValue := (SourceInstallRecordState.RecordState Body.Packet).
Local Notation ref := (SourceInstallPublicationControl.reference Body.Packet).
Local Notation free := (SourceInstallRecordState.Free Body.Packet).
Local Notation peek := SourcePromiseRecordCall.Peek.
Local Notation take := SourcePromiseRecordCall.Take.
Local Notation silent := SourcePromiseRecordCommand.silent.
Local Notation records := (fun s => Fine.records (PS.shared s)).
Local Notation ticks := (SourceTypedRefTickRuns.Runs RecordValue bool).
Local Notation phase := SourceParallelWorkerStopAcquired.phase.
Local Notation Ready := (SourcePromiseInstallerResources.Ready 0).
Local Notation caller := (C.caller W.Value).
Local Notation idle := SourcePromiseFinePhase.Idle.

Definition reply command := match command with
 |SourcePromiseRecordCall.Peek=>SourcePromiseRecordCall.Peeked None
 |SourcePromiseRecordCall.Take=>SourcePromiseRecordCall.Taken true
 end.

(** The read leaves the reference physically full for tryTake. *)
Lemma occupied command (s:P.State RecordValue bool) :
 P.cell s=Some free ->
 P.threads s 0=SourceTypedRefHistory.waiting RecordValue bool
   (SourcePromiseRecordCommand.operation command) ->
 exists events out, ticks s events out /\
 SourcePromiseRecordProtocol.Reply 0 command out (reply command) /\
 (command=peek -> P.cell out=Some free).
Proof.
 destruct command; intros Full Waiting.
 - change (P.threads s 0=P.WaitingGet) in Waiting.
   set (mid:=P.mkState None (P.replace (P.threads s) 0 (P.HeldGet free false))).
   assert (First : P.tick 0 s=Some (mid,silent)).
   { unfold P.tick. rewrite Waiting, Full. reflexivity. }
   assert (Held : P.threads mid 0=P.HeldGet free false).
   { unfold mid. cbn [P.threads]. apply P.same. }
   destruct (SourceTypedRefTickRuns.reader RecordValue bool mid 0 free false Held)
     as (events & out & Later & Bound & Cell & Result & Others).
   exists ((0,silent)::events),out. split.
   + eapply SourceTypedRefTickRuns.more; [exact First|exact Later].
   + split; [apply SourcePromiseRecordProtocol.peek with (value:=free);exact Result|].
     intro. exact Cell.
 - destruct (SourceTypedRefTickRuns.modify_two RecordValue bool s 0
     (SourceInstallRecordState.take Body.Packet) free Full Waiting) as (out & Run & Result).
   eexists. exists out. split; [exact Run|split].
   + apply SourcePromiseRecordProtocol.take. exact Result.
   + discriminate.
Qed.

Section Program.
Variables (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (d:Declaration) (rest:list Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate jobs:nat).
Local Notation ds := (d::rest).
Local Notation first := (PS.initial ds hash base gate jobs).
Local Notation prefix := (PS.Runs mode fuel pins ds hash parts base gate jobs first).
Local Notation call := (SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base
 gate jobs 0 0).
Local Notation step := (SourcePromiseRecordCall.Step mode fuel pins ds hash parts base
 gate jobs 0 0).
Local Notation position := SourcePromiseRecordCall.state.
Local Notation begin := SourcePromiseRecordCall.Begin.
Local Notation waiting := SourcePromiseRecordCall.Waiting.
Local Notation done := SourcePromiseRecordCall.Done.
Local Notation start := (C.initial W.Value ds hash base gate jobs 0
 SourceParallelWorkerStopReachable.idle_programs).

Lemma first_free :
 exists cell, nth_error (records first) 0=Some cell /\ P.cell (ref cell)=Some free.
Proof.
 change (exists cell, nth_error (SourceInstallPublicationArray.initial Body.Packet
   (length (SourceDependencyGraph.run hash base gate ds jobs))) 0=Some cell /\
   P.cell (ref cell)=Some free).
 rewrite SourceDependencyGraph.size. exists (SourceInstallPublicationControl.initial Body.Packet).
 split; reflexivity.
Qed.

(** Track the actual updated cell, including its physical value.
    A generic entry-availability theorem alone would also admit an
    empty reference occupied by a different caller. *)
Lemma invoke before cell command :
 prefix before -> PS.pending before 0=None ->
 nth_error (records before) 0=Some cell -> P.cell (ref cell)=Some free ->
 exists mid next,
 step (position before (begin command)) (position mid (waiting command)) /\
 prefix mid /\ nth_error (records mid) 0=Some next /\ PS.pending mid 0=Some 0 /\
 P.cell (ref next)=Some free /\
 P.threads (ref next) 0=SourceTypedRefHistory.waiting RecordValue bool
   (SourcePromiseRecordCommand.operation command) /\
 SourcePromisePublishFootprint.Frame before mid.
Proof.
 intros Prefix Pending At Full.
 pose proof (SourcePromiseCallerPhysical.initialized mode fuel pins ds hash parts base
   gate jobs before Prefix) as Valid.
 pose proof (PS.available mode fuel pins ds hash parts base gate jobs before 0 Prefix
   Pending 0 cell At) as Available.
 set (op:=SourcePromiseRecordCommand.operation command).
 set (raw:=P.update (ref cell) 0 (SourceTypedRefHistory.waiting RecordValue bool op)).
 assert (Issue : SourceTypedRefHistory.invoke RecordValue bool 0 op (ref cell)=Some raw).
 { unfold SourceTypedRefHistory.invoke. destruct Available as [Idle|[value Returned]].
   - rewrite Idle. reflexivity.
   - rewrite Returned. reflexivity. }
 set (next:=SourceInstallPublicationControl.kept Body.Packet cell raw).
 assert (Physical : SourceInstallPublicationArray.Step Body.Packet (records before) (0,silent)
   (ExportRoundsSet.set (SourceInstallPublicationControl.State Body.Packet)
     (records before) 0 next)).
 { eapply SourceInstallPublicationArray.indexed; [exact At|].
   apply SourcePromiseRecordCommand.physical with (command:=command) (owner:=0).
   exact Issue. }
 destruct (SourceSchedulerQueueActorPublicationStep.complete Body.Packet hash base gate
   ds jobs (SourcePromiseCallerPhysical.scheduler before) 0 silent _ (proj1 Valid) Physical)
   as (scheduler & Selected & Changed & Cursor & Stable).
 set (mid:=PS.recorded before (SourcePromiseRecordCall.action command 0) scheduler
   (SourceInstallCallerControl.replace (PS.pending before) 0 (Some 0))).
 assert (Run : step (position before (begin command)) (position mid (waiting command))).
 { eapply SourcePromiseRecordCall.invoke with (cell:=cell) (next:=next) (event:=silent).
   - exact Pending.
   - exact At.
   - apply SourcePromiseRecordCommand.invoked. exact Issue.
   - apply SourceSchedulerQueueActorAmbientExecution.primitive. exact Selected.
   - exact Changed. }
 exists mid,next. split; [exact Run|split].
 - eapply SourcePromiseClaimAcquired.append; [exact Prefix|].
   eapply (SourcePromiseRecordCall.actual mode fuel pins ds hash parts base gate jobs 0 0
     (position before (begin command)) (position mid (waiting command))).
   eapply SourcePromiseRecordCall.more; [exact Run|constructor].
 - split.
   + change (nth_error (SourceSchedulerQueueActorPacketOrigin.records Body.Packet
       scheduler) 0=Some next).
     unfold SourceSchedulerQueueActorPacketOrigin.records. rewrite Changed.
     eapply SourceInstallPublicationArray.same. exact At.
   + split; [apply SourceInstallCallerControl.same|split; [exact Full|split]].
     * reflexivity.
     * apply SourcePromisePublishFootprint.recorded. exact Stable.
Qed.

Lemma answered before cell command :
 prefix before -> PS.pending before 0=None ->
 nth_error (records before) 0=Some cell -> P.cell (ref cell)=Some free ->
 exists after last,
 call (position before (begin command)) (position after (done (reply command))) /\
 prefix after /\ PS.pending after 0=None /\
 nth_error (records after) 0=Some last /\
 (command=peek -> P.cell (ref last)=Some free) /\
 SourcePromisePublishFootprint.Frame before after.
Proof.
 intros Prefix Pending At Full.
 destruct (invoke before cell command Prefix Pending At Full)
   as (mid & next & First & Mid & Next & Busy & Cell & Waiting & Frame).
 destruct (occupied command (ref next) Cell Waiting)
   as (events & raw & Ticks & Reply & Read).
 pose proof (SourcePromiseCallerPhysical.initialized mode fuel pins ds hash parts base gate
   jobs mid Mid) as Valid.
 destruct (SourcePromiseRecordTicks.history mode fuel pins ds hash parts base gate jobs 0 0
   command _ _ _ Ticks mid next Valid Next eq_refl Busy)
   as (finished & last & Calls & Last & Reference & Same & Saved).
 assert (Run : call (position before (begin command))
   (position (PS.resumed finished 0) (done (reply command)))).
 { eapply SourcePromiseRecordCall.more; [exact First|].
   eapply SourcePromiseRecordProgress.append; [exact Calls|].
   eapply SourcePromiseRecordCall.more with (mid:=position (PS.resumed finished 0)
     (done (reply command))); [|constructor].
   eapply SourcePromiseRecordProgress.consume;
     [rewrite Same;exact Busy|exact Last|rewrite Reference;exact Reply]. }
 exists (PS.resumed finished 0),last. split; [exact Run|split].
 - eapply SourcePromiseClaimAcquired.append; [exact Prefix|].
   exact (SourcePromiseRecordCall.actual mode fuel pins ds hash parts base gate jobs 0 0
     _ _ Run).
 - split; [apply SourceInstallCallerControl.same|split; [exact Last|split]].
   + rewrite Reference. exact Read.
   + eapply SourcePromisePublishFootprint.append; [exact Frame|].
     eapply SourcePromisePublishFootprint.append; [exact Saved|].
     apply SourcePromisePublishFootprint.resumed.
Qed.

Local Notation acquire := (SourceParallelRuntimeControlledAcquire.Call W.Value mode fuel
 pins ds hash parts base gate jobs 0 0 start).
Local Notation selected := SourcePromiseAcquirePrelude.SelfInstall.
Definition taken origin claimed := (call (position origin (begin take))
   (position claimed (done (SourcePromiseRecordCall.Taken true)))).

Lemma claimed_first :
 exists origin claimed,
 acquire (C.scheduled W.Value start claimed) selected /\
 prefix origin /\ taken origin claimed /\ phase claimed=idle /\ Ready claimed.
Proof.
 destruct first_free as (cell & At & Free).
 destruct (answered first cell peek ltac:(constructor) eq_refl At Free)
   as (origin & checked & Read & Seen & Pending & Checked & Full & PeekFrame).
 destruct (answered origin checked take Seen Pending Checked (Full eq_refl))
   as (claimed & last & Take & Actual & Clear & Last & Ignore & TakeFrame).
 assert (Run : SourcePromiseAcquirePrelude.Runs mode fuel pins ds hash parts base gate jobs
   0 0 (SourcePromiseAcquirePrelude.state first (SourcePromiseAcquirePrelude.Reading
      (begin peek)))
   (SourcePromiseAcquirePrelude.state claimed (SourcePromiseAcquirePrelude.Done selected))).
 { eapply SourcePromiseAcquirePrelude.append.
   - exact (SourcePromiseAcquirePrelude.read_lift mode fuel pins ds hash parts base gate jobs
       0 0 _ _ Read).
   - eapply SourcePromiseAcquirePrelude.more; [apply SourcePromiseAcquirePrelude.absent|].
     eapply SourcePromiseAcquirePrelude.append.
     + exact (SourcePromiseAcquirePrelude.take_lift mode fuel pins ds hash parts base gate jobs
         0 0 _ _ Take).
     + eapply SourcePromiseAcquirePrelude.more;
         [apply SourcePromiseAcquirePrelude.claimed|constructor]. }
 exists origin,claimed. split; [exact (conj Run eq_refl)|].
 split; [exact Seen|split; [exact Take|split]].
 - exact (SourceParallelWorkerStopAcquired.acquire_phase mode fuel pins ds hash parts base
     gate jobs 0 _ _ Run).
 - eapply SourcePromiseInstallerResources.publication; [exact TakeFrame|].
   eapply SourcePromiseInstallerResources.publication; [exact PeekFrame|].
   apply SourcePromiseInstallerResources.initialized.
Qed.

(** The controlled installer consumes a real claim and supplies its
    release resources. Store the new timing before returning the optional
    continuation to the queue. Both operations retain the commit counters. *)
Local Notation scheduled := (C.scheduled W.Value).
Local Notation counters := (C.counters W.Value).
Local Notation zeros := (@P.initial (list nat) unit (repeat 0 4)).
Local Notation timed := (SourceParallelRuntimeControlledSelfTiming.Executed mode fuel pins
 ds hash parts base gate jobs 0 0).
Local Notation commit := (SourceParallelRuntimeControlledCommit.Executed mode fuel pins
 ds hash parts base gate jobs 0 0).

Lemma installer origin claimed :
 0<parts -> prefix origin -> taken origin claimed -> phase claimed=idle -> Ready claimed ->
 exists stored packet next,
 timed (scheduled start claimed) stored packet next /\
 prefix (caller stored) /\ PS.pending (caller stored) 0=None /\
 SourcePromiseInstallerRetainedResources.Ready 0 next (caller stored) /\
 counters stored=zeros.
Proof.
 intros Positive Prefix Take Idle Resources.
 destruct (SourcePromiseInstallerControlled.complete mode fuel pins ds hash parts base
   gate jobs 0 0 origin claimed Positive Prefix Take Idle
   ltac:(intros key Impossible;lia) Resources)
   as (out & packet & next & cell & BodyRun & Actual & Final & Pending & Retained & _).
 set (acquired:=scheduled start claimed).
 destruct (SourceParallelRuntimeSelfControl.read_complete W.Value 0 acquired
   SourceStats.empty ltac:(apply P.initial_good) ltac:(left;reflexivity))
   as (readout & timing & Read & Available & previous & Valid).
 assert (Before : caller readout=claimed).
 { exact (SourceParallelRuntimeSelfControl.read_caller W.Value 0 _ _ _ Read). }
 assert (Disabled : SourceParallelRuntimeTimedLive.enabled readout=false).
 { destruct Read as [_ Frame]. rewrite Frame. reflexivity. }
 set (after:=scheduled readout out).
 set (updated:=SourceStats.add timing 0 0 0).
 destruct (SourceParallelRuntimeSelfControl.write_complete W.Value 0 after updated previous
   Valid Available) as (stored & Write & Other).
 assert (After : caller stored=out).
 { exact (SourceParallelRuntimeSelfControl.write_caller W.Value 0 _ _ _ Write). }
 exists stored,packet,next. split.
 - exists readout,after,timing,updated. split; [exact Read|split; [|exact Write]].
   exists 0,0,readout,after. split; [apply SourceParallelInstallTiming.clock_reply|].
   split; [rewrite Disabled;reflexivity|split].
   + split; [|reflexivity].
     change (SourcePromiseInstallerControlled.Executed mode fuel pins ds hash parts base
       gate jobs 0 0 (caller readout) out packet next).
     rewrite Before. exact BodyRun.
   + split; [apply SourceParallelInstallTiming.clock_reply|split].
     * rewrite Disabled. reflexivity.
     * reflexivity.
 - rewrite After. split; [exact Final|split; [exact Pending|split; [exact Retained|]]].
   destruct Read as [_ ReadFrame], Write as [_ WriteFrame].
   rewrite WriteFrame. change (counters readout=zeros).
   rewrite ReadFrame. reflexivity.
Qed.

Lemma committed origin claimed :
 0<parts -> prefix origin -> taken origin claimed -> phase claimed=idle -> Ready claimed ->
 exists after packet,
 commit (scheduled start claimed) after packet /\
 SourceParallelWorkerStopAcquired.Uncontended after.
Proof.
 intros Positive Prefix Take Idle Resources.
 destruct (installer origin claimed Positive Prefix Take Idle Resources)
   as (stored & packet & next & Timed & Final & Pending & Retained & Counts).
 destruct (SourcePromiseCallerControlledDefer.complete mode fuel pins ds hash parts base
   gate jobs 0 (caller stored) next Final Pending Retained)
   as (out & Run & Defer & Clear & Released & _).
 set (deferred:=scheduled stored out).
 assert (Fresh : counters deferred=zeros) by exact Counts.
 destruct (SourceParallelRuntimeCounterControl.complete W.Value 0 0 0 deferred (repeat 0 4)
   ltac:(rewrite Fresh;apply P.initial_good) ltac:(rewrite Fresh;left;reflexivity))
   as (after & values & Counted & _).
 exists after,packet. split.
 - exists stored,deferred,next,0,0,values.
   split; [apply SourceParallelInstallTiming.clock_reply|split; [exact Timed|]].
   split; [exact (conj Defer eq_refl)|split; [apply SourceParallelInstallTiming.clock_reply|]].
   exact Counted.
 - apply SourceParallelWorkerStopReachable.installer_ready.
   rewrite (SourceParallelRuntimeCounterControl.caller W.Value 0 0 0 deferred after
     values Counted). exact Released.
Qed.

(** These witnesses select SelfInstall explicitly. Get.Executed alone
    would also allow an observed published packet or a waitDone return. *)
Theorem self_install :
 0<parts -> exists acquired after packet,
 acquire acquired selected /\ commit acquired after packet /\
 SourceParallelWorkerStopAcquired.Uncontended after.
Proof.
 intro Positive.
 destruct claimed_first as (origin & claimed & Acquire & Prefix & Taken & Idle & Resources).
 destruct (committed origin claimed Positive Prefix Taken Idle Resources)
   as (after & packet & BodyRun & Free).
 exists (scheduled start claimed),after,packet. exact (conj Acquire (conj BodyRun Free)).
Qed.

Theorem installed :
 0<parts -> exists after packet,
 SourceParallelRuntimeControlledGet.Executed mode fuel pins ds hash parts base gate jobs 0 0
   start after (Some packet) /\ SourceParallelWorkerStopAcquired.Uncontended after.
Proof.
 intro Positive.
 destruct (self_install Positive) as (acquired & after & packet & Acquire & BodyRun & Free).
 exists after,packet. split; [|exact Free].
 exists acquired,selected. split; [exact Acquire|].
 exists packet. exact (conj BodyRun eq_refl).
Qed.
End Program.
End SourceParallelWorkerStopFirstGet.
Print Assumptions SourceParallelWorkerStopFirstGet.claimed_first.
Print Assumptions SourceParallelWorkerStopFirstGet.self_install.
Print Assumptions SourceParallelWorkerStopFirstGet.installed.
