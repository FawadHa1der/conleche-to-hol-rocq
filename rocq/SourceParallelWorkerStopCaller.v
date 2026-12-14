(** ParInstall.lean 994-1024. Start with the initialized worker history
    at RegisterDrain, store the closure, allocate counters, then use the
    actual commitLoop run with no acquisitions. Reports can change the
    live runtime. They leave the scheduler, promise slots and stop cell
    alone. The incoming stop site is selected BEFORE running stopWorkers.

    This does not establish arrival at RegisterDrain, commit progress,
    worker publication, or the frame for Acquire (which can change the
    scheduler). The main commands here run without intervening workers.
    The older mixed-program continuations are stated separately: the
    worker stop witness is not yet a refinement of the old Sync control.
    There is no claim about task completion or the value of a report. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceDeferredBase SourceLiveCommands
 SourceParallelRefinedNotificationTransport SourceParallelWorkerClaimMachine
 SourceParallelWorkerRefinedFoundation SourceParallelWorkerStopSuffix
 SourceParallelWorkerStopSuffixInvariant SourceParallelWorkerStopNoMiss
 SourceParallelWorkerStopCleanup SourceParallelWorkerStopRun
 SourceParallelInstallSpawnPrefix SourceParallelTaskRegistration
 SourceParallelTaskEffects SourceParallelTaskReport SourceTypedRefProtocol
 SourceTypedRefGetCall SourceParallelRuntimeControlledLoop
 SourceParallelRuntimeControlledHeartbeat SourceParallelRuntimeControlledReport
 SourceParallelRuntimeLiveControl SourceParallelRuntimeLiveProgress
 SourceParallelRuntimeStopControlCleanup SourceParallelCommitCatchProgram
 SourceParallelPostCommitControl SourceParallelPostCommitProgram
 SourceParallelPostCommitIO SourceSerialHeartbeat SourceDiagnosticParallelCommit
 SourcePromiseReportedProgram SourcePublishedCommit SourceIOEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceParallelWorkerStopCaller.
Import SourceParallelRefinedNotificationTransport SourceParallelWorkerStopCleanup.

Definition Frame (before after:C.State W.Value) :=
 C.caller W.Value after = C.caller W.Value before /\
 C.stop W.Value after = C.stop W.Value before.

Lemma heartbeat_frame ds stride position total d t0 owner before trace after result :
 SourceParallelRuntimeControlledHeartbeat.Call ds stride position total d t0 owner
   before trace after result -> Frame before after.
Proof.
 unfold SourceParallelRuntimeControlledHeartbeat.Call.
 destruct (SourceSerialHeartbeat.due stride position).
 - intros (ms & ns & text & emitted & Report & _).
   destruct Report as (previous & visits & _ & _ & Attached & _).
   rewrite Attached. split; reflexivity.
 - intros [Same _]. rewrite Same. split; reflexivity.
Qed.

Lemma claim_drain ds hash base gate jobs sharedId noMark before actors after :
 W.Runs ds hash base gate jobs sharedId noMark before actors after ->
 W.drainRef after = W.drainRef before.
Proof.
 intro Run. induction Run as [s|s actor mid actors after First Rest IH].
 - reflexivity.
 - rewrite IH. destruct First; reflexivity.
Qed.

Lemma refined_drain before actors after : R.Runs before actors after ->
 R.drainRef after = R.drainRef before.
Proof.
 intro Run. induction Run as [s|s actor mid actors after First Rest IH].
 - reflexivity.
 - rewrite IH. exact (proj1 (proj2 (R.step_resources _ _ _ First))).
Qed.

Definition incoming entry tStart tasks written committed cleanup site :=
 SS.at_set_begin (R.state committed (R.tasks entry) (R.origins entry) written
   (SourceParallelInstallSpawnPrefix.CommitReady tStart tasks)) cleanup site.

Lemma transport hash base gate ds jobs entry tStart tasks written committed cleanup site :
 Frame (R.common entry) committed ->
 SS.Valid hash base gate ds jobs (SS.at_set_begin entry cleanup site) ->
 let s := incoming entry tStart tasks written committed cleanup site in
 SS.Valid hash base gate ds jobs s /\ SS.mutex s = R.mutex entry /\
 slots (SS.common s) = slots (R.common entry).
Proof.
 destruct entry as [[ca li stop self counts] table origins drain pc].
 destruct committed as [ca' li' stop' self' counts'].
 intros [Caller Stop] Valid. cbn [R.common C.caller C.stop] in Caller, Stop.
 subst ca' stop'. split; [exact Valid|split; reflexivity].
Qed.

Section Program.
Variables (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate jobs sharedId:nat)
 (noMark:bool) (stride total:nat) (times:SourceParallelPostCommitIO.Times).

Lemma loop_frame owner t0 program before trace after calls outcome :
 SourceParallelRuntimeControlledLoop.Run mode fuel pins ds hash parts base gate jobs owner
   stride total t0 program before trace after calls outcome ->
 calls = [] -> Frame before after.
Proof.
 intro Run. induction Run as [s result|key next before mid trace after answer calls result Get Rest IH|
   position d next before prefix mid suffix after calls result Report Rest IH|
   position d next before trace after error Report]; intro Empty.
 - split; reflexivity.
 - discriminate.
 - destruct (heartbeat_frame _ _ _ _ _ _ _ _ _ _ _ Report) as [C1 S1].
   destruct (IH Empty) as [C2 S2]. split; [exact (eq_trans C2 C1)|exact (eq_trans S2 S1)].
 - eapply heartbeat_frame. exact Report.
Qed.

(** Once the mutex is free the bound covers opening the stop cell and
    the main notification. The serial promise walk is counted separately. *)
Definition Ready s :=
 SS.Valid hash base gate ds jobs s /\
 slots (SS.common s) = repeat (Q.initial D.Slot) (length ds) /\
 (M.owner (SS.mutex s) = None ->
   exists actors mid out, length actors <= 8 /\ SS.Runs s actors mid /\
     SS.resolveAll mid = SS.resolveAll s /\ SS.site mid = SS.site s /\
     Cleanup mid out /\ Effects mid out).

Lemma ready s :
 SS.Valid hash base gate ds jobs s -> SS.pc s = SS.SetBegin ->
 slots (SS.common s) = repeat (Q.initial D.Slot) (length ds) -> Ready s.
Proof.
 intros Valid Begin Initial. split; [exact Valid|split; [exact Initial|]].
 intro Free.
 destruct (SourceParallelWorkerStopRun.stop_enabled hash base gate ds jobs s Valid Begin Free)
   as (actors & mid & Bound & Run & Next & Full).
 pose proof (NM.no_missed_stop _ _ _ _ _ _ _ _ Run Valid Begin Next) as Safe.
 destruct (suffix_frame _ _ _ Run) as [Flag [Site Slots]].
 rewrite Initial in Slots.
 assert (Good : AH.Good D.Slot (slots (SS.common mid))).
 { rewrite Slots. apply AH.initial. }
 assert (Walk : exists out, Cleanup mid out).
 { unfold Cleanup. destruct (SS.resolveAll mid).
   - destruct (serial _ _ Slots) as [out [Calls All]].
     exists out. split; [exact Next|split; [exact Full|exact Calls]].
   - exists (SS.common mid). split; [exact Next|reflexivity]. }
 destruct Walk as [out Executed]. exists actors,mid,out.
 split; [exact Bound|]. split; [exact Run|]. split; [exact Flag|]. split; [exact Site|].
 split; [exact Executed|exact (effects _ _ Executed Safe Good)].
Qed.

Section History.
Variables (programs:nat->SourceLiveCommands.Program W.Value)
 (prior:list nat) (old:W.State) (later:list nat) (entry:R.State)
 (tStart:nat) (tasks:list nat).
Hypothesis Prefix : W.Runs ds hash base gate jobs sharedId noMark
 (W.initial ds hash base gate jobs stride programs) prior old.
Hypothesis Later : R.Runs (R.embed old) later entry.
Hypothesis Phase : R.mainPC entry = SourceParallelInstallSpawnPrefix.RegisterDrain tStart tasks.

Local Notation start := (SourceParallelInstallSpawnPrefix.countersNew (R.common entry)).
Local Notation program := (SourcePromiseReportedProgram.run mode fuel pins
 (SourcePublishedCommit.counters ds hash parts) ds).
Local Notation loop := (SourceParallelRuntimeControlledLoop.Run mode fuel pins ds hash parts
 base gate jobs 0 stride total (SourceParallelPostCommitIO.t0 times) program start).
Local Notation post := (SourceParallelPostCommitProgram.Run mode fuel pins ds hash parts
 base gate jobs 0 stride total (SourceParallelPostCommitIO.t0 times)).
Local Notation whole := (SourceParallelPostCommitProgram.whole times gate jobs stride tStart tasks program).

Definition Reached committed cleanup site :=
 exists ticks written,
 SourceParallelInstallSpawnPrefix.Runs mode fuel pins ds hash parts base gate jobs 0 sharedId noMark
   (SourceParallelInstallSpawnPrefix.state (R.common entry) (R.origins entry)
     (R.drainRef entry) (R.mainPC entry))
   [SourceParallelInstallSpawnPrefix.DrainStored tasks ticks;
    SourceParallelInstallSpawnPrefix.CountersAllocated]
   (SourceParallelInstallSpawnPrefix.state start (R.origins entry) written
     (SourceParallelInstallSpawnPrefix.CommitReady tStart tasks)) /\
 let s := incoming entry tStart tasks written committed cleanup site in
 SS.mutex s = R.mutex entry /\ Ready s.

Lemma entry_frame trace committed outcome cleanup site :
 loop trace committed [] outcome -> Reached committed cleanup site.
Proof.
 intro Loop.
 assert (Drain : R.drainRef entry = P.initial (SourceParallelTaskEffects.Return tt)).
 { rewrite (refined_drain _ _ _ Later).
   change (W.drainRef old = P.initial (SourceParallelTaskEffects.Return tt)).
   rewrite (claim_drain _ _ _ _ _ _ _ _ _ _ Prefix). reflexivity. }
 destruct (SourceParallelTaskRegistration.drain_registration 0 tasks
   (SourceParallelTaskEffects.Return tt) (R.drainRef entry)
   ltac:(rewrite Drain; apply P.initial_good) ltac:(rewrite Drain; left; reflexivity))
   as (ticks & written & previous & getEvents & read & Stored & _).
 exists ticks,written. split.
 - rewrite Phase. eapply SourceParallelInstallSpawnPrefix.more.
   + eapply SourceParallelInstallSpawnPrefix.register. exact Stored.
   + eapply SourceParallelInstallSpawnPrefix.more; [apply SourceParallelInstallSpawnPrefix.allocate|constructor].
 - pose proof (SI.initialized_entry_fit mode fuel pins ds hash parts base gate jobs sharedId
     noMark stride programs prior old later entry cleanup site Prefix Later) as Valid.
   pose proof (loop_frame _ _ _ _ _ _ _ _ Loop eq_refl) as Preserved.
   change (Frame (R.common entry) committed) in Preserved.
   destruct (transport hash base gate ds jobs entry tStart tasks written committed cleanup site
     Preserved Valid) as [Fit [Mutex Slots]].
   split; [exact Mutex|]. apply ready; [exact Fit|reflexivity|].
   rewrite Slots, (refined_slots _ _ _ Later), R.embedded_common,
     (claim_slots _ _ _ _ _ _ _ _ _ _ Prefix). reflexivity.
Qed.

(** Normal completion follows the literal nanos, millis and report
    registration commands. The continuation implication records the
    exact position in the existing mixed program. Reaching the worker
    entry does not require any execution of that continuation. *)
Theorem normal trace committed result report value tEnd tE :
 loop trace committed [] (Normal result) ->
 P.Good value report ->
 SourceTypedRefGetCall.Available SourceParallelTaskRegistration.Report unit 0 report ->
 exists ticks written previous,
 SourceParallelTaskRegistration.setReport 0 jobs tStart tEnd tasks report ticks written previous /\
 Reached committed (SourceParallelPostCommitControl.resolveAll result) SS.NormalStop /\
 (exists tail, forall events after reportAfter calls outcome,
   post (SourceParallelPostCommitProgram.Stop (SourceParallelPostCommitControl.resolveAll result) tail)
     committed written events after reportAfter calls outcome ->
   post whole start report
     (SourceParallelPostCommitProgram.External trace ::
      SourceParallelPostCommitProgram.External [Response MonoNanos (inr tEnd)] ::
      SourceParallelPostCommitProgram.External [Response MonoMs (inr tE)] ::
      SourceParallelPostCommitProgram.ReportStored
        (SourceParallelTaskReport.report jobs tStart tEnd tasks) ticks :: events)
     after reportAfter calls outcome).
Proof.
 intros Loop Good Available.
 destruct (SourceParallelTaskRegistration.report_registration 0 jobs tStart tEnd tasks
   value report Good Available) as (ticks & written & previous & getEvents & read & Stored & _).
 exists ticks,written,previous. split; [exact Stored|split].
 - eapply entry_frame. exact Loop.
 - eexists. intros events after reportAfter calls outcome Rest.
   eapply SourceParallelPostCommitProgram.committed with
     (calls:=[]) (tail:=calls) (mid:=committed) (result:=result).
   + apply SourceParallelCommitCatchProgram.normal. exact Loop.
   + apply SourceParallelPostCommitProgram.nanos.
     apply SourceParallelPostCommitProgram.millis.
     eapply SourceParallelPostCommitProgram.registered with (written:=written) (old:=previous).
     * exact Stored.
     * exact Rest.
Qed.

(** A fault of the loop itself selects the catch. No report or clock
    premise is needed. A later failure of diagnostics cannot select it. *)
Theorem exceptional trace failed error :
 loop trace failed [] (Fault error) ->
 Reached failed true SS.ExceptionalStop /\
 (forall report after,
   SourceParallelRuntimeStopControlCleanup.Run W.Value ds hash base gate jobs true 0 failed after ->
   post whole start report [SourceParallelPostCommitProgram.External trace]
     after report [] (Fault error)).
Proof.
 intro Loop. split.
 - eapply entry_frame. exact Loop.
 - intros report after Stopped. apply SourceParallelPostCommitProgram.commit_failed.
   eapply SourceParallelCommitCatchProgram.caught; [exact Loop|exact Stopped].
Qed.
End History.
End Program.
End SourceParallelWorkerStopCaller.
Print Assumptions SourceParallelWorkerStopCaller.loop_frame.
Print Assumptions SourceParallelWorkerStopCaller.normal.
Print Assumptions SourceParallelWorkerStopCaller.exceptional.
