(** A complete finite Main-first schedule through quiet commit, report
    registration, normal stop, the report-independent drain and Main's
    successful finish. It covers arbitrary declarations, including early
    mismatches. The continuation's eventual exit code is a parameter:
    successful install alone does not establish successful checking.
    No post-stop report call or native task identity is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceDeferredBase CachedInstallDriver
 SourceParallelRefinedNotificationTransport SourceParallelWorkerClaimMachine
 SourceParallelWorkerStopCleanup SourceParallelWorkerStopSuffix
 SourceParallelWorkerStopReachable SourceParallelWorkerStopAcquired
 SourceParallelWorkerStopStored SourceParallelWorkerStopQuietLoop
 SourceParallelWorkerStopSingleton SourceParallelInstallSpawnPrefix
 SourceParallelCallerMachine SourceParallelTaskRegistration SourceParallelTaskReport
 SourceParallelRuntimeControlledLoop SourceParallelRuntimeControlledStopSync
 SourceParallelRuntimeCleanupTrace SourceParallelPostCommitProgram
 SourceParallelPostCommitControl SourceParallelPostCommitIO
 SourcePromiseReportedProgram SourcePublishedCommit SourceDiagnosticParallelCommit
 SourceDiagnosticInstallFold SourceDiagnosticComplete SourceDiagnosticFailure
 SourceTypedRefProtocol SourceIOEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceParallelWorkerStopQuietDrain.
Import SourceParallelRefinedNotificationTransport SourceParallelWorkerStopCleanup.

Section Program.
Variables (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate jobs sharedId:nat)
 (noMark:bool) (total:nat) (times:SourceParallelPostCommitIO.Times)
 (tStart tEnd tE tF:nat).
Local Notation initial := (W.initial ds hash base gate jobs 0 SourceParallelWorkerStopReachable.idle_programs).
Local Notation start := (C.initial W.Value ds hash base gate jobs 0 SourceParallelWorkerStopReachable.idle_programs).
Local Notation handles := (seq 0 jobs).
Local Notation t0 := (SourceParallelPostCommitIO.t0 times).
Local Notation program := (SourcePromiseReportedProgram.run mode fuel pins
 (SourcePublishedCommit.counters ds hash parts) ds).
Local Notation run := (SourceParallelRuntimeControlledLoop.Run mode fuel pins ds hash parts
 base gate jobs 0 0 total t0 program start).
Local Notation outcome := (SourceParallelWorkerStopQuietLoop.outcome mode fuel pins ds hash parts).
Local Notation serial_result := (SourceDiagnosticInstallFold.install
 (SourceDiagnosticComplete.step mode fuel pins) ds CachedInstallDriver.initial).
Local Notation whole := (SourceParallelPostCommitProgram.whole times gate jobs 0
 tStart handles program).
Local Notation post := (SourceParallelPostCommitProgram.Run mode fuel pins ds hash parts
 base gate jobs 0 0 total t0 whole start SourceParallelWorkerStopSingleton.report).

Definition Classified result stopped :=
 match result with
 | SourceDiagnosticParallelCommit.Verdict (inr installed) =>
     serial_result=inr installed /\ SourceDiagnosticParallelCommit.public result=inr installed
 | SourceDiagnosticParallelCommit.Verdict (inl error) =>
     serial_result=inl error /\ SourceDiagnosticParallelCommit.public result=inl (SourceDiagnosticFailure.source error,SourceDiagnosticFailure.position error) /\
     Readable stopped
 | SourceDiagnosticParallelCommit.Mispredicted key position reason =>
     SourceDiagnosticParallelCommit.public result=inl (SourceDiagnosticParallelCommit.mismatch key position reason) /\ Readable stopped
 end.

Theorem quiet_drain :
 0<parts ->
 exists old committed calls ticks written previous stopped,
 W.Runs ds hash base gate jobs sharedId noMark initial
   (repeat 0 (Datatypes.S (Datatypes.S jobs))) old /\
 W.mainPC old=SourceParallelInstallSpawnPrefix.RegisterDrain tStart handles /\
 run [] committed calls (Normal (outcome committed)) /\
 Forall (SourceParallelWorkerStopQuietLoop.Delivered mode fuel pins ds hash parts committed) calls /\
 SourceParallelTaskRegistration.setReport 0 jobs tStart tEnd handles
   SourceParallelWorkerStopSingleton.report ticks written previous /\
 P.cell written=Some (SourceParallelTaskReport.report jobs tStart tEnd handles) /\
 post (SourceParallelWorkerStopSingleton.events jobs tStart tEnd tE tF (outcome committed) ticks) stopped written calls
   (Normal (SourceDiagnosticParallelCommit.public (outcome committed))) /\
 CT.stopped W.Value stopped /\ Classified (outcome committed) stopped /\
 forall code,SourceParallelWorkerStopStored.Joined mode fuel pins ds hash parts base gate jobs sharedId noMark
   0 SourceParallelWorkerStopReachable.idle_programs old tStart committed stopped (SourceParallelPostCommitControl.resolveAll (outcome committed))
   SS.NormalStop code.
Proof.
 intro Positive.
 destruct (SourceParallelWorkerStopReachable.allocation mode fuel pins ds hash parts base gate jobs sharedId noMark tStart
   0 SourceParallelWorkerStopReachable.idle_programs) as (old & prefix & Claims & Prefix & Phase & Before).
 change (W.common old=start) in Before.
 destruct (SourceParallelWorkerStopQuietLoop.executed mode fuel pins ds hash parts base gate jobs total t0 Positive)
   as (committed & calls & Loop & Free & Delivered & Verdict).
 destruct (SourceParallelWorkerStopAcquired.loop_frame mode fuel pins ds hash parts base gate jobs
   0 total t0 program start [] committed calls (Normal (outcome committed)) Loop
   ltac:(constructor) eq_refl) as [_ [Same _]].
 assert (Entry:SourceParallelInstallSpawnPrefix.countersNew (W.common old)=start) by (rewrite Before;reflexivity).
 pose proof Loop as Run. rewrite <-Entry in Run.
 destruct (SourceParallelWorkerStopAcquired.normal_quiet mode fuel pins ds hash parts base gate jobs sharedId noMark
   0 total times SourceParallelWorkerStopReachable.idle_programs _ old tStart handles Claims Phase
   [] committed calls (outcome committed) SourceParallelWorkerStopSingleton.report SourceParallelWorkerStopSingleton.empty_report tEnd tE tF eq_refl
   Run Free ltac:(apply P.initial_good) ltac:(left;reflexivity))
   as (ticks & written & previous & stopped & Stored & Worker & Post).
 rewrite Entry in Post.
 assert (Joined:forall code,SourceParallelWorkerStopStored.Joined mode fuel pins ds hash parts base gate jobs sharedId
   noMark 0 SourceParallelWorkerStopReachable.idle_programs old tStart committed stopped (SourceParallelPostCommitControl.resolveAll (outcome committed))
   SS.NormalStop code).
 { intro code. exact (SourceParallelWorkerStopStored.join mode fuel pins ds hash parts base gate jobs sharedId noMark
     0 SourceParallelWorkerStopReachable.idle_programs old tStart committed stopped (SourceParallelPostCommitControl.resolveAll (outcome committed))
     SS.NormalStop prefix code Claims Prefix Phase Before Same Worker). }
 destruct Worker as (writes & drain & Drain & actors & mid & Bound & RunStop & Site & Tag &
   Sync & Walk & Safe & Keep & Full).
 exists old,committed,calls,ticks,written,previous,stopped.
 split;[exact Claims|split;[exact Phase|split;[exact Loop|split;[exact Delivered|]]]].
 split;[exact Stored|split].
 - destruct Stored as (invoked & Invoke & Steps & Cell & Reply). exact Cell.
 - split;[exact Post|split].
   + exact (CT.remains_stopped W.Value _ _ (proj1 Safe)
       (proj1 (SourceParallelRuntimeControlledStopSync.stopped W.Value 0 _ _ Sync))).
   + split;[|exact Joined].
     remember (outcome committed) as result eqn:Result in Verdict,Full |- *.
     destruct result as [[error|installed]|key position reason].
     * split;[exact (Verdict _ eq_refl)|split;[reflexivity|exact (Full eq_refl)]].
     * split;[exact (Verdict _ eq_refl)|reflexivity].
     * split;[reflexivity|exact (Full eq_refl)].
Qed.
End Program.
End SourceParallelWorkerStopQuietDrain.
Print Assumptions SourceParallelWorkerStopQuietDrain.quiet_drain.
