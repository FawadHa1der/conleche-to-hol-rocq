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
Module SA:=SourceParallelWorkerStopAcquired.
Module SR:=SourceParallelWorkerStopReachable.
Module ST:=SourceParallelWorkerStopStored.
Module SQ:=SourceParallelWorkerStopQuietLoop.
Module One:=SourceParallelWorkerStopSingleton.
Module SP:=SourceParallelInstallSpawnPrefix.
Module SC:=SourceParallelPostCommitControl.
Module DC:=SourceDiagnosticParallelCommit.
Module DP:=SourceDiagnosticFailure.

Section Program.
Variables (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate jobs sharedId:nat)
 (noMark:bool) (total:nat) (times:SourceParallelPostCommitIO.Times)
 (tStart tEnd tE tF:nat).
Local Notation initial := (W.initial ds hash base gate jobs 0 SR.idle_programs).
Local Notation start := (C.initial W.Value ds hash base gate jobs 0 SR.idle_programs).
Local Notation handles := (seq 0 jobs).
Local Notation t0 := (SourceParallelPostCommitIO.t0 times).
Local Notation program := (SourcePromiseReportedProgram.run mode fuel pins
 (SourcePublishedCommit.counters ds hash parts) ds).
Local Notation run := (SourceParallelRuntimeControlledLoop.Run mode fuel pins ds hash parts
 base gate jobs 0 0 total t0 program start).
Local Notation outcome := (SQ.outcome mode fuel pins ds hash parts).
Local Notation serial_result := (SourceDiagnosticInstallFold.install
 (SourceDiagnosticComplete.step mode fuel pins) ds CachedInstallDriver.initial).
Local Notation whole := (SourceParallelPostCommitProgram.whole times gate jobs 0
 tStart handles program).
Local Notation post := (SourceParallelPostCommitProgram.Run mode fuel pins ds hash parts
 base gate jobs 0 0 total t0 whole start One.report).

Definition Classified result stopped :=
 match result with
 | DC.Verdict (inr installed) =>
     serial_result=inr installed /\ DC.public result=inr installed
 | DC.Verdict (inl error) =>
     serial_result=inl error /\ DC.public result=inl (DP.source error,DP.position error) /\
     Readable stopped
 | DC.Mispredicted key position reason =>
     DC.public result=inl (DC.mismatch key position reason) /\ Readable stopped
 end.

Theorem quiet_drain :
 0<parts ->
 exists old committed calls ticks written previous stopped,
 W.Runs ds hash base gate jobs sharedId noMark initial
   (repeat 0 (Datatypes.S (Datatypes.S jobs))) old /\
 W.mainPC old=SP.RegisterDrain tStart handles /\
 run [] committed calls (Normal (outcome committed)) /\
 Forall (SQ.Delivered mode fuel pins ds hash parts committed) calls /\
 SourceParallelTaskRegistration.setReport 0 jobs tStart tEnd handles
   One.report ticks written previous /\
 P.cell written=Some (SourceParallelTaskReport.report jobs tStart tEnd handles) /\
 post (One.events jobs tStart tEnd tE tF (outcome committed) ticks) stopped written calls
   (Normal (DC.public (outcome committed))) /\
 CT.stopped W.Value stopped /\ Classified (outcome committed) stopped /\
 forall code,ST.Joined mode fuel pins ds hash parts base gate jobs sharedId noMark
   0 SR.idle_programs old tStart committed stopped (SC.resolveAll (outcome committed))
   SS.NormalStop code.
Proof.
 intro Positive.
 destruct (SR.allocation mode fuel pins ds hash parts base gate jobs sharedId noMark tStart
   0 SR.idle_programs) as (old & prefix & Claims & Prefix & Phase & Before).
 change (W.common old=start) in Before.
 destruct (SQ.executed mode fuel pins ds hash parts base gate jobs total t0 Positive)
   as (committed & calls & Loop & Free & Delivered & Verdict).
 destruct (SA.loop_frame mode fuel pins ds hash parts base gate jobs
   0 total t0 program start [] committed calls (Normal (outcome committed)) Loop
   ltac:(constructor) eq_refl) as [_ [Same _]].
 assert (Entry:SP.countersNew (W.common old)=start) by (rewrite Before;reflexivity).
 pose proof Loop as Run. rewrite <-Entry in Run.
 destruct (SA.normal_quiet mode fuel pins ds hash parts base gate jobs sharedId noMark
   0 total times SR.idle_programs _ old tStart handles Claims Phase
   [] committed calls (outcome committed) One.report One.empty_report tEnd tE tF eq_refl
   Run Free ltac:(apply P.initial_good) ltac:(left;reflexivity))
   as (ticks & written & previous & stopped & Stored & Worker & Post).
 rewrite Entry in Post.
 assert (Joined:forall code,ST.Joined mode fuel pins ds hash parts base gate jobs sharedId
   noMark 0 SR.idle_programs old tStart committed stopped (SC.resolveAll (outcome committed))
   SS.NormalStop code).
 { intro code. exact (ST.join mode fuel pins ds hash parts base gate jobs sharedId noMark
     0 SR.idle_programs old tStart committed stopped (SC.resolveAll (outcome committed))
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
