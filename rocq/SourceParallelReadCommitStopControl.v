(** The literal commit catch with finite scheduler contention follows
    the extended runtime. Its own idle phase derives cleanup availability,
    so no externally supplied resolver-readiness certificate is required. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelRuntimeCommitStopControl SourceParallelRuntimeStopControl
 SourceParallelRuntimeStopControlCleanup SourceParallelRuntimeControlledLoop SourceParallelReadLoopActual
 SourceParallelReadLoopIdle SourceParallelReadStopCleanup SourceParallelReadStopFinish SourceParallelReadTrace
 SourceParallelRuntimeMixedLive SourceParallelRuntimeReadMachine SourceParallelCallerMachine
 SourceParallelRuntimeCleanupTrace SourceParallelRuntimeCleanupState SourcePromiseReportedProgram
 SourcePromiseFinePhase SourcePromisePhaseAvailability SourcePromiseFineSchedulerExecution
 SourcePromiseCallerScheduler SourcePromiseSlots SourceDeferredPromiseLookup SourceIOEffects.
Import SourceIOEffects.
Unset Implicit Arguments.
Module SourceParallelReadCommitStopControl.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs owner stride total t0:nat).
Theorem actual program before events after calls result:
 SourceParallelRuntimeCommitStopControl.Run mode fuel pins ds hash parts base gate jobs owner stride total t0 program before events after calls result->forall installStride programs prefix,
 SourceParallelRuntimeReadMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial SourceParallelRuntimeMixedLive.Value ds hash base gate jobs installStride programs)prefix before->
 exists synced visits,
 SourceParallelRuntimeReadMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs before visits synced /\
 SourceParallelRuntimeCleanupTrace.Trace SourceParallelRuntimeMixedLive.Value synced after.
Proof.
 intro Actual;destruct Actual as[before events after calls result Loop|before events failed after calls error Loop Stop];
  intros installStride programs prefix Prefix.
 - destruct(SourceParallelReadLoopActual.actual mode fuel pins ds hash parts base gate jobs owner stride total t0
    program before events after calls(Normal result)Loop installStride programs prefix Prefix)as[visits Trace].
   exists after,visits;split;[exact Trace|constructor].
 - destruct(SourceParallelReadLoopActual.actual mode fuel pins ds hash parts base gate jobs owner stride total t0
    program before events failed calls(Fault error)Loop installStride programs prefix Prefix)as[first First].
   destruct(SourceParallelReadTrace.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
    _ _ _ Prefix _ _ First)as(joined & Initialized & _).
   destruct(SourceParallelReadStopCleanup.actual SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
    installStride programs joined true owner failed after Initialized Stop)as[synced[last[Last[Cleanup Same]]]].
   destruct(SourceParallelReadTrace.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
    _ _ _ First _ _ Last)as(visits & Trace & _).
   exists synced,visits;split;assumption.
Qed.
Theorem fault_readable program before events after calls error installStride programs prefix:
 SourceParallelRuntimeReadMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial SourceParallelRuntimeMixedLive.Value ds hash base gate jobs installStride programs)prefix before->
 SourceParallelRuntimeCommitStopControl.Run mode fuel pins ds hash parts base gate jobs owner stride total t0 program before events after calls(Fault error)->
 SourceParallelRuntimeCleanupTrace.stopped SourceParallelRuntimeMixedLive.Value after /\
 Forall(fun cell=>exists value,SourcePromiseSlots.read SourceDeferredPromiseLookup.Slot SourceDeferredPromiseLookup.empty cell=Some value)
 (SourceParallelRuntimeCleanupState.slots SourceParallelRuntimeMixedLive.Value after).
Proof.
 intros Prefix Actual;inversion Actual as[|start trace failed finish history err Loop Stop];subst.
 split;[eapply SourceParallelRuntimeStopControlCleanup.stopped;exact Stop|].
 destruct(SourceParallelReadLoopActual.actual mode fuel pins ds hash parts base gate jobs owner stride total t0
  program before events failed calls(Fault error)Loop installStride programs prefix Prefix)as[visits Trace].
 destruct(SourceParallelReadTrace.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
  _ _ _ Prefix _ _ Trace)as(joined & Initialized & _).
 exact(SourceParallelReadStopCleanup.readable SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
  installStride programs joined owner failed after Initialized Stop).
Qed.
Theorem complete program before events failed synced calls error installStride programs prefix:
 SourceParallelRuntimeReadMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial SourceParallelRuntimeMixedLive.Value ds hash base gate jobs installStride programs)prefix before->
 SourceParallelReadLoopIdle.Idle owner before->
 SourceParallelRuntimeControlledLoop.Run mode fuel pins ds hash parts base gate jobs owner stride total t0
  program before events failed calls(Fault error)->
 SourceParallelRuntimeStopControl.Sync SourceParallelRuntimeMixedLive.Value ds hash base gate jobs owner failed synced->
 exists after,SourceParallelRuntimeCommitStopControl.Run mode fuel pins ds hash parts base gate jobs owner stride total t0 program before events after calls(Fault error) /\
 SourceParallelRuntimeCleanupTrace.stopped SourceParallelRuntimeMixedLive.Value after /\
 Forall(fun cell=>exists value,SourcePromiseSlots.read SourceDeferredPromiseLookup.Slot SourceDeferredPromiseLookup.empty cell=Some value)
 (SourceParallelRuntimeCleanupState.slots SourceParallelRuntimeMixedLive.Value after).
Proof.
 intros Prefix Before Loop Sync.
 pose proof(SourceParallelReadLoopIdle.returned mode fuel pins ds hash parts base gate jobs owner stride total t0
  program before events failed calls(Fault error)Loop installStride programs prefix Prefix Before)as Idle.
 destruct(SourceParallelReadLoopActual.actual mode fuel pins ds hash parts base gate jobs owner stride total t0
  program before events failed calls(Fault error)Loop installStride programs prefix Prefix)as[visits Trace].
 destruct(SourceParallelReadTrace.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
  _ _ _ Prefix _ _ Trace)as(joined & Initialized & _).
 destruct(SourceParallelReadStopFinish.finish SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
  installStride programs joined true owner failed synced Initialized Sync
  ltac:(intros _ key;unfold SourceParallelReadLoopIdle.Idle in Idle;rewrite Idle;exact I))as[after[Stop[Stopped Readable]]].
 exists after;split;[eapply SourceParallelRuntimeCommitStopControl.caught;[exact Loop|exact Stop]|split;[exact Stopped|exact(Readable eq_refl)]].
Qed.
End Program.
End SourceParallelReadCommitStopControl.
