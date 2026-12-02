(** The commit try/catch retains the source exception and uses the literal
    stop control with finite scheduler contention. Cleanup readiness is
    derived from the actual loop's worker-phase invariant. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelRuntimeStopControl SourceParallelRuntimeStopControlCleanup
 SourceParallelRuntimeCommitCatch SourceParallelRuntimeControlledLoop SourceParallelRuntimeLoopIdle
 SourceParallelRuntimeMixedLive SourceParallelRuntimeMachine SourceParallelCallerMachine
 SourceParallelRuntimeAppend SourceParallelRuntimeCleanupTrace SourceParallelRuntimeCleanupState
 SourcePromiseReportedProgram SourcePromiseFinePhase SourcePromisePhaseAvailability
 SourcePromiseFineSchedulerExecution SourcePromiseCallerScheduler SourcePromiseSlots
 SourceDeferredPromiseLookup SourceIOEffects.
Import SourceIOEffects.
Unset Implicit Arguments.
Module SourceParallelRuntimeCommitStopControl.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs owner stride total t0:nat).
Inductive Run(program:SourcePromiseReportedProgram.Program):
 SourceParallelCallerMachine.State SourceParallelRuntimeMixedLive.Value->SourceIOEffects.Trace->
 SourceParallelCallerMachine.State SourceParallelRuntimeMixedLive.Value->
 list(nat*option SourcePromiseReportedProgram.V.P.Packet)->
 SourceIOEffects.Outcome SourcePromiseReportedProgram.V.O.Outcome->Prop:=
 |normal:forall before events after calls result,
   SourceParallelRuntimeControlledLoop.Run mode fuel pins ds hash parts base gate jobs owner stride total t0
    program before events after calls(Normal result)->Run program before events after calls(Normal result)
 |caught:forall before events failed after calls error,
   SourceParallelRuntimeControlledLoop.Run mode fuel pins ds hash parts base gate jobs owner stride total t0
    program before events failed calls(Fault error)->
   SourceParallelRuntimeStopControlCleanup.Run SourceParallelRuntimeMixedLive.Value ds hash base gate jobs true owner failed after->
   Run program before events after calls(Fault error).
Theorem existing program before events after calls result:
 SourceParallelRuntimeCommitCatch.Run mode fuel pins ds hash parts base gate jobs owner stride total t0
  program before events after calls result->Run program before events after calls result.
Proof.
 intro Actual;destruct Actual.
 - apply normal;exact H.
 - eapply caught;[exact H|eapply SourceParallelRuntimeStopControlCleanup.existing;exact H0].
Qed.
Theorem actual program before events after calls result:
 Run program before events after calls result->forall installStride programs prefix,
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial SourceParallelRuntimeMixedLive.Value ds hash base gate jobs installStride programs)prefix before->
 exists synced visits,
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs before visits synced /\
 SourceParallelRuntimeCleanupTrace.Trace SourceParallelRuntimeMixedLive.Value synced after.
Proof.
 intro Actual;destruct Actual as[before events after calls result Loop|before events failed after calls error Loop Stop];
  intros installStride programs prefix Prefix.
 - destruct(SourceParallelRuntimeControlledLoop.actual mode fuel pins ds hash parts base gate jobs owner stride total t0
    program before events after calls(Normal result)Loop installStride programs prefix Prefix)as[visits Trace].
   exists after,visits;split;[exact Trace|constructor].
 - destruct(SourceParallelRuntimeControlledLoop.actual mode fuel pins ds hash parts base gate jobs owner stride total t0
    program before events failed calls(Fault error)Loop installStride programs prefix Prefix)as[first First].
   destruct(SourceParallelRuntimeAppend.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
    _ _ _ Prefix _ _ First)as(joined & Initialized & _).
   destruct(SourceParallelRuntimeStopControlCleanup.actual SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
    installStride programs joined true owner failed after Initialized Stop)as[synced[last[Last[Cleanup Same]]]].
   destruct(SourceParallelRuntimeAppend.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
    _ _ _ First _ _ Last)as(visits & Trace & _).
   exists synced,visits;split;assumption.
Qed.
Theorem fault_readable program before events after calls error installStride programs prefix:
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial SourceParallelRuntimeMixedLive.Value ds hash base gate jobs installStride programs)prefix before->
 Run program before events after calls(Fault error)->
 SourceParallelRuntimeCleanupTrace.stopped SourceParallelRuntimeMixedLive.Value after /\
 Forall(fun cell=>exists value,SourcePromiseSlots.read SourceDeferredPromiseLookup.Slot SourceDeferredPromiseLookup.empty cell=Some value)
 (SourceParallelRuntimeCleanupState.slots SourceParallelRuntimeMixedLive.Value after).
Proof.
 intros Prefix Actual;inversion Actual as[|start trace failed finish history err Loop Stop];subst.
 split;[eapply SourceParallelRuntimeStopControlCleanup.stopped;exact Stop|].
 destruct(SourceParallelRuntimeControlledLoop.actual mode fuel pins ds hash parts base gate jobs owner stride total t0
  program before events failed calls(Fault error)Loop installStride programs prefix Prefix)as[visits Trace].
 destruct(SourceParallelRuntimeAppend.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
  _ _ _ Prefix _ _ Trace)as(joined & Initialized & _).
 exact(SourceParallelRuntimeStopControlCleanup.readable SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
  installStride programs joined owner failed after Initialized Stop).
Qed.
Theorem complete program before events failed synced calls error installStride programs prefix:
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial SourceParallelRuntimeMixedLive.Value ds hash base gate jobs installStride programs)prefix before->
 SourceParallelRuntimeLoopIdle.Idle owner before->
 SourceParallelRuntimeControlledLoop.Run mode fuel pins ds hash parts base gate jobs owner stride total t0
  program before events failed calls(Fault error)->
 SourceParallelRuntimeStopControl.Sync SourceParallelRuntimeMixedLive.Value ds hash base gate jobs owner failed synced->
 exists after,Run program before events after calls(Fault error) /\
 SourceParallelRuntimeCleanupTrace.stopped SourceParallelRuntimeMixedLive.Value after /\
 Forall(fun cell=>exists value,SourcePromiseSlots.read SourceDeferredPromiseLookup.Slot SourceDeferredPromiseLookup.empty cell=Some value)
 (SourceParallelRuntimeCleanupState.slots SourceParallelRuntimeMixedLive.Value after).
Proof.
 intros Prefix Before Loop Sync.
 pose proof(SourceParallelRuntimeLoopIdle.returned mode fuel pins ds hash parts base gate jobs owner stride total t0
  program before events failed calls(Fault error)Loop installStride programs prefix Prefix Before)as Idle.
 destruct(SourceParallelRuntimeControlledLoop.actual mode fuel pins ds hash parts base gate jobs owner stride total t0
  program before events failed calls(Fault error)Loop installStride programs prefix Prefix)as[visits Trace].
 destruct(SourceParallelRuntimeAppend.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
  _ _ _ Prefix _ _ Trace)as(joined & Initialized & _).
 destruct(SourceParallelRuntimeStopControlCleanup.finish SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
  installStride programs joined true owner failed synced Initialized Sync
  ltac:(intros _ key;unfold SourceParallelRuntimeLoopIdle.Idle in Idle;rewrite Idle;exact I))as[after[Stop[Stopped Readable]]].
 exists after;split;[eapply caught;[exact Loop|exact Stop]|split;[exact Stopped|exact(Readable eq_refl)]].
Qed.
End Program.
End SourceParallelRuntimeCommitStopControl.
Print Assumptions SourceParallelRuntimeCommitStopControl.existing.
Print Assumptions SourceParallelRuntimeCommitStopControl.actual.
Print Assumptions SourceParallelRuntimeCommitStopControl.fault_readable.
Print Assumptions SourceParallelRuntimeCommitStopControl.complete.
