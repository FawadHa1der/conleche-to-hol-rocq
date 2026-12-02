(** A completed commit exception handler resolves every slot before
    rethrowing. Readability follows from the actual resolver histories,
    including arbitrary finite interference inside those calls. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeMachine SourceParallelRuntimeAppend
 SourceParallelRuntimeMixedLive SourceParallelRuntimeControlledLoop SourceParallelRuntimeCommitCatch
 SourceParallelRuntimeControlledStopWorkers SourceParallelRuntimeControlledStopSync SourceParallelRuntimeStopObserved
 SourceParallelRuntimeCleanupState SourcePromiseResolverProgress SourcePromiseSlots SourceDeferredPromiseLookup
 SourcePromiseReportedProgram SourceIOEffects SourceProcessEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceParallelRuntimeCommitFault.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs owner stride total t0:nat).
Theorem readable program before events after calls error installStride programs prefix:
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial SourceParallelRuntimeMixedLive.Value ds hash base gate jobs installStride programs)prefix before->
 SourceParallelRuntimeCommitCatch.Run mode fuel pins ds hash parts base gate jobs owner stride total t0
  program before events after calls(Fault error)->
 Forall(fun cell=>exists value,SourcePromiseSlots.read SourceDeferredPromiseLookup.Slot SourceDeferredPromiseLookup.empty cell=Some value)
 (SourceParallelRuntimeCleanupState.slots SourceParallelRuntimeMixedLive.Value after).
Proof.
 intros Prefix Actual.
 destruct(SourceParallelRuntimeCommitCatch.fault_inv mode fuel pins ds hash parts base gate jobs owner stride total t0
  program before events after calls error Actual)as[failed[Loop Stop]].
 destruct(SourceParallelRuntimeControlledLoop.actual mode fuel pins ds hash parts base gate jobs owner stride total t0
  program before events failed calls(Fault error)Loop installStride programs prefix Prefix)as[visits Trace].
 destruct(SourceParallelRuntimeAppend.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
  _ _ _ Prefix _ _ Trace)as(joined & Initialized & _).
 exact(SourceParallelRuntimeStopObserved.readable SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
  installStride programs joined owner failed after Initialized Stop).
Qed.
Theorem complete program before events failed synced calls error installStride programs prefix:
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial SourceParallelRuntimeMixedLive.Value ds hash base gate jobs installStride programs)prefix before->
 SourceParallelRuntimeControlledLoop.Run mode fuel pins ds hash parts base gate jobs owner stride total t0
  program before events failed calls(Fault error)->
 SourceParallelRuntimeControlledStopSync.Executed SourceParallelRuntimeMixedLive.Value owner failed synced->
 Forall(SourcePromiseResolverProgress.Available SourceDeferredPromiseLookup.Slot owner)
  (SourceParallelRuntimeCleanupState.slots SourceParallelRuntimeMixedLive.Value failed)->
 exists after,SourceParallelRuntimeCommitCatch.Run mode fuel pins ds hash parts base gate jobs owner stride total t0
  program before events after calls(Fault error) /\
 Forall(fun cell=>exists value,SourcePromiseSlots.read SourceDeferredPromiseLookup.Slot SourceDeferredPromiseLookup.empty cell=Some value)
  (SourceParallelRuntimeCleanupState.slots SourceParallelRuntimeMixedLive.Value after).
Proof.
 intros Prefix Loop Sync Available.
 destruct(SourceParallelRuntimeControlledLoop.actual mode fuel pins ds hash parts base gate jobs owner stride total t0
  program before events failed calls(Fault error)Loop installStride programs prefix Prefix)as[visits Trace].
 destruct(SourceParallelRuntimeAppend.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
  _ _ _ Prefix _ _ Trace)as(joined & Initialized & _).
 destruct(SourceParallelRuntimeControlledStopWorkers.finish SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
  installStride programs joined true owner failed synced Initialized Sync ltac:(intro;exact Available))as[after[Stop[Stopped Readable]]].
 exists after;split;[eapply SourceParallelRuntimeCommitCatch.caught;[exact Loop|exact Stop]|exact(Readable eq_refl)].
Qed.
End Program.
End SourceParallelRuntimeCommitFault.
Print Assumptions SourceParallelRuntimeCommitFault.readable.
Print Assumptions SourceParallelRuntimeCommitFault.complete.
