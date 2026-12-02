(** The original literal commit try/catch now composes after locked
    worker reads. A heartbeat fault executes stopWorkers true and rethrows
    exactly the same fault; cleanup readiness is derived from the trace. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelRuntimeCommitCatch SourceParallelRuntimeControlledLoop
 SourceParallelReadLoopActual SourceParallelReadStopCleanup SourceParallelRuntimeStopControlCleanup
 SourceParallelCallerMachine SourceParallelRuntimeReadMachine SourceParallelRuntimeMixedLive
 SourceParallelRuntimeCleanupTrace SourceParallelRuntimeCleanupState SourceParallelReadTrace
 SourcePromiseSlots SourceDeferredPromiseLookup SourceIOEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceParallelReadCommitCatch.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs owner stride total t0:nat).
Theorem actual program before events after calls result:
 SourceParallelRuntimeCommitCatch.Run mode fuel pins ds hash parts base gate jobs owner stride total t0 program before events after calls result->forall installStride programs prefix,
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
   pose proof(SourceParallelRuntimeStopControlCleanup.existing SourceParallelRuntimeMixedLive.Value ds hash base gate jobs true owner failed after Stop)as CleanupCall.
   destruct(SourceParallelReadStopCleanup.actual SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
    installStride programs joined true owner failed after Initialized CleanupCall)as[synced[last[Last[Cleanup Same]]]].
   destruct(SourceParallelReadTrace.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
    _ _ _ First _ _ Last)as(visits & Trace & _).
   exists synced,visits;split;assumption.
Qed.
Theorem fault_readable program before events after calls error installStride programs prefix:
 SourceParallelRuntimeReadMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial SourceParallelRuntimeMixedLive.Value ds hash base gate jobs installStride programs)prefix before->
 SourceParallelRuntimeCommitCatch.Run mode fuel pins ds hash parts base gate jobs owner stride total t0
 program before events after calls(Fault error)->
 Forall(fun cell=>exists value,SourcePromiseSlots.read SourceDeferredPromiseLookup.Slot SourceDeferredPromiseLookup.empty cell=Some value)
 (SourceParallelRuntimeCleanupState.slots SourceParallelRuntimeMixedLive.Value after).
Proof.
 intros Prefix Caught.
 destruct(SourceParallelRuntimeCommitCatch.fault_inv mode fuel pins ds hash parts base gate jobs owner stride total t0
 program before events after calls error Caught)as[failed[Loop Stop]].
 destruct(SourceParallelReadLoopActual.actual mode fuel pins ds hash parts base gate jobs owner stride total t0
 program before events failed calls(Fault error)Loop installStride programs prefix Prefix)as[first First].
 destruct(SourceParallelReadTrace.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
 _ _ _ Prefix _ _ First)as[joined[Initialized Members]].
 eapply SourceParallelReadStopCleanup.readable;[exact Initialized|].
 exact(SourceParallelRuntimeStopControlCleanup.existing SourceParallelRuntimeMixedLive.Value ds hash base gate jobs true owner failed after Stop).
Qed.
End Program.
End SourceParallelReadCommitCatch.
