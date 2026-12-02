(** Cleanup readiness at the exception point follows from the actual
    commit loop. No separate phase or per-promise availability certificate
    is required at the failed endpoint. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelRuntimeLoopIdle SourceParallelRuntimeResolverAvailable
 SourceParallelRuntimeCommitFault SourceParallelRuntimeCommitCatch SourceParallelRuntimeControlledLoop
 SourceParallelRuntimeControlledStopSync SourceParallelRuntimeAppend SourceParallelRuntimeMixedLive
 SourceParallelCallerMachine SourceParallelRuntimeMachine SourceParallelRuntimeCleanupState
 SourcePromiseSlots SourceDeferredPromiseLookup SourceIOEffects.
Import SourceIOEffects.
Unset Implicit Arguments.
Module SourceParallelRuntimeCommitFaultReady.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner stride total t0:nat).
Theorem complete program before events failed synced calls error installStride programs prefix:
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial SourceParallelRuntimeMixedLive.Value ds hash base gate jobs installStride programs)prefix before->
 SourceParallelRuntimeLoopIdle.Idle owner before->
 SourceParallelRuntimeControlledLoop.Run mode fuel pins ds hash parts base gate jobs owner stride total t0
  program before events failed calls(Fault error)->
 SourceParallelRuntimeControlledStopSync.Executed SourceParallelRuntimeMixedLive.Value owner failed synced->
 exists after,SourceParallelRuntimeCommitCatch.Run mode fuel pins ds hash parts base gate jobs owner stride total t0
  program before events after calls(Fault error) /\
 Forall(fun cell=>exists value,SourcePromiseSlots.read SourceDeferredPromiseLookup.Slot SourceDeferredPromiseLookup.empty cell=Some value)
 (SourceParallelRuntimeCleanupState.slots SourceParallelRuntimeMixedLive.Value after).
Proof.
 intros Prefix Before Loop Sync.
 pose proof(SourceParallelRuntimeLoopIdle.returned mode fuel pins ds hash parts base gate jobs owner stride total t0
  program before events failed calls(Fault error)Loop installStride programs prefix Prefix Before)as Idle.
 destruct(SourceParallelRuntimeControlledLoop.actual mode fuel pins ds hash parts base gate jobs owner stride total t0
  program before events failed calls(Fault error)Loop installStride programs prefix Prefix)as[visits Trace].
 destruct(SourceParallelRuntimeAppend.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ Trace)as(joined & Initialized & _).
 eapply SourceParallelRuntimeCommitFault.complete;[exact Prefix|exact Loop|exact Sync|].
 eapply SourceParallelRuntimeResolverAvailable.idle;[exact Initialized|exact Idle].
Qed.
End Program.
End SourceParallelRuntimeCommitFaultReady.
Print Assumptions SourceParallelRuntimeCommitFaultReady.complete.
