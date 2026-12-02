(** Cleanup needs no independent per-promise availability premise once the
    reached worker phase is quiet. That phase premise and the literal stop
    synchronization remain explicit task-control obligations. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelRuntimeResolverAvailable SourceParallelRuntimeControlledStopWorkers
 SourceParallelRuntimeControlledStopSync SourceParallelRuntimeCleanupState SourceParallelRuntimeCleanupTrace
 SourceParallelCallerMachine SourceParallelRuntimeMachine SourcePromiseCallerScheduler SourcePromiseFineSchedulerExecution
 SourcePromisePhaseAvailability SourcePromiseSlots SourceDeferredPromiseLookup.
Unset Implicit Arguments.
Module SourceParallelRuntimeStopAvailable.
Section Result.
Context(T:Type).
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem finish stride programs prefix resolveAll owner before synced:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 SourceParallelRuntimeControlledStopSync.Executed T owner before synced->
 (resolveAll=true->forall key,SourcePromisePhaseAvailability.quiet
  (SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T before))owner)key)->
 exists after,SourceParallelRuntimeControlledStopWorkers.Run T resolveAll owner before after /\
 SourceParallelRuntimeCleanupTrace.stopped T after /\
 (resolveAll=true->Forall(fun cell=>exists value,
  SourcePromiseSlots.read SourceDeferredPromiseLookup.Slot SourceDeferredPromiseLookup.empty cell=Some value)
  (SourceParallelRuntimeCleanupState.slots T after)).
Proof.
 intros Prefix Sync Quiet;eapply SourceParallelRuntimeControlledStopWorkers.finish;[exact Prefix|exact Sync|].
 intro Resolve;eapply SourceParallelRuntimeResolverAvailable.available;[exact Prefix|exact(Quiet Resolve)].
Qed.
End Program.
End Result.
End SourceParallelRuntimeStopAvailable.
Print Assumptions SourceParallelRuntimeStopAvailable.finish.
