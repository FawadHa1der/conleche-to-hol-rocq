(** The error cleanup's observable endpoint is derived from its actual
    execution. It does not assume a preselected readable final array. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourceParallelRuntimeCleanupState SourceParallelRuntimeControlledStopWorkers SourcePromiseCallerPromiseHistory
 SourcePromiseCleanupObserved SourcePromiseSlots SourceDeferredPromiseLookup.
Unset Implicit Arguments.
Module SourceParallelRuntimeStopObserved.
Section Result.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem readable stride programs prefix owner before after:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 SourceParallelRuntimeControlledStopWorkers.Run T true owner before after->
 Forall(fun cell=>exists value,SourcePromiseSlots.read SourceDeferredPromiseLookup.Slot SourceDeferredPromiseLookup.empty cell=Some value)
 (SourceParallelRuntimeCleanupState.slots T after).
Proof.
 intros Prefix[synced[Sync[values[Walk Out]]]];subst after.
 pose proof(SourcePromiseCallerPromiseHistory.initialized mode fuel pins ds hash parts base gate jobs
  (SourceParallelCallerMachine.caller T before)
  (SourceParallelRuntimeMachine.callers T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix))as Good.
 apply(SourcePromiseCleanupObserved.readable SourceDeferredPromiseLookup.Slot SourceDeferredPromiseLookup.empty owner
  (SourceParallelRuntimeCleanupState.slots T synced)values Walk).
 rewrite(SourceParallelRuntimeControlledStopWorkers.synchronization_slots T owner before synced Sync);exact Good.
Qed.
End Result.
End SourceParallelRuntimeStopObserved.
Print Assumptions SourceParallelRuntimeStopObserved.readable.
