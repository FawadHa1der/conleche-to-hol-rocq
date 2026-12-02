(** Completed stop synchronization admits a concrete cleanup walk when
    the calling worker is quiet. Both validity and resolver availability
    are derived from the initialized runtime, including locked reads. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelRuntimeStopControlCleanup SourceParallelRuntimeStopControl
 SourceParallelRuntimeCleanupWalk SourceParallelRuntimeCleanupTrace SourceParallelRuntimeCleanupState
 SourceParallelReadPromiseState SourceParallelReadResolverAvailable SourceParallelRuntimeReadMachine
 SourceParallelCallerMachine SourcePromisePhaseAvailability SourcePromiseFineSchedulerExecution
 SourcePromiseCallerScheduler SourcePromiseSlots SourceDeferredPromiseLookup.
Unset Implicit Arguments.
Module SourceParallelReadStopFinish.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem finish stride programs prefix resolveAll owner before synced:
 SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 SourceParallelRuntimeStopControl.Sync T ds hash base gate jobs owner before synced->
 (resolveAll=true->forall key,SourcePromisePhaseAvailability.quiet
  (SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T before))owner)key)->
 exists after,SourceParallelRuntimeStopControlCleanup.Run T ds hash base gate jobs resolveAll owner before after /\ SourceParallelRuntimeCleanupTrace.stopped T after /\
 (resolveAll=true->Forall(fun cell=>exists value,
  SourcePromiseSlots.read SourceDeferredPromiseLookup.Slot SourceDeferredPromiseLookup.empty cell=Some value)
  (SourceParallelRuntimeCleanupState.slots T after)).
Proof.
 intros Prefix Sync Quiet.
 pose proof(SourceParallelRuntimeStopControl.stopped T ds hash base gate jobs owner before synced Sync)as Stopped.
 destruct resolveAll.
 - pose proof(SourceParallelReadPromiseState.initialized T mode fuel pins ds hash parts base gate jobs stride programs prefix before Prefix)as Good.
   pose proof(SourceParallelReadResolverAvailable.available T mode fuel pins ds hash parts base gate jobs
    stride programs prefix before owner Prefix(Quiet eq_refl))as Available.
   pose proof(SourceParallelRuntimeStopControl.slots T ds hash base gate jobs owner before synced Sync)as Slots.
   destruct(SourceParallelRuntimeCleanupWalk.complete T owner synced Stopped
    ltac:(rewrite Slots;exact Good)ltac:(rewrite Slots;exact Available))
    as[after[Cleanup[Trace[Valid[Ready Readable]]]]].
   assert(Executed:SourceParallelRuntimeStopControlCleanup.Run T ds hash base gate jobs true owner before after)by(exists synced;split;assumption).
   exists after;split;[exact Executed|split;[exact(SourceParallelRuntimeStopControlCleanup.stopped T ds hash base gate jobs true owner before after Executed)|intro;exact Readable]].
 - exists synced;split;[exists synced;split;[exact Sync|reflexivity]|split;[exact Stopped|discriminate]].
Qed.
End Program.
End SourceParallelReadStopFinish.
