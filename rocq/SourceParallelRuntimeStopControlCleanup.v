(** stopWorkers with finite contended synchronization followed by the
    literal optional promise walk. Initialized runtime history supplies
    promise validity, and the actual worker phase supplies availability. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelRuntimeStopControl SourceParallelRuntimeCleanupWalk
 SourceParallelRuntimeCleanupTrace SourceParallelRuntimeCleanupState SourceParallelRuntimeResolverAvailable
 SourceParallelRuntimeControlledStopWorkers SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourcePromiseCallerPromiseHistory SourcePromiseCallerScheduler SourcePromiseFineSchedulerExecution
 SourcePromisePhaseAvailability SourcePromiseCleanupObserved SourcePromiseSlots SourceDeferredPromiseLookup.
Unset Implicit Arguments.
Module SourceParallelRuntimeStopControlCleanup.
Section Result.
Context(T:Type).
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Run(resolveAll:bool)owner before after:=exists synced,
 SourceParallelRuntimeStopControl.Sync T ds hash base gate jobs owner before synced /\
 if resolveAll then SourceParallelRuntimeCleanupWalk.Call T owner synced after else after=synced.
Theorem stopped resolveAll owner before after:Run resolveAll owner before after->
 SourceParallelRuntimeCleanupTrace.stopped T after.
Proof.
 intros[synced[Sync Rest]].
 pose proof(SourceParallelRuntimeStopControl.stopped T ds hash base gate jobs owner before synced Sync)as Stopped.
 destruct resolveAll.
 - eapply SourceParallelRuntimeCleanupTrace.remains_stopped;[eapply SourceParallelRuntimeCleanupWalk.actual;[exact Stopped|exact Rest]|exact Stopped].
 - subst after;exact Stopped.
Qed.
Theorem actual stride programs prefix resolveAll owner before after:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 Run resolveAll owner before after->exists synced visits,
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits synced /\
 SourceParallelRuntimeCleanupTrace.Trace T synced after /\ (resolveAll=false->after=synced).
Proof.
 intros Prefix[synced[Sync Rest]].
 destruct(SourceParallelRuntimeStopControl.actual T mode fuel pins ds hash parts base gate jobs
  stride programs prefix owner before synced Prefix Sync)as[visits Actual].
 exists synced,visits;split;[exact Actual|].
 destruct resolveAll.
 - split;[eapply SourceParallelRuntimeCleanupWalk.actual;[exact(SourceParallelRuntimeStopControl.stopped T ds hash base gate jobs owner before synced Sync)|exact Rest]|discriminate].
 - subst after;split;[constructor|reflexivity].
Qed.
Theorem readable stride programs prefix owner before after:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 Run true owner before after->
 Forall(fun cell=>exists value,SourcePromiseSlots.read SourceDeferredPromiseLookup.Slot SourceDeferredPromiseLookup.empty cell=Some value)
 (SourceParallelRuntimeCleanupState.slots T after).
Proof.
 intros Prefix[synced[Sync[values[Walk Out]]]];subst after.
 pose proof(SourcePromiseCallerPromiseHistory.initialized mode fuel pins ds hash parts base gate jobs
  (SourceParallelCallerMachine.caller T before)
  (SourceParallelRuntimeMachine.callers T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix))as Good.
 apply(SourcePromiseCleanupObserved.readable SourceDeferredPromiseLookup.Slot SourceDeferredPromiseLookup.empty owner
  (SourceParallelRuntimeCleanupState.slots T synced)values Walk).
 rewrite(SourceParallelRuntimeStopControl.slots T ds hash base gate jobs owner before synced Sync);exact Good.
Qed.
Theorem finish stride programs prefix resolveAll owner before synced:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 SourceParallelRuntimeStopControl.Sync T ds hash base gate jobs owner before synced->
 (resolveAll=true->forall key,SourcePromisePhaseAvailability.quiet
  (SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T before))owner)key)->
 exists after,Run resolveAll owner before after /\ SourceParallelRuntimeCleanupTrace.stopped T after /\
 (resolveAll=true->Forall(fun cell=>exists value,
  SourcePromiseSlots.read SourceDeferredPromiseLookup.Slot SourceDeferredPromiseLookup.empty cell=Some value)
  (SourceParallelRuntimeCleanupState.slots T after)).
Proof.
 intros Prefix Sync Quiet.
 pose proof(SourceParallelRuntimeStopControl.stopped T ds hash base gate jobs owner before synced Sync)as Stopped.
 destruct resolveAll.
 - pose proof(SourcePromiseCallerPromiseHistory.initialized mode fuel pins ds hash parts base gate jobs
    (SourceParallelCallerMachine.caller T before)
    (SourceParallelRuntimeMachine.callers T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix))as Good.
   pose proof(SourceParallelRuntimeResolverAvailable.available T mode fuel pins ds hash parts base gate jobs
    stride programs prefix before owner Prefix(Quiet eq_refl))as Available.
   pose proof(SourceParallelRuntimeStopControl.slots T ds hash base gate jobs owner before synced Sync)as Slots.
   destruct(SourceParallelRuntimeCleanupWalk.complete T owner synced Stopped
    ltac:(rewrite Slots;exact Good)ltac:(rewrite Slots;exact Available))
    as[after[Cleanup[Trace[Valid[Ready Readable]]]]].
   assert(Executed:Run true owner before after)by(exists synced;split;assumption).
   exists after;split;[exact Executed|split;[exact(stopped true owner before after Executed)|intro;exact Readable]].
 - exists synced;split;[exists synced;split;[exact Sync|reflexivity]|split;[exact Stopped|discriminate]].
Qed.
Theorem existing resolveAll owner before after:
 SourceParallelRuntimeControlledStopWorkers.Run T resolveAll owner before after->Run resolveAll owner before after.
Proof.
 intros[synced[Sync Rest]];exists synced;split;[eapply SourceParallelRuntimeStopControl.existing;exact Sync|exact Rest].
Qed.
End Program.
End Result.
End SourceParallelRuntimeStopControlCleanup.
Print Assumptions SourceParallelRuntimeStopControlCleanup.actual.
Print Assumptions SourceParallelRuntimeStopControlCleanup.readable.
Print Assumptions SourceParallelRuntimeStopControlCleanup.finish.
