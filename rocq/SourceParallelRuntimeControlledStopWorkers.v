(** Literal stopWorkers control: synchronize first, then walk the promises
    exactly when resolveAll is true. The success branch skips that walk.
    This finite path still requires the uncontended synchronization call;
    it neither joins worker tasks nor proves arbitrary-schedule progress. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourceParallelRuntimeControlledStopSync SourceParallelRuntimeControlledStopFlag
 SourceParallelRuntimeControlledStopNotify SourceParallelRuntimeCleanupState
 SourceParallelRuntimeCleanupTrace SourceParallelRuntimeCleanupWalk SourcePromiseCallerPromiseHistory
 SourcePromiseResolverProgress SourcePromiseProtocol SourcePromiseSlots SourceDeferredPromiseLookup SourcePromiseArrayHistory.
Unset Implicit Arguments.
Module SourceParallelRuntimeControlledStopWorkers.
Section Result.
Context(T:Type).
Definition Run(resolveAll:bool)owner before after:=exists synced,
 SourceParallelRuntimeControlledStopSync.Executed T owner before synced /\
 if resolveAll then SourceParallelRuntimeCleanupWalk.Call T owner synced after else after=synced.
Theorem synchronization_slots owner before synced:
 SourceParallelRuntimeControlledStopSync.Executed T owner before synced->
 SourceParallelRuntimeCleanupState.slots T synced=SourceParallelRuntimeCleanupState.slots T before.
Proof.
 intros[flagged[Flag[physical[Notify Frame]]]];rewrite Frame.
 change(SourceParallelRuntimeCleanupState.slots T flagged=SourceParallelRuntimeCleanupState.slots T before).
 unfold SourceParallelRuntimeCleanupState.slots.
 rewrite(SourceParallelRuntimeControlledStopFlag.caller T owner before flagged Flag);reflexivity.
Qed.
Theorem stopped resolveAll owner before after:Run resolveAll owner before after->
 SourceParallelRuntimeCleanupTrace.stopped T after.
Proof.
 intros[synced[Sync Rest]].
 pose proof(proj1(SourceParallelRuntimeControlledStopSync.stopped T owner before synced Sync))as Stopped.
 destruct resolveAll.
 - eapply SourceParallelRuntimeCleanupTrace.remains_stopped;[eapply SourceParallelRuntimeCleanupWalk.actual;[exact Stopped|exact Rest]|exact Stopped].
 - subst after;exact Stopped.
Qed.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem actual stride programs prefix resolveAll owner before after:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 Run resolveAll owner before after->exists synced visits,
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits synced /\
 SourceParallelRuntimeCleanupTrace.Trace T synced after /\
 (resolveAll=false->after=synced).
Proof.
 intros Prefix[synced[Sync Rest]].
 destruct(SourceParallelRuntimeControlledStopSync.actual T mode fuel pins ds hash parts base gate jobs
  stride programs prefix owner before synced Prefix Sync)as[visits Actual].
 exists synced,visits;split;[exact Actual|].
 destruct resolveAll.
 - split;[eapply SourceParallelRuntimeCleanupWalk.actual;[exact(proj1(SourceParallelRuntimeControlledStopSync.stopped T owner before synced Sync))|exact Rest]|discriminate].
 - subst after;split;[constructor|reflexivity].
Qed.
Theorem finish stride programs prefix resolveAll owner before synced:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 SourceParallelRuntimeControlledStopSync.Executed T owner before synced->
 (resolveAll=true->Forall(SourcePromiseResolverProgress.Available SourceDeferredPromiseLookup.Slot owner)
  (SourceParallelRuntimeCleanupState.slots T before))->
 exists after,Run resolveAll owner before after /\ SourceParallelRuntimeCleanupTrace.stopped T after /\
 (resolveAll=true->Forall(fun cell=>exists value,
   SourcePromiseSlots.read SourceDeferredPromiseLookup.Slot SourceDeferredPromiseLookup.empty cell=Some value)
   (SourceParallelRuntimeCleanupState.slots T after)).
Proof.
 intros Prefix Sync Available.
 pose proof(proj1(SourceParallelRuntimeControlledStopSync.stopped T owner before synced Sync))as Stopped.
 destruct resolveAll.
 - pose proof(SourcePromiseCallerPromiseHistory.initialized mode fuel pins ds hash parts base gate jobs
    (SourceParallelCallerMachine.caller T before)
    (SourceParallelRuntimeMachine.callers T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix))as Good.
   assert(Slots:SourceParallelRuntimeCleanupState.slots T synced=SourceParallelRuntimeCleanupState.slots T before)
    by(exact(synchronization_slots owner before synced Sync)).
   destruct(SourceParallelRuntimeCleanupWalk.complete T owner synced Stopped
    ltac:(rewrite Slots;exact Good)ltac:(rewrite Slots;exact(Available eq_refl)))
    as[after[Cleanup[Trace[Valid[Ready Readable]]]]].
   assert(Executed:Run true owner before after)by(exists synced;split;assumption).
   exists after;split;[exact Executed|split;[exact(stopped true owner before after Executed)|intro;exact Readable]].
 - exists synced;split;[exists synced;split;[exact Sync|reflexivity]|split;[exact Stopped|discriminate]].
Qed.
Theorem retains stride programs prefix resolveAll owner before after:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 Run resolveAll owner before after->
 length(SourceParallelRuntimeCleanupState.slots T after)=length(SourceParallelRuntimeCleanupState.slots T before) /\
 forall key value,SourcePromiseArrayHistory.Read SourceDeferredPromiseLookup.Slot SourceDeferredPromiseLookup.empty
  (SourceParallelRuntimeCleanupState.slots T before)key value->
 SourcePromiseArrayHistory.Read SourceDeferredPromiseLookup.Slot SourceDeferredPromiseLookup.empty
  (SourceParallelRuntimeCleanupState.slots T after)key value.
Proof.
 intros Prefix[synced[Sync Rest]].
 pose proof(synchronization_slots owner before synced Sync)as Slots.
 destruct resolveAll.
 - pose proof(SourcePromiseCallerPromiseHistory.initialized mode fuel pins ds hash parts base gate jobs
    (SourceParallelCallerMachine.caller T before)
    (SourceParallelRuntimeMachine.callers T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix))as Good.
   pose proof(SourceParallelRuntimeCleanupWalk.actual T owner synced after
    (proj1(SourceParallelRuntimeControlledStopSync.stopped T owner before synced Sync))Rest)as Trace.
   pose proof(SourceParallelRuntimeCleanupTrace.projected T synced after Trace)as History.
   destruct(SourcePromiseArrayHistory.history SourceDeferredPromiseLookup.Slot _ _ History
    ltac:(rewrite Slots;exact Good))as[Valid[Size Kept]].
   rewrite Slots in Size,Kept;split;[exact Size|intros key value Read;exact(Kept _ key value Read)].
 - subst after;rewrite Slots;split;[reflexivity|intros;assumption].
Qed.
End Program.
End Result.
End SourceParallelRuntimeControlledStopWorkers.
Print Assumptions SourceParallelRuntimeControlledStopWorkers.actual.
Print Assumptions SourceParallelRuntimeControlledStopWorkers.finish.
Print Assumptions SourceParallelRuntimeControlledStopWorkers.retains.
