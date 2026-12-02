(** Completed stopWorkers synchronization and optional promise cleanup
    compose with actual locked-read histories. The cleanup's promise
    validity comes from that history, not from a separately assumed run. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelRuntimeStopControlCleanup
 SourceParallelRuntimeStopControl SourceParallelReadStopControl SourceParallelReadPromiseState
 SourceParallelRuntimeReadMachine SourceParallelCallerMachine SourceParallelRuntimeCleanupWalk
 SourceParallelRuntimeCleanupTrace SourceParallelRuntimeCleanupState SourcePromiseCleanupObserved
 SourcePromiseSlots SourceDeferredPromiseLookup.
Unset Implicit Arguments.
Module SourceParallelReadStopCleanup.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem actual stride programs prefix resolveAll owner before after:
 SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 SourceParallelRuntimeStopControlCleanup.Run T ds hash base gate jobs resolveAll owner before after->exists synced visits,
 SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits synced /\
 SourceParallelRuntimeCleanupTrace.Trace T synced after /\ (resolveAll=false->after=synced).
Proof.
 intros Prefix[synced[Sync Rest]].
 destruct(SourceParallelReadStopControl.actual T mode fuel pins ds hash parts base gate jobs
  stride programs prefix owner before synced Prefix Sync)as[visits Actual].
 exists synced,visits;split;[exact Actual|].
 destruct resolveAll.
 - split;[eapply SourceParallelRuntimeCleanupWalk.actual;[exact(SourceParallelRuntimeStopControl.stopped T ds hash base gate jobs owner before synced Sync)|exact Rest]|discriminate].
 - subst after;split;[constructor|reflexivity].
Qed.
Theorem readable stride programs prefix owner before after:
 SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 SourceParallelRuntimeStopControlCleanup.Run T ds hash base gate jobs true owner before after->
 Forall(fun cell=>exists value,SourcePromiseSlots.read SourceDeferredPromiseLookup.Slot SourceDeferredPromiseLookup.empty cell=Some value)
 (SourceParallelRuntimeCleanupState.slots T after).
Proof.
 intros Prefix[synced[Sync[values[Walk Out]]]];subst after.
 pose proof(SourceParallelReadPromiseState.initialized T mode fuel pins ds hash parts base gate jobs stride programs prefix before Prefix)as Good.
 apply(SourcePromiseCleanupObserved.readable SourceDeferredPromiseLookup.Slot SourceDeferredPromiseLookup.empty owner
  (SourceParallelRuntimeCleanupState.slots T synced)values Walk).
 rewrite(SourceParallelRuntimeStopControl.slots T ds hash base gate jobs owner before synced Sync);exact Good.
Qed.
End Program.
End SourceParallelReadStopCleanup.
