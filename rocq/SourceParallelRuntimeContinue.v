(** Lift the worker's exact retained-continuation consumption into the
    common runtime. Private/live objects and caller phases are preserved;
    the empty-buffer resources are derived for the ensuing tryTake. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceDeferredBase SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourcePromiseCallerContinue SourcePromiseCallerScheduler SourcePromiseCallerPhysical SourcePromiseFineSchedulerExecution
 SourceParallelInstallBody SourcePromiseInstallerRetainedResources SourcePromiseInstallerResources
 SourceSchedulerQueueActorReleaseReturn SourceSchedulerQueueActorState SourceDeferredCallerProgram.
Unset Implicit Arguments.
Module SourceParallelRuntimeContinue.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner:nat).
Theorem complete before next:
 SourcePromiseInstallerRetainedResources.Ready owner next(SourceParallelCallerMachine.caller T before)->exists visits after,
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after /\
 SourceSchedulerQueueActorReleaseReturn.Step SourceParallelInstallBody.Packet owner next(SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T before))(SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T after)) /\
 SourcePromiseInstallerResources.Ready owner(SourceParallelCallerMachine.caller T after) /\
 SourcePromiseCallerScheduler.pending(SourceParallelCallerMachine.caller T after)=SourcePromiseCallerScheduler.pending(SourceParallelCallerMachine.caller T before) /\
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T after))=SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T before)) /\
 SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T after)))=SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T before))) /\
 SourceParallelCallerMachine.live T after=SourceParallelCallerMachine.live T before /\ SourceParallelCallerMachine.stop T after=SourceParallelCallerMachine.stop T before /\ SourceParallelCallerMachine.self T after=SourceParallelCallerMachine.self T before /\ SourceParallelCallerMachine.counters T after=SourceParallelCallerMachine.counters T before.
Proof.
 intro Retained.
 destruct(SourcePromiseCallerContinue.complete mode fuel pins ds hash parts base gate jobs owner(SourceParallelCallerMachine.caller T before)next Retained)
 as(out & Selected & Body & Ready & Pending & Workers & Promises & Returned).
 destruct(SourceParallelCallerMachine.lift T mode fuel pins ds hash parts base gate jobs _ _ Body before eq_refl)as[visits Run].
 exists visits,(SourceParallelCallerMachine.scheduled T before out);split;[exact(SourceParallelRuntimeMachine.included T mode fuel pins ds hash parts base gate jobs _ _ _ Run)|split;[exact Selected|split;[exact Ready|split;[exact Pending|split;[exact Workers|split;[exact Promises|]]]]]].
 split;[reflexivity|split;[reflexivity|split;reflexivity]].
Qed.
End Program.
End SourceParallelRuntimeContinue.
Print Assumptions SourceParallelRuntimeContinue.complete.
