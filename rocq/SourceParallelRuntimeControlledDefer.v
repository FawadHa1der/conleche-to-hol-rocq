(** The source commit's optional deferRecord executes in the common
    runtime. Its entry is the installer's retained head; the resulting
    empty-buffer resources are proved and private/live references are framed. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceDeferredBase SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourcePromiseCallerScheduler SourcePromiseCallerControlledDefer SourcePromiseCallerPhysical SourceParallelInstallBody
 SourcePromiseInstallerRetainedResources SourcePromiseInstallerResources SourceSchedulerControlledDefer
 SourceSchedulerQueueActorState SourceDeferredCallerProgram.
From ConLeche Require Import SourcePromiseFineSchedulerExecution.
Unset Implicit Arguments.
Module SourceParallelRuntimeControlledDefer.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner:nat).
Definition Call before after next:=
 SourcePromiseCallerControlledDefer.Call ds hash base gate jobs owner
  (SourceParallelCallerMachine.caller T before)(SourceParallelCallerMachine.caller T after)next /\
 after=SourceParallelCallerMachine.scheduled T before(SourceParallelCallerMachine.caller T after).
Theorem actual before after next:Call before after next->exists visits,
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intros[Called Frame].
 pose proof(SourcePromiseCallerControlledDefer.actual mode fuel pins ds hash parts base gate jobs owner _ _ next Called)as Body.
 destruct(SourceParallelCallerMachine.lift T mode fuel pins ds hash parts base gate jobs _ _ Body before eq_refl)as[visits Run].
 exists visits;rewrite Frame;exact(SourceParallelRuntimeMachine.included T mode fuel pins ds hash parts base gate jobs _ _ _ Run).
Qed.
Theorem complete stride programs prefix before next:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 SourcePromiseCallerScheduler.pending(SourceParallelCallerMachine.caller T before)owner=None->
 SourcePromiseInstallerRetainedResources.Ready owner next(SourceParallelCallerMachine.caller T before)->exists visits after,
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after /\
 Call before after next /\
 SourcePromiseCallerScheduler.pending(SourceParallelCallerMachine.caller T after)owner=None /\ SourcePromiseInstallerResources.Ready owner(SourceParallelCallerMachine.caller T after) /\
 SourceSchedulerQueueActorState.actors SourceParallelInstallBody.Packet(SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T after))owner=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return None) /\
 SourceParallelCallerMachine.live T after=SourceParallelCallerMachine.live T before /\ SourceParallelCallerMachine.stop T after=SourceParallelCallerMachine.stop T before /\ SourceParallelCallerMachine.self T after=SourceParallelCallerMachine.self T before /\ SourceParallelCallerMachine.counters T after=SourceParallelCallerMachine.counters T before /\
 SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T after)))=SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T before))) /\
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T after))=SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T before)).
Proof.
 intros Prefix Free Retained.
 pose proof(SourceParallelRuntimeMachine.callers T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix)as Initialized.
 destruct(SourcePromiseCallerControlledDefer.complete mode fuel pins ds hash parts base gate jobs owner(SourceParallelCallerMachine.caller T before)next Initialized Free Retained)
 as(out & Body & Called & Pending & Ready & Returned & Promises & Workers).
 destruct(SourceParallelCallerMachine.lift T mode fuel pins ds hash parts base gate jobs _ _ Body before eq_refl)as[visits Run].
 exists visits,(SourceParallelCallerMachine.scheduled T before out);split;[exact(SourceParallelRuntimeMachine.included T mode fuel pins ds hash parts base gate jobs _ _ _ Run)|split;[split;[exact Called|reflexivity]|split;[exact Pending|split;[exact Ready|split;[exact Returned|]]]]].
 split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;assumption]]]].
Qed.
End Program.
End SourceParallelRuntimeControlledDefer.
Print Assumptions SourceParallelRuntimeControlledDefer.complete.

Print Assumptions SourceParallelRuntimeControlledDefer.actual.
