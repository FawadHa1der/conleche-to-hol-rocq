(** Literal optional commit deferral in the same pending-caller
    execution. The retained ready head is transferred to the queue, and the
    reusable empty-buffer installer resources are derived on return. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceDeferredBase SourcePromiseCallerScheduler SourcePromiseCallerPhysical
 SourcePromiseCallerAmbient SourcePromiseClaimAcquired SourcePromiseFineSchedulerExecution SourceParallelInstallBody
 SourcePromiseInstallerRetainedResources SourcePromiseInstallerResources SourcePromiseSignalInstruction
 SourceSchedulerQueueActorTraceDefer SourceSchedulerQueueActorCommitDefer SourceSchedulerQueueActorState
 SourceSchedulerRecordTrace SourceDeferredCallerProgram.
Unset Implicit Arguments.
Module SourcePromiseCallerDefer.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner:nat).
Theorem complete before next:
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)before->SourcePromiseCallerScheduler.pending before owner=None->
 SourcePromiseInstallerRetainedResources.Ready owner next before->exists after,
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs before after /\
 SourceSchedulerQueueActorCommitDefer.Call SourceParallelInstallBody.Packet hash base gate ds jobs owner next(SourcePromiseCallerPhysical.scheduler before)(SourcePromiseCallerPhysical.scheduler after) /\
 SourcePromiseCallerScheduler.pending after owner=None /\ SourcePromiseInstallerResources.Ready owner after /\
 SourceSchedulerQueueActorState.actors SourceParallelInstallBody.Packet(SourcePromiseCallerPhysical.scheduler after)owner=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return None) /\
 SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared after))=SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared before)) /\
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared after)=SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared before).
Proof.
 intros Prefix Free[Retained[Wait[Mutex Unowned]]].
 pose proof(SourcePromiseCallerPhysical.initialized mode fuel pins ds hash parts base gate jobs before Prefix)as Valid.
 destruct(SourceSchedulerQueueActorTraceDefer.complete SourceParallelInstallBody.Packet hash base gate ds jobs(SourcePromiseCallerPhysical.scheduler before)owner next Valid Retained)
 as(physical & Call & Physical & Ready & Returned & Frame).
 set(after:=SourcePromiseCallerAmbient.scheduled before physical).
 pose proof(SourcePromiseCallerAmbient.history mode fuel pins ds hash parts base gate jobs _ _ Physical before eq_refl)as Actual.
 exists after;split;[exact Actual|split;[exact Call|split;[exact Free|split]]].
 - split;[exact Ready|split;[exact Wait|split;assumption]].
 - split;[exact Returned|split;reflexivity].
Qed.
End Program.
End SourcePromiseCallerDefer.
Print Assumptions SourcePromiseCallerDefer.complete.
