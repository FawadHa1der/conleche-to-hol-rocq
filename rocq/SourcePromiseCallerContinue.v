(** Worker-loop continuation selection consumes only the installer's
    exact retained optional head. This routing step belongs to the caller
    after installTimed returns; no queue or reference operation is fabricated. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceDeferredBase SourcePromiseCallerScheduler SourcePromiseCallerPhysical
 SourcePromiseCallerAmbient SourcePromiseFineSchedulerExecution SourceParallelInstallBody SourcePromiseSignalInstruction
 SourcePromiseInstallerRetainedResources SourcePromiseInstallerResources SourceSchedulerPublicationRetained
 SourceSchedulerPublicationReleaseReady SourceSchedulerQueueActorReleaseReturn SourceSchedulerQueueActorCounterTicks
 SourceSchedulerQueueActorPacketOrigin SourceSchedulerRoutedState SourceSchedulerRecordTrace SourceSchedulerQueueActorState
 SourceDeferredCallerProgram SourceSchedulerQueueActorReleaseEntry.
Unset Implicit Arguments.
Module SourcePromiseCallerContinue.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner:nat).
Theorem complete before next:
 SourcePromiseInstallerRetainedResources.Ready owner next before->exists after,
 SourceSchedulerQueueActorReleaseReturn.Step SourceParallelInstallBody.Packet owner next(SourcePromiseCallerPhysical.scheduler before)(SourcePromiseCallerPhysical.scheduler after) /\
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs before after /\
 SourcePromiseInstallerResources.Ready owner after /\
 SourcePromiseCallerScheduler.pending after=SourcePromiseCallerScheduler.pending before /\
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared after)=SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared before) /\
 SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared after))=SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared before)) /\
 SourceSchedulerQueueActorState.actors SourceParallelInstallBody.Packet(SourcePromiseCallerPhysical.scheduler after)owner=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return next).
Proof.
 intros[[Counters At Phase Buffer Unowned]Private].
 set(physical:=SourceSchedulerQueueActorReleaseReturn.consume SourceParallelInstallBody.Packet owner(SourcePromiseCallerPhysical.scheduler before)).
 assert(Selected:SourceSchedulerQueueActorReleaseReturn.Step SourceParallelInstallBody.Packet owner next(SourcePromiseCallerPhysical.scheduler before)physical)by(constructor;assumption).
 assert(Records:SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet physical=SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet(SourcePromiseCallerPhysical.scheduler before))by reflexivity.
 set(after:=SourcePromiseCallerAmbient.scheduled before physical).
 assert(Actual:SourcePromiseCallerScheduler.Step mode fuel pins ds hash parts base gate jobs before after).
 { eapply SourcePromiseCallerAmbient.one;[eapply SourceSchedulerQueueActorReleaseReturn.actual;exact Selected|exact Records|reflexivity]. }
 destruct(SourceSchedulerQueueActorReleaseReturn.frame SourceParallelInstallBody.Packet owner(SourcePromiseCallerPhysical.scheduler before))as[Empty[Scheduler[Receipts[Actors Other]]]].
 exists after;split;[exact Selected|split;[eapply SourcePromiseCallerScheduler.more;[exact Actual|constructor]|split]].
 - split.
   + constructor;[exact Counters|exists next;exact At|exact Phase|exact Empty|exact Unowned].
   + exact Private.
 - split;[reflexivity|split;[reflexivity|split;[reflexivity|exact At]]].
Qed.
End Program.
End SourcePromiseCallerContinue.
Print Assumptions SourcePromiseCallerContinue.complete.
