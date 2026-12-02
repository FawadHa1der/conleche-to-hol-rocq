(** The literal retained release also preserves every fine-worker phase
    and pending-caller control. Its actual record-preserving physical trace
    lifts directly with these fields fixed; this is no additional runtime
    step and consumes no retained continuation. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseCallerAmbient SourcePromiseCallerPhysical
 SourcePromiseClaimAcquired SourcePromiseFineSchedulerExecution SourceParallelInstallBody SourceSchedulerQueueActorTraceRetained
 SourceSchedulerQueueActorReleaseEntry SourceSchedulerQueueActorRecordReady SourceSchedulerQueueActorState
 SourceSchedulerQueueActorCounterTicks SourceSchedulerQueueActorAmbientCalls SourceSchedulerQueueActorMutexProtocol
 SourceSchedulerGlobalState SourceSchedulerRoutedState SourceSchedulerMutex SourceReleaseFrameLifecycle
 SourceSchedulerReleaseTraversal SourceSchedulerReadyRecords SourceDeferredCallerProgram.
Import ListNotations.
From ConLeche Require Import SourceSchedulerRecordTrace SourceSchedulerQueueActorReleaseReturn.
From ConLeche Require Import SourcePromiseCallerReleaseRetained.
Unset Implicit Arguments.
Module SourcePromiseCallerReleaseState.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Theorem complete before deps answer:
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)before->SourcePromiseCallerScheduler.pending before owner=None->
 SourceSchedulerQueueActorReleaseEntry.Ready SourceParallelInstallBody.Packet owner(SourcePromiseCallerPhysical.scheduler before)->
 SourceSchedulerQueueActorState.actors SourceParallelInstallBody.Packet(SourcePromiseCallerPhysical.scheduler before)owner=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)->
 SourceSchedulerQueueActorAmbientCalls.Free SourceParallelInstallBody.Packet owner(SourcePromiseCallerPhysical.scheduler before)->
 nth_error(SourceSchedulerGlobalState.frames SourceParallelInstallBody.Packet(SourceSchedulerQueueActorCounterTicks.scheduler SourceParallelInstallBody.Packet(SourcePromiseCallerPhysical.scheduler before)))key=
 Some(SourceReleaseFrameLifecycle.mkSlot(SourceSchedulerReleaseTraversal.initial deps)true)->
 SourceSchedulerRoutedState.buffers SourceParallelInstallBody.Packet(SourceSchedulerQueueActorCounterTicks.routing SourceParallelInstallBody.Packet(SourcePromiseCallerPhysical.scheduler before))owner=[]->
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex SourceParallelInstallBody.Packet(SourceSchedulerQueueActorState.shared SourceParallelInstallBody.Packet(SourcePromiseCallerPhysical.scheduler before)))=None->
 exists after replies,SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs before after /\
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)after /\ SourcePromiseCallerScheduler.pending after owner=None /\
 SourceSchedulerQueueActorState.actors SourceParallelInstallBody.Packet(SourcePromiseCallerPhysical.scheduler after)owner=
 SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return(hd_error(SourceSchedulerReadyRecords.ready replies))) /\
 map fst replies=deps /\ SourceSchedulerQueueActorCounterTicks.receipts SourceParallelInstallBody.Packet(SourcePromiseCallerPhysical.scheduler after)=
 SourceSchedulerQueueActorCounterTicks.receipts SourceParallelInstallBody.Packet(SourcePromiseCallerPhysical.scheduler before)++replies /\
 SourceSchedulerRoutedState.buffers SourceParallelInstallBody.Packet(SourceSchedulerQueueActorCounterTicks.routing SourceParallelInstallBody.Packet(SourcePromiseCallerPhysical.scheduler after))owner=SourceSchedulerQueueActorReleaseReturn.kept(hd_error(SourceSchedulerReadyRecords.ready replies)) /\
 SourceSchedulerQueueActorReleaseEntry.Ready SourceParallelInstallBody.Packet owner(SourcePromiseCallerPhysical.scheduler after) /\
 SourceSchedulerQueueActorRecordReady.ArrayReady SourceParallelInstallBody.Packet owner(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared after)) /\
 SourceSchedulerQueueActorAmbientCalls.Free SourceParallelInstallBody.Packet owner(SourcePromiseCallerPhysical.scheduler after) /\
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex SourceParallelInstallBody.Packet(SourceSchedulerQueueActorState.shared SourceParallelInstallBody.Packet(SourcePromiseCallerPhysical.scheduler after)))=None /\
 SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared after))=SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared before)) /\
 SourceParallelInstallBody.waiting(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared after))=SourceParallelInstallBody.waiting(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared before)) /\
 SourceParallelInstallBody.mutex(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared after))=SourceParallelInstallBody.mutex(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared before)) /\
 SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared after)=SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared before) /\
 SourceSchedulerRecordTrace.Ambient SourceParallelInstallBody.Packet hash base gate ds jobs(SourcePromiseCallerPhysical.scheduler before)(SourcePromiseCallerPhysical.scheduler after) /\
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared after)=SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared before) /\
 SourcePromiseCallerScheduler.pending after=SourcePromiseCallerScheduler.pending before.
Proof.
 intros Prefix Free Counters At Phase Frame Empty Unowned.
 destruct(SourcePromiseCallerReleaseRetained.complete mode fuel pins ds hash parts base gate jobs owner key before deps answer Prefix Free Counters At Phase Frame Empty Unowned)
 as(raw & replies & OldRun & OldPrefix & OldFree & OutAt & Keys & Receipts & Kept & OutCounters & OutRecords & OutPhase & OutMutex & Promises & Wait & Mutex & Records & Physical).
 set(after:=SourcePromiseCallerAmbient.scheduled before(SourcePromiseCallerPhysical.scheduler raw)).
 assert(Actual:SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs before after).
 { exact(SourcePromiseCallerAmbient.history mode fuel pins ds hash parts base gate jobs _ _ Physical before eq_refl). }
 exists after,replies;split;[exact Actual|split].
 - eapply SourcePromiseClaimAcquired.append;[exact Prefix|exact Actual].
 - split;[exact Free|split;[exact OutAt|split;[exact Keys|split;[exact Receipts|split;[exact Kept|split;[exact OutCounters|split;[exact OutRecords|split;[exact OutPhase|split;[exact OutMutex|]]]]]]]]].
   split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Records|split;[exact Physical|split;reflexivity]]]]].
Qed.
End Program.
End SourcePromiseCallerReleaseState.
