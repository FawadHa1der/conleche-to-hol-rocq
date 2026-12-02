(** Complete physical release executes in the same initialized caller
    machine. It derives the dependency decrements, ready replies, tail enqueue,
    notifications and returned continuation from the actual activated frame.
    Caller counter/queue availability remains an explicit source-control
    boundary until the enclosing installer and worker programs discharge it. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseCallerAmbient SourcePromiseCallerPhysical
 SourcePromiseClaimAcquired SourcePromiseFineSchedulerExecution SourceParallelInstallBody SourceSchedulerQueueActorTraceResources
 SourceSchedulerQueueActorReleaseEntry SourceSchedulerQueueActorRecordReady SourceSchedulerQueueActorState
 SourceSchedulerQueueActorCounterTicks SourceSchedulerQueueActorAmbientCalls SourceSchedulerQueueActorMutexProtocol
 SourceSchedulerGlobalState SourceSchedulerRoutedState SourceSchedulerMutex SourceReleaseFrameLifecycle
 SourceSchedulerReleaseTraversal SourceSchedulerReadyRecords SourceDeferredCallerProgram.
Import ListNotations.
From ConLeche Require Import SourceSchedulerRecordTrace.
Unset Implicit Arguments.
Module SourcePromiseCallerReleaseFrame.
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
 SourceSchedulerRoutedState.buffers SourceParallelInstallBody.Packet(SourceSchedulerQueueActorCounterTicks.routing SourceParallelInstallBody.Packet(SourcePromiseCallerPhysical.scheduler after))owner=[] /\
 SourceSchedulerQueueActorReleaseEntry.Ready SourceParallelInstallBody.Packet owner(SourcePromiseCallerPhysical.scheduler after) /\
 SourceSchedulerQueueActorRecordReady.ArrayReady SourceParallelInstallBody.Packet owner(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared after)) /\
 SourceSchedulerQueueActorAmbientCalls.Free SourceParallelInstallBody.Packet owner(SourcePromiseCallerPhysical.scheduler after) /\
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex SourceParallelInstallBody.Packet(SourceSchedulerQueueActorState.shared SourceParallelInstallBody.Packet(SourcePromiseCallerPhysical.scheduler after)))=None /\
 SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared after))=SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared before)) /\
 SourceParallelInstallBody.waiting(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared after))=SourceParallelInstallBody.waiting(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared before)) /\
 SourceParallelInstallBody.mutex(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared after))=SourceParallelInstallBody.mutex(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared before)) /\
 SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared after)=SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared before) /\
 SourceSchedulerRecordTrace.Ambient SourceParallelInstallBody.Packet hash base gate ds jobs(SourcePromiseCallerPhysical.scheduler before)(SourcePromiseCallerPhysical.scheduler after).
Proof.
 intros Prefix Free Counters At Phase Frame Empty Unowned.
 pose proof(SourcePromiseCallerPhysical.initialized mode fuel pins ds hash parts base gate jobs before Prefix)as Valid.
 pose proof(SourcePromiseCallerScheduler.available mode fuel pins ds hash parts base gate jobs before owner Prefix Free)as RecordsReady.
 destruct(SourceSchedulerQueueActorTraceResources.complete SourceParallelInstallBody.Packet hash base gate ds jobs(SourcePromiseCallerPhysical.scheduler before)owner key deps answer
  Valid Counters RecordsReady At Phase Frame Empty Unowned)
 as(physical & replies & Run & AfterValid & OutAt & Keys & Receipts & Cleared & CounterAfter & RecordAfter & FreeAfter & UnownedAfter & Cursor).
 set(after:=SourcePromiseCallerAmbient.scheduled before physical).
 assert(Actual:SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs before after).
 { exact(SourcePromiseCallerAmbient.history mode fuel pins ds hash parts base gate jobs _ _ Run before eq_refl). }
 exists after,replies;split;[exact Actual|split].
 - eapply SourcePromiseClaimAcquired.append;[exact Prefix|exact Actual].
 - split;[exact Free|split;[exact OutAt|split;[exact Keys|split;[exact Receipts|split;[exact Cleared|split;[exact CounterAfter|split;[exact RecordAfter|split;[exact FreeAfter|split;[exact UnownedAfter|]]]]]]]]].
   split;[reflexivity|split;[reflexivity|split;[reflexivity|split]]].
   + exact(SourceSchedulerRecordTrace.ambient_frame SourceParallelInstallBody.Packet hash base gate ds jobs _ _ Run).
   + exact Run.
Qed.
End Program.
End SourcePromiseCallerReleaseFrame.
