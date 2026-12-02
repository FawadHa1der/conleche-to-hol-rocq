(** Literal release stops with the optional first ready item retained.
    No worker continuation consumption occurs here: commit must defer this
    same item, while a worker consumes it when selecting its next call. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorAmbientExecution
 SourceSchedulerQueueActorRecordRelease SourceSchedulerQueueActorReleaseReturn SourceSchedulerQueueActorReleaseEntry
 SourceSchedulerQueueActorRecordReady SourceSchedulerQueueActorCounterTicks SourceSchedulerCounterRecordFrames
 SourceSchedulerQueueActorAmbientCalls SourceSchedulerQueueActorMutexProtocol SourceSchedulerMutex
 SourceSchedulerGlobalState SourceSchedulerRoutedState SourceReleaseFrameLifecycle SourceSchedulerReleaseTraversal
 SourceSchedulerReadyRecords SourceDeferredCallerProgram SourceSchedulerRawDeferredState.
Import ListNotations.
From ConLeche Require Import SourceSchedulerRecordTrace SourceSchedulerQueueActorTraceRelease.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorTraceRetained.
Section Payload.
Context(V:Type).
Theorem complete hash base gate ds jobs s who parent deps answer:
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs s->
 SourceSchedulerQueueActorReleaseEntry.Ready V who s->SourceSchedulerQueueActorRecordReady.Ready V who s->
 SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)->
 SourceSchedulerQueueActorAmbientCalls.Free V who s->
 nth_error(SourceSchedulerGlobalState.frames V(SourceSchedulerQueueActorCounterTicks.scheduler V s))parent=Some(SourceReleaseFrameLifecycle.mkSlot(SourceSchedulerReleaseTraversal.initial deps)true)->
 SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s)who=[]->
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))=None->exists out replies,
 SourceSchedulerRecordTrace.Ambient V hash base gate ds jobs s out /\
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return(hd_error(SourceSchedulerReadyRecords.ready replies))) /\
 map fst replies=deps /\ SourceSchedulerQueueActorCounterTicks.receipts V out=SourceSchedulerQueueActorCounterTicks.receipts V s++replies /\
 SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V out)who=SourceSchedulerQueueActorReleaseReturn.kept(hd_error(SourceSchedulerReadyRecords.ready replies)) /\
 SourceSchedulerQueueActorReleaseEntry.Ready V who out /\ SourceSchedulerQueueActorRecordReady.Ready V who out /\
 SourceSchedulerQueueActorAmbientCalls.Free V who out /\
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V out))=None /\
 SourceSchedulerCounterRecordFrames.Cursor V s out.
Proof.
 intros Before CounterReady RecordsReady At Phase Frame Empty Unowned.
 destruct(SourceSchedulerQueueActorTraceRelease.complete V hash base gate ds jobs s who parent deps answer Before CounterReady At Phase Frame Empty Unowned)
 as[finished[replies[collected[Run[After[OutAt[Collect[Receipts[Keys[Buffer[Finish[OutPhase[Kept[Scheduler[LastReceipts[Owner[OutCounter Cursor]]]]]]]]]]]]]]]]].
 assert(Head:SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V finished)who=SourceSchedulerQueueActorReleaseReturn.kept(hd_error(SourceSchedulerReadyRecords.ready replies))).
 { rewrite Kept;apply SourceSchedulerQueueActorReleaseReturn.first_kept. }
 exists finished,replies;split;[exact Run|split;[exact After|split;[exact OutAt|split;[exact Keys|]]]].
 split;[rewrite LastReceipts;exact Receipts|split;[exact Head|split;[exact OutCounter|split]]].
 - unfold SourceSchedulerQueueActorRecordReady.Ready.
   destruct Cursor as[Cursor Records].
   change(SourceSchedulerGlobalState.records V(SourceSchedulerQueueActorCounterTicks.scheduler V finished)=SourceSchedulerGlobalState.records V(SourceSchedulerQueueActorCounterTicks.scheduler V s))in Records.
   rewrite Records;exact RecordsReady.
 - split;[exact OutPhase|split;[exact Owner|exact Cursor]].
Qed.
End Payload.
End SourceSchedulerQueueActorTraceRetained.
Print Assumptions SourceSchedulerQueueActorTraceRetained.complete.
