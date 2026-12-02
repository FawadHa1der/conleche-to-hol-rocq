(** Full release restores resources through a per-instruction record-preserving trace. *)
(** A complete release call restores the resources needed by a later
    worker call. It executes every dependency decrement, enqueues the
    literal collected tail, and consumes precisely the returned head.
    Record access, cursor bounds, counter access and mutex availability
    are preserved or derived through this actual execution. *)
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
Module SourceSchedulerQueueActorTraceResources.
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
 SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V out)who=[] /\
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
 destruct(SourceSchedulerQueueActorReleaseReturn.complete V hash base gate ds jobs finished who _ After OutAt Head)as[Return[Actual Valid]].
 pose proof(SourceSchedulerQueueActorReleaseReturn.frame V who finished)as[Clear[SameScheduler[SameReceipts[SameActors Physical]]]].
 exists(SourceSchedulerQueueActorReleaseReturn.consume V who finished),replies.
 split;[eapply SourceSchedulerRecordTrace.ambient_append;[exact Run|eapply SourceSchedulerRecordTrace.ambient_more;[exact Actual|
   change(SourceSchedulerGlobalState.records V(SourceSchedulerQueueActorCounterTicks.scheduler V(SourceSchedulerQueueActorReleaseReturn.consume V who finished))=
    SourceSchedulerGlobalState.records V(SourceSchedulerQueueActorCounterTicks.scheduler V finished));rewrite SameScheduler;reflexivity|constructor]]|].
 split;[exact Valid|].
 split;[rewrite SameActors;exact OutAt|].
 split;[exact Keys|].
 split;[rewrite SameReceipts,LastReceipts;exact Receipts|].
 split;[exact Clear|].
 split;[unfold SourceSchedulerQueueActorReleaseEntry.Ready;rewrite SameScheduler;exact OutCounter|].
 split.
 - unfold SourceSchedulerQueueActorRecordReady.Ready;rewrite SameScheduler.
   destruct Cursor as[Cursor Records].
   change(SourceSchedulerGlobalState.records V(SourceSchedulerQueueActorCounterTicks.scheduler V finished)=SourceSchedulerGlobalState.records V(SourceSchedulerQueueActorCounterTicks.scheduler V s))in Records.
   rewrite Records;exact RecordsReady.
 - split;[apply SourceSchedulerQueueActorReleaseReturn.free;exact OutPhase|].
   split;[exact Owner|].
   change(SourceSchedulerCounterRecordFrames.scheduler V(SourceSchedulerQueueActorReleaseReturn.consume V who finished)=SourceSchedulerCounterRecordFrames.scheduler V finished)in SameScheduler.
   unfold SourceSchedulerCounterRecordFrames.Cursor;rewrite SameScheduler;exact Cursor.
Qed.
End Payload.
End SourceSchedulerQueueActorTraceResources.
Print Assumptions SourceSchedulerQueueActorTraceResources.complete.
