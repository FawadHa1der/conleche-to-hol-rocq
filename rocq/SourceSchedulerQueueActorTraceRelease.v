(** Complete release with a checked record frame at every intermediate step. *)
(** The complete release call composes actual dependent decrements,
    collected receipts, literal tail enqueue and notification in the
    ambient-worker execution. Only the release caller needs a free
    mutex phase; other workers may be asleep. Its phase is restored at
    return. Publication/commit-handshake placement, the empty buffer and
    available counter calls still belong to the enclosing worker. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorAmbientCalls SourceDeferredCallerProgram
 SourceSchedulerQueueActorCounterTicks SourceSchedulerQueueActorReleaseEntry SourceSchedulerQueueActorReleaseCollection
 SourceSchedulerGlobalState SourceSchedulerRoutedState SourceReleaseFrameLifecycle SourceSchedulerReleaseTraversal
 SourceSchedulerReadyRecords SourceSchedulerQueueActorMutexProtocol SourceSchedulerMutex SourceSchedulerRawDeferredState.
Import ListNotations.
From ConLeche Require Import SourceSchedulerQueueActorCollectedFrame SourceSchedulerQueueActorEnqueueFrames.
From ConLeche Require Import SourceSchedulerReleaseRecordCollection SourceSchedulerCounterRecordFrames.
From ConLeche Require Import SourceSchedulerRecordTrace SourceSchedulerReleaseTraceCollection SourceSchedulerQueuePublicationMeasure.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorTraceRelease.
Section Payload.
Context(V:Type).
Theorem complete hash base gate ds jobs s who parent deps answer:
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorReleaseEntry.Ready V who s->
 SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)->SourceSchedulerQueueActorAmbientCalls.Free V who s->
 nth_error(SourceSchedulerGlobalState.frames V(SourceSchedulerQueueActorCounterTicks.scheduler V s))parent=Some(SourceReleaseFrameLifecycle.mkSlot(SourceSchedulerReleaseTraversal.initial deps)true)->
 SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s)who=[]->SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))=None->exists out replies collected,
 SourceSchedulerRecordTrace.Ambient V hash base gate ds jobs s out /\ SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return(hd_error(SourceSchedulerReadyRecords.ready replies))) /\
 SourceSchedulerRecordTrace.Primitive V hash base gate ds jobs s collected /\
 SourceSchedulerQueueActorCounterTicks.receipts V collected=SourceSchedulerQueueActorCounterTicks.receipts V s++replies /\ map fst replies=deps /\
 SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V collected)who=SourceSchedulerReadyRecords.ready replies /\
 SourceSchedulerRecordTrace.Ambient V hash base gate ds jobs collected out /\ SourceSchedulerQueueActorAmbientCalls.Free V who out /\
 SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V out)who=firstn 1(SourceSchedulerReadyRecords.ready replies) /\
 SourceSchedulerQueueActorCounterTicks.scheduler V out=SourceSchedulerQueueActorCounterTicks.scheduler V collected /\
 SourceSchedulerQueueActorCounterTicks.receipts V out=SourceSchedulerQueueActorCounterTicks.receipts V collected /\
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V out))=None /\ SourceSchedulerQueueActorReleaseEntry.Ready V who out /\ SourceSchedulerCounterRecordFrames.Cursor V s out.
Proof.
 intros Before Available At Phase Frame Empty Unowned.
 destruct(SourceSchedulerReleaseTraceCollection.initialized V hash base gate ds jobs s who parent deps(proj1 Before)(proj1(proj2 Before))Available Frame Empty)
 as[collected[replies[Collect[Valid[Quiet[CounterReady[Last[Receipts[Keys[Buffer[Locals[Physical RecordFrame]]]]]]]]]]]].
 pose proof(SourceSchedulerRecordTrace.lift V hash base gate ds jobs s collected Collect)as Prefix.
 pose proof(SourceSchedulerQueueActorAmbientExecution.history V hash base gate ds jobs s collected(SourceSchedulerRecordTrace.ambient_actual V hash base gate ds jobs s collected Prefix)Before)as CollectedValid.
 assert(CollectedAt:SourceSchedulerQueueActorState.actors V collected who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer))by(rewrite Locals;exact At).
 assert(CollectedFree:SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V collected))=None).
 { unfold SourceSchedulerQueueActorMutexProtocol.mutex;rewrite(proj1 Physical);exact Unowned. }
 assert(CollectedPhase:SourceSchedulerQueueActorAmbientCalls.Free V who collected).
 { unfold SourceSchedulerQueueActorAmbientCalls.Free,SourceSchedulerQueueActorMutexProtocol.phase,SourceSchedulerQueueActorMutexProtocol.mutex;rewrite(proj1 Physical);exact Phase. }
 destruct(SourceSchedulerQueueActorCollectedFrame.collected V hash base gate ds jobs collected who answer CollectedValid CollectedAt CollectedPhase CollectedFree)
 as[out[FinishRaw[OutAt[OutPhase[Kept Owner]]]]].
 destruct Kept as[Scheduler[Local ReceiptsAfter]].
 change(SourceSchedulerQueueActorCounterTicks.scheduler V out=SourceSchedulerQueueActorCounterTicks.scheduler V collected)in Scheduler.
 assert(Finish:SourceSchedulerRecordTrace.Ambient V hash base gate ds jobs collected out).
 { eapply SourceSchedulerQueuePublicationMeasure.ambient_trace;[exact FinishRaw|exact CollectedValid|].
   change(length(SourceSchedulerGlobalState.publications V(SourceSchedulerQueueActorCounterTicks.scheduler V collected))=
    length(SourceSchedulerGlobalState.publications V(SourceSchedulerQueueActorCounterTicks.scheduler V out)));rewrite Scheduler;reflexivity. }
 rewrite Buffer in OutAt.
 assert(Execution:SourceSchedulerRecordTrace.Ambient V hash base gate ds jobs s out)by(eapply SourceSchedulerRecordTrace.ambient_append;[exact Prefix|exact Finish]).
 exists out,replies,collected;split;[exact Execution|split;[eapply SourceSchedulerQueueActorAmbientExecution.history;[exact(SourceSchedulerRecordTrace.ambient_actual V hash base gate ds jobs s out Execution)|exact Before]|]].
 split;[exact OutAt|].
 split;[exact Collect|].
 split;[exact Receipts|].
 split;[exact Keys|].
 split;[exact Buffer|].
 split;[exact Finish|].
 split;[exact OutPhase|].

 split;[rewrite<-Buffer;exact Local|split;[exact Scheduler|split;[exact ReceiptsAfter|split;[exact Owner|]]]].
   split;[unfold SourceSchedulerQueueActorReleaseEntry.Ready;rewrite Scheduler;exact CounterReady|].
   change(SourceSchedulerCounterRecordFrames.scheduler V out=SourceSchedulerCounterRecordFrames.scheduler V collected)in Scheduler.
   unfold SourceSchedulerCounterRecordFrames.Cursor;rewrite Scheduler;exact RecordFrame.
Qed.
End Payload.
End SourceSchedulerQueueActorTraceRelease.
Print Assumptions SourceSchedulerQueueActorTraceRelease.complete.
