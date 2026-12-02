(** Complete literal release, from dependency traversal through selected
    tail-queue commands and every notification.  The exact control path
    determines all effects; its optional first ready item stays retained. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerReleaseControl SourceSchedulerReleaseControlReply
 SourceSchedulerReleaseControlCollection SourceSchedulerReleaseQueueCollected
 SourceSchedulerQueueActorState SourceSchedulerQueueActorAmbientExecution
 SourceSchedulerQueueActorCounterTicks SourceSchedulerQueueActorReleaseEntry SourceSchedulerQueueActorRecordReady
 SourceSchedulerQueueActorAmbientCalls SourceSchedulerQueueActorMutexProtocol SourceSchedulerMutex
 SourceSchedulerGlobalState SourceSchedulerRoutedState SourceReleaseFrameLifecycle SourceSchedulerReleaseTraversal
 SourceSchedulerReadyRecords SourceDeferredCallerProgram SourceSchedulerRawDeferredState
 SourceSchedulerCounterRecordFrames SourceSchedulerRecordTrace SourceSchedulerQueueActorReleaseReturn
 SourceSchedulerQueueActorEnqueueFrames.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerReleaseControlComplete.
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
 SourceSchedulerReleaseControl.Runs V hash base gate ds jobs who parent
 (SourceSchedulerReleaseControl.state V s SourceSchedulerReleaseControl.Begin)
 (SourceSchedulerReleaseControl.state V out(SourceSchedulerReleaseControl.Done(hd_error(SourceSchedulerReadyRecords.ready replies)))) /\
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
 destruct(SourceSchedulerReleaseControlCollection.initialized V who parent hash base gate ds jobs s deps Before CounterReady Frame Empty)
 as(collected & replies & Collect & Valid & Quiet & CounterAfter & Last & Receipts & Keys & Buffer & Locals & Physical & Cursor).
 pose proof(SourceSchedulerReleaseControl.actual V hash base gate ds jobs who parent _ _ Collect)as Prefix.
 pose proof(SourceSchedulerQueueActorAmbientExecution.history V hash base gate ds jobs s collected
 (SourceSchedulerRecordTrace.ambient_actual V hash base gate ds jobs s collected Prefix)Before)as CollectedValid.
 assert(CollectedAt:SourceSchedulerQueueActorState.actors V collected who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer))by(rewrite Locals;exact At).
 assert(CollectedFree:SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V collected))=None).
 { unfold SourceSchedulerQueueActorMutexProtocol.mutex;rewrite(proj1 Physical);exact Unowned. }
 assert(CollectedPhase:SourceSchedulerQueueActorAmbientCalls.Free V who collected).
 { unfold SourceSchedulerQueueActorAmbientCalls.Free,SourceSchedulerQueueActorMutexProtocol.phase,SourceSchedulerQueueActorMutexProtocol.mutex;rewrite(proj1 Physical);exact Phase. }
 destruct(SourceSchedulerReleaseQueueCollected.collected V hash base gate ds jobs parent collected who answer
 CollectedValid CollectedAt CollectedPhase CollectedFree)
 as(out & Finish & After & OutAt & OutPhase & Kept & Owner).
 change(SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V collected)who=SourceSchedulerReadyRecords.ready replies)in Buffer.
 rewrite Buffer in Finish,OutAt.
 destruct Kept as[Scheduler[Kept ReceiptsAfter]].
 change(SourceSchedulerQueueActorCounterTicks.receipts V out=SourceSchedulerQueueActorCounterTicks.receipts V collected)in ReceiptsAfter.
 change(SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V out)who=firstn 1(SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V collected)who))in Kept.
 change(SourceSchedulerQueueActorCounterTicks.scheduler V out=SourceSchedulerQueueActorCounterTicks.scheduler V collected)in Scheduler.
 exists out,replies;split.
 - eapply SourceSchedulerReleaseControlReply.append;[exact Collect|exact Finish].
 - split;[exact After|split;[exact OutAt|split;[exact Keys|split]]].
   + rewrite ReceiptsAfter;exact Receipts.
   + split.
     * rewrite Kept,Buffer;apply SourceSchedulerQueueActorReleaseReturn.first_kept.
     * split.
       -- unfold SourceSchedulerQueueActorReleaseEntry.Ready;rewrite Scheduler;exact CounterAfter.
       -- split.
          ++ unfold SourceSchedulerQueueActorRecordReady.Ready.
             destruct Cursor as[Cursor Records].
             change(SourceSchedulerGlobalState.records V(SourceSchedulerQueueActorCounterTicks.scheduler V collected)=SourceSchedulerGlobalState.records V(SourceSchedulerQueueActorCounterTicks.scheduler V s))in Records.
             rewrite Scheduler,Records;exact RecordsReady.
          ++ split;[exact OutPhase|split;[exact Owner|]].
             change(SourceSchedulerCounterRecordFrames.scheduler V out=SourceSchedulerCounterRecordFrames.scheduler V collected)in Scheduler.
             unfold SourceSchedulerCounterRecordFrames.Cursor;rewrite Scheduler;exact Cursor.
Qed.
End Payload.
End SourceSchedulerReleaseControlComplete.
Print Assumptions SourceSchedulerReleaseControlComplete.complete.
