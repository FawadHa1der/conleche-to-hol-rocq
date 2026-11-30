(** Complete source release after its publication-activated frame is
    available: execute every dependent decrement, collect actual ready
    replies, switch to the literal queue call, enqueue the tail and return
    the first ready dependency. The caller and all queue resources persist
    in a repeated-call history. Worker/publication placement remains the
    enclosing control-flow correspondence. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution
 SourceSchedulerQueueActorRepeatedExecution SourceSchedulerQueueActorCollectedRelease SourceDeferredCallerProgram
 SourceSchedulerQueueActorCounterTicks SourceSchedulerQueueActorReleaseEntry SourceSchedulerQueueActorReleaseCollection
 SourceSchedulerGlobalState SourceSchedulerRoutedState SourceReleaseFrameLifecycle SourceSchedulerReleaseTraversal
 SourceSchedulerReadyRecords SourceSchedulerQueueActorMutexProtocol SourceSchedulerMutex SourceSchedulerRawDeferredState SourceDeferredCallerLockGrammar.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorReleaseComplete.
Section Payload.
Context(V:Type).
Theorem complete hash base gate ds jobs s who parent deps answer:
 SourceSchedulerQueueActorRepeatedExecution.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorReleaseEntry.Ready V who s->
 SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)->
 nth_error(SourceSchedulerGlobalState.frames V(SourceSchedulerQueueActorCounterTicks.scheduler V s))parent=Some(SourceReleaseFrameLifecycle.mkSlot(SourceSchedulerReleaseTraversal.initial deps)true)->
 SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s)who=[]->SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))=None->exists out replies collected,
 SourceSchedulerQueueActorRepeatedExecution.Runs V hash base gate ds jobs s out /\ SourceSchedulerQueueActorRepeatedExecution.Valid V hash base gate ds jobs out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return(hd_error(SourceSchedulerReadyRecords.ready replies))) /\
 SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs s collected /\
 SourceSchedulerQueueActorCounterTicks.receipts V collected=SourceSchedulerQueueActorCounterTicks.receipts V s++replies /\ map fst replies=deps /\
 SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V collected)who=SourceSchedulerReadyRecords.ready replies /\
 SourceSchedulerQueueActorRepeatedExecution.Runs V hash base gate ds jobs collected out.
Proof.
 intros Before Available At Frame Empty Free.
 destruct(SourceSchedulerQueueActorReleaseCollection.initialized V hash base gate ds jobs s who parent deps(proj1 Before)(proj1(proj2 Before))Available Frame Empty)
 as[collected[replies[Collect[Valid[Quiet[CounterReady[Last[Receipts[Keys[Buffer[Locals Physical]]]]]]]]]]].
 pose proof(SourceSchedulerQueueActorRepeatedExecution.lift V hash base gate ds jobs s collected Collect)as Prefix.
 pose proof(SourceSchedulerQueueActorRepeatedExecution.history V hash base gate ds jobs s collected Prefix Before)as CollectedValid.
 assert(CollectedAt:SourceSchedulerQueueActorState.actors V collected who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer))by(rewrite Locals;exact At).
 assert(CollectedFree:SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V collected))=None).
 { unfold SourceSchedulerQueueActorMutexProtocol.mutex;rewrite(proj1 Physical);exact Free. }
 destruct(SourceSchedulerQueueActorCollectedRelease.complete V hash base gate ds jobs collected who answer CollectedValid CollectedAt CollectedFree)as[out[Finish OutAt]].
 rewrite Buffer in OutAt.
 assert(Execution:SourceSchedulerQueueActorRepeatedExecution.Runs V hash base gate ds jobs s out)by(eapply SourceSchedulerQueueActorRepeatedExecution.append;[exact Prefix|exact Finish]).
 exists out,replies,collected;split;[exact Execution|split;[eapply SourceSchedulerQueueActorRepeatedExecution.history;[exact Execution|exact Before]|]].
 split;[exact OutAt|split;[exact Collect|split;[exact Receipts|split;[exact Keys|split;assumption]]]].
Qed.
Theorem reachable hash base gate ds jobs programs s who parent deps answer:
 (forall actor,SourceDeferredCallerLockGrammar.Typed SourceDeferredCallerLockGrammar.Free(programs actor))->
 SourceSchedulerQueueActorRepeatedExecution.Runs V hash base gate ds jobs(SourceSchedulerQueueActorState.initial V hash base gate ds jobs programs)s->
 SourceSchedulerQueueActorReleaseEntry.Ready V who s->SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)->
 nth_error(SourceSchedulerGlobalState.frames V(SourceSchedulerQueueActorCounterTicks.scheduler V s))parent=Some(SourceReleaseFrameLifecycle.mkSlot(SourceSchedulerReleaseTraversal.initial deps)true)->
 SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s)who=[]->SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))=None->exists out replies collected,
 SourceSchedulerQueueActorRepeatedExecution.Runs V hash base gate ds jobs(SourceSchedulerQueueActorState.initial V hash base gate ds jobs programs)out /\
 SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return(hd_error(SourceSchedulerReadyRecords.ready replies))) /\
 SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs s collected /\
 SourceSchedulerQueueActorCounterTicks.receipts V collected=SourceSchedulerQueueActorCounterTicks.receipts V s++replies /\ map fst replies=deps /\
 SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V collected)who=SourceSchedulerReadyRecords.ready replies /\ SourceSchedulerQueueActorRepeatedExecution.Runs V hash base gate ds jobs collected out.
Proof.
 intros Programs History Available At Frame Empty Free.
 destruct(complete hash base gate ds jobs s who parent deps answer(SourceSchedulerQueueActorRepeatedExecution.reachable V hash base gate ds jobs programs s Programs History)Available At Frame Empty Free)
 as[out[replies[collected[Run[After Rest]]]]].
 exists out,replies,collected;split;[eapply SourceSchedulerQueueActorRepeatedExecution.append;[exact History|exact Run]|exact Rest].
Qed.
End Payload.
End SourceSchedulerQueueActorReleaseComplete.
Print Assumptions SourceSchedulerQueueActorReleaseComplete.complete.
Print Assumptions SourceSchedulerQueueActorReleaseComplete.reachable.
