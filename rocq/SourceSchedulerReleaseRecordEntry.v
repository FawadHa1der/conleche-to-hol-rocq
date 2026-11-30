(** The release loop reads a real dependency index and starts the actual
    decrement at its indexed count cell. Count-array bounds are derived
    from the initialized dependency graph and current frame invariant. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefThreadFrames
 SourceSchedulerCounterCells SourceSchedulerCounterTickProgress SourceSchedulerCounterArrayCalls
 SourceSchedulerQueueActorCounterTicks SourceSchedulerReachableCounter SourceSchedulerGlobalState
 SourceSchedulerGlobalSteps SourceSchedulerGlobalPreservation SourceSchedulerGlobalReady
 SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution SourceSchedulerQueueActorRouting
 SourceSchedulerRawDeferredState SourceSchedulerRoutedState SourceSchedulerCountCalls
 SourceReleaseFrameLifecycle SourceReleaseFramePreservation SourceSchedulerReleaseTraversal
 SourceDependencyGraph SourceSchedulerLabelledRef ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
From ConLeche Require Import SourceSchedulerQueueActorReleaseEntry SourceSchedulerCounterRecordFrames.
Module SourceSchedulerReleaseRecordEntry.
Section Payload.
Context(V:Type).
Theorem start hash base gate ds jobs s who parent slot key:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorReleaseEntry.Ready V who s->nth_error(SourceSchedulerGlobalState.frames V(SourceSchedulerQueueActorCounterTicks.scheduler V s))parent=Some slot->
 SourceReleaseFrameLifecycle.active slot=true->nth_error(SourceSchedulerReleaseTraversal.dependencies(SourceReleaseFrameLifecycle.frame slot))(SourceSchedulerReleaseTraversal.position(SourceReleaseFrameLifecycle.frame slot))=Some key->exists out after,
 SourceSchedulerQueueActorExecution.Step V hash base gate ds jobs s out /\ nth_error(SourceSchedulerGlobalState.counts V(SourceSchedulerQueueActorCounterTicks.scheduler V out))key=Some after /\
 SourceTypedRefProtocol.threads(SourceSchedulerCounterTickProgress.reference after)who=SourceTypedRefProtocol.WaitingModify SourceSchedulerCountCalls.decrement /\
 nth_error(SourceSchedulerGlobalState.frames V(SourceSchedulerQueueActorCounterTicks.scheduler V out))parent=Some(SourceSchedulerQueueActorReleaseEntry.next slot) /\
 SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V out)=SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s) /\ SourceSchedulerQueueActorCounterTicks.Locals V s out /\ SourceSchedulerQueueActorCounterTicks.Physical V s out /\ SourceSchedulerQueueActorCounterTicks.OtherCounts V key s out /\ SourceSchedulerQueueActorCounterTicks.receipts V out=SourceSchedulerQueueActorCounterTicks.receipts V s /\ SourceSchedulerCounterRecordFrames.Cursor V s out.
Proof.
 intros Valid Quiet Frame Active Read.
 destruct(SourceSchedulerQueueActorReleaseEntry.cell V hash base gate ds jobs s parent slot key Valid Frame Read)as[before[At Good]].
 destruct(SourceSchedulerQueueActorReleaseEntry.request who parent before Good(Quiet key before At))as[after[Call Waiting]].
 set(frames:=ExportRoundsSet.set SourceReleaseFrameLifecycle.Slot(SourceSchedulerGlobalState.frames V(SourceSchedulerQueueActorCounterTicks.scheduler V s))parent(SourceSchedulerQueueActorReleaseEntry.next slot)).
 assert(Issue:SourceReleaseFrameLifecycle.issue parent(SourceSchedulerGlobalState.frames V(SourceSchedulerQueueActorCounterTicks.scheduler V s))=Some(frames,key))by(unfold SourceReleaseFrameLifecycle.issue;rewrite Frame,Active,Read;reflexivity).
 exists(SourceSchedulerQueueActorCounterTicks.advanced V s(Some(key,SourceTypedRefProtocol.Silent))None(SourceSchedulerGlobalSteps.released V(SourceSchedulerQueueActorCounterTicks.scheduler V s)parent key frames after)None),after.
 split;[apply SourceSchedulerQueueActorExecution.routing;apply SourceSchedulerQueueActorRouting.scheduler;eapply SourceSchedulerGlobalSteps.release_call;[exact Issue|exact At|exact Call]|split].
 - eapply SourceSchedulerCounterArrayCalls.same;exact At.
 - split;[exact Waiting|split;[eapply SourceReleaseFramePreservation.read_same;exact Frame|split;[reflexivity|split;[intro;reflexivity|split;[split;reflexivity|]]]]].
   split;[intros other Different;apply SourceSchedulerCounterArrayCalls.other;exact Different|split;[unfold SourceSchedulerQueueActorCounterTicks.receipts;cbn;apply app_nil_r|split;reflexivity]].
Qed.
End Payload.
End SourceSchedulerReleaseRecordEntry.
Print Assumptions SourceSchedulerReleaseRecordEntry.start.
