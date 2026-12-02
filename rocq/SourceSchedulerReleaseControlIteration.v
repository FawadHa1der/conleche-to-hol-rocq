(** One literal source release iteration: read the next dependency,
    issue its decrement, take its actual reply, and resume collection.
    Source control and every intermediate record frame are retained. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerReleaseControl SourceSchedulerReleaseControlReply
 SourceSchedulerCounterRecordFrames SourceSchedulerQueueActorReleaseEntry SourceSchedulerQueueActorCounterTicks
 SourceSchedulerCounterTickProgress SourceSchedulerCounterCells SourceSchedulerCounterArrayCalls
 SourceSchedulerGlobalState SourceSchedulerGlobalSteps SourceSchedulerRoutedState
 SourceSchedulerQueueActorState SourceSchedulerQueueActorAmbientExecution SourceSchedulerRecordTrace
 SourceReleaseFrameLifecycle SourceReleaseFramePreservation SourceSchedulerReleaseTraversal
 SourceTypedRefProtocol SourceSchedulerCountCalls ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerReleaseControlIteration.
Section Payload.
Context(V:Type).
Variables(owner parent:nat).
Theorem start hash base gate ds jobs s slot key:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorReleaseEntry.Ready V owner s->nth_error(SourceSchedulerGlobalState.frames V(SourceSchedulerQueueActorCounterTicks.scheduler V s))parent=Some slot->
 SourceReleaseFrameLifecycle.active slot=true->nth_error(SourceSchedulerReleaseTraversal.dependencies(SourceReleaseFrameLifecycle.frame slot))(SourceSchedulerReleaseTraversal.position(SourceReleaseFrameLifecycle.frame slot))=Some key->exists out after,
 SourceSchedulerReleaseControl.Step V hash base gate ds jobs owner parent
 (SourceSchedulerReleaseControl.state V s SourceSchedulerReleaseControl.Collect)
 (SourceSchedulerReleaseControl.state V out(SourceSchedulerReleaseControl.Waiting key)) /\ nth_error(SourceSchedulerGlobalState.counts V(SourceSchedulerQueueActorCounterTicks.scheduler V out))key=Some after /\
 SourceTypedRefProtocol.threads(SourceSchedulerCounterTickProgress.reference after)owner=SourceTypedRefProtocol.WaitingModify SourceSchedulerCountCalls.decrement /\
 nth_error(SourceSchedulerGlobalState.frames V(SourceSchedulerQueueActorCounterTicks.scheduler V out))parent=Some(SourceSchedulerQueueActorReleaseEntry.next slot) /\
 SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V out)=SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s) /\ SourceSchedulerQueueActorCounterTicks.Locals V s out /\ SourceSchedulerQueueActorCounterTicks.Physical V s out /\ SourceSchedulerQueueActorCounterTicks.OtherCounts V key s out /\ SourceSchedulerQueueActorCounterTicks.receipts V out=SourceSchedulerQueueActorCounterTicks.receipts V s /\ SourceSchedulerCounterRecordFrames.Cursor V s out.
Proof.
 intros Valid Quiet Frame Active Read.
 destruct(SourceSchedulerQueueActorReleaseEntry.cell V hash base gate ds jobs s parent slot key Valid Frame Read)as[before[At Good]].
 destruct(SourceSchedulerQueueActorReleaseEntry.request owner parent before Good(Quiet key before At))as[after[Call Waiting]].
 set(frames:=ExportRoundsSet.set SourceReleaseFrameLifecycle.Slot(SourceSchedulerGlobalState.frames V(SourceSchedulerQueueActorCounterTicks.scheduler V s))parent(SourceSchedulerQueueActorReleaseEntry.next slot)).
 assert(Issue:SourceReleaseFrameLifecycle.issue parent(SourceSchedulerGlobalState.frames V(SourceSchedulerQueueActorCounterTicks.scheduler V s))=Some(frames,key))by(unfold SourceReleaseFrameLifecycle.issue;rewrite Frame,Active,Read;reflexivity).
 exists(SourceSchedulerQueueActorCounterTicks.advanced V s(Some(key,SourceTypedRefProtocol.Silent))None(SourceSchedulerGlobalSteps.released V(SourceSchedulerQueueActorCounterTicks.scheduler V s)parent key frames after)None),after.
 split;[eapply SourceSchedulerReleaseControl.invoke;[exact Issue|exact At|exact Call]|split].
 - eapply SourceSchedulerCounterArrayCalls.same;exact At.
 - split;[exact Waiting|split;[eapply SourceReleaseFramePreservation.read_same;exact Frame|split;[reflexivity|split;[intro;reflexivity|split;[split;reflexivity|]]]]].
   split;[intros other Different;apply SourceSchedulerCounterArrayCalls.other;exact Different|split;[unfold SourceSchedulerQueueActorCounterTicks.receipts;cbn;apply app_nil_r|split;reflexivity]].
Qed.
Theorem complete hash base gate ds jobs s slot key:
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorReleaseEntry.Ready V owner s->
 nth_error(SourceSchedulerGlobalState.frames V(SourceSchedulerQueueActorCounterTicks.scheduler V s))parent=Some slot->SourceReleaseFrameLifecycle.active slot=true->
 nth_error(SourceSchedulerReleaseTraversal.dependencies(SourceReleaseFrameLifecycle.frame slot))(SourceSchedulerReleaseTraversal.position(SourceReleaseFrameLifecycle.frame slot))=Some key->exists out actual,
 SourceSchedulerReleaseControl.Runs V hash base gate ds jobs owner parent
 (SourceSchedulerReleaseControl.state V s SourceSchedulerReleaseControl.Collect)
 (SourceSchedulerReleaseControl.state V out SourceSchedulerReleaseControl.Collect) /\ SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\ SourceSchedulerQueueActorReleaseEntry.Ready V owner out /\
 nth_error(SourceSchedulerGlobalState.frames V(SourceSchedulerQueueActorCounterTicks.scheduler V out))parent=Some(SourceSchedulerQueueActorReleaseEntry.next slot) /\
 SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V out)owner=(if (actual-1)=?0 then SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s)owner++[key]else SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s)owner) /\
 SourceSchedulerQueueActorCounterTicks.Locals V s out /\ SourceSchedulerQueueActorCounterTicks.Physical V s out /\ (exists index,SourceSchedulerQueueActorCounterTicks.receipts V out=SourceSchedulerQueueActorCounterTicks.receipts V s++[(key,(index,(actual-1)=?0))]) /\ SourceSchedulerCounterRecordFrames.Cursor V s out.
Proof.
 intros Before Available Frame Active Read.
 pose proof(proj1 Before)as Valid;pose proof(proj1(proj2 Before))as Quiet.
 destruct(start hash base gate ds jobs s slot key Valid Available Frame Active Read)
 as[mid[cell[First[At[Waiting[FrameMid[Buffers1[Locals1[Physical1[Others1[Receipts1 Cursor1]]]]]]]]]]].
 assert(FirstRun:SourceSchedulerReleaseControl.Runs V hash base gate ds jobs owner parent
 (SourceSchedulerReleaseControl.state V s SourceSchedulerReleaseControl.Collect)
 (SourceSchedulerReleaseControl.state V mid(SourceSchedulerReleaseControl.Waiting key)))by(eapply SourceSchedulerReleaseControl.more;[exact First|constructor]).
 pose proof(SourceSchedulerReleaseControl.actual V hash base gate ds jobs owner parent _ _ FirstRun)as Actual.
 pose proof(SourceSchedulerQueueActorAmbientExecution.history V hash base gate ds jobs s mid(SourceSchedulerRecordTrace.ambient_actual V hash base gate ds jobs s mid Actual)Before)as Middle.
 destruct(SourceSchedulerReleaseControlReply.pending V owner parent hash base gate ds jobs mid key cell Middle At Waiting)
 as[out[actual[Run[After[Ready[Frames2[Buffers2[Locals2[Physical2[Others2[[final[FinalAt Returned]][[index Receipts2] Cursor2]]]]]]]]]]]].
 exists out,actual;split;[eapply SourceSchedulerReleaseControl.more;[exact First|exact Run]|split;[exact After|split;[exact Ready|split]]].
 - intros target value There;destruct(Nat.eq_dec target key)as[Equal|Different].
   + subst target;assert(Equal:value=final)by congruence;subst value;right;eexists;exact Returned.
   + apply Available with(key:=target);rewrite<-(Others1 target Different),<-(Others2 target Different);exact There.
 - split.
   + unfold SourceSchedulerQueueActorCounterTicks.Frames in Frames2;rewrite Frames2;exact FrameMid.
   + split;[rewrite Buffers2,Buffers1;reflexivity|split].
     * intro actor;rewrite Locals2;apply Locals1.
     * split.
       -- destruct Physical1 as[Raw1 Tx1];destruct Physical2 as[Raw2 Tx2];split;[rewrite Raw2;exact Raw1|rewrite Tx2;exact Tx1].
       -- split;[exists index;rewrite Receipts2,Receipts1;reflexivity|].
          destruct Cursor1 as[Cursor1 Records1];destruct Cursor2 as[Cursor2 Records2];split;[rewrite Cursor2;exact Cursor1|rewrite Records2;exact Records1].
Qed.
End Payload.
End SourceSchedulerReleaseControlIteration.
Print Assumptions SourceSchedulerReleaseControlIteration.complete.
