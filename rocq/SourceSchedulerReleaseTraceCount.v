(** Strengthens the checked release path with record preservation at every
    actual intermediate step, for the pending-caller execution bridge. *)
(** A pending source decCount completes and its actual boolean reply
    is routed into the release caller's buffer. All counter validity is
    derived from initialized scheduler history; no value/reply oracle is
    assumed. Other queue actors keep their private continuations. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceTypedRefProtocol SourceSchedulerCounterCells SourceSchedulerCounterTickProgress
 SourceSchedulerQueueActorCounterTicks SourceSchedulerReachableCounter SourceSchedulerGlobalState
 SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution SourceSchedulerQueueActorPaths
 SourceSchedulerRawDeferredState SourceSchedulerRoutedState SourceSchedulerCountCalls.
Import ListNotations.
From ConLeche Require Import SourceSchedulerCounterRecordFrames SourceSchedulerReleaseRecordReply.
From ConLeche Require Import SourceSchedulerRecordTrace SourceSchedulerCounterRecordTrace.
Unset Implicit Arguments.
Module SourceSchedulerReleaseTraceCount.
Section Payload.
Context(V:Type).
Theorem pending hash base gate ds jobs s key cell who:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->
 nth_error(SourceSchedulerGlobalState.counts V(SourceSchedulerQueueActorCounterTicks.scheduler V s))key=Some cell->
 SourceTypedRefProtocol.threads(SourceSchedulerCounterTickProgress.reference cell)who=SourceTypedRefProtocol.WaitingModify SourceSchedulerCountCalls.decrement->exists out actual,
 SourceSchedulerRecordTrace.Primitive V hash base gate ds jobs s out /\ SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\
 SourceSchedulerQueueActorCounterTicks.Frames V s out /\
 SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V out)who=(if (actual-1)=?0 then SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s)who++[key]else SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s)who) /\
 SourceSchedulerQueueActorCounterTicks.Locals V s out /\ SourceSchedulerQueueActorCounterTicks.Physical V s out /\ SourceSchedulerQueueActorCounterTicks.OtherCounts V key s out /\
 (exists final,nth_error(SourceSchedulerGlobalState.counts V(SourceSchedulerQueueActorCounterTicks.scheduler V out))key=Some final /\ SourceTypedRefProtocol.threads(SourceSchedulerCounterTickProgress.reference final)who=SourceTypedRefProtocol.Returned(inr(actual-1))) /\
 (exists index,SourceSchedulerQueueActorCounterTicks.receipts V out=SourceSchedulerQueueActorCounterTicks.receipts V s++[(key,(index,(actual-1)=?0))]) /\ SourceSchedulerCounterRecordFrames.Cursor V s out.
Proof.
 intros Valid Quiet At Waiting.
 pose proof(proj1(proj1(SourceSchedulerQueueActorState.shared_valid V hash base gate ds jobs s Valid)))as History.
 destruct(SourceSchedulerReachableCounter.good V hash base gate ds jobs _ _ _ key cell History At)as[CellValid[value Good]].
 destruct(SourceSchedulerCounterTickProgress.pending cell who value CellValid Good Waiting)as[prefix[actual[index[final[[returned[Ticks Delivered]][Bound[FinalValid Reply]]]]]]].
 destruct(SourceSchedulerCounterRecordTrace.ticks V hash base gate ds jobs cell _ returned Ticks s key At)as[mid[Run[MidAt[Frames1[Buffers1[Locals1[Physical1[Others1[Receipts1 Cursor1]]]]]]]]].
 change(SourceSchedulerQueueActorCounterTicks.Frames V s mid)in Frames1.
 change(SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V mid)=SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s))in Buffers1.
 change(SourceSchedulerQueueActorCounterTicks.OtherCounts V key s mid)in Others1.
 change(SourceSchedulerQueueActorCounterTicks.receipts V mid=SourceSchedulerQueueActorCounterTicks.receipts V s)in Receipts1.
 destruct(SourceSchedulerReleaseRecordReply.receive V hash base gate ds jobs mid key returned who final index((actual-1)=?0)MidAt Delivered)
 as[out[Last[LastAt[Frames2[Buffers2[Locals2[Physical2[Others2[Receipts2 Cursor2]]]]]]]]].
 assert(Execution:SourceSchedulerRecordTrace.Primitive V hash base gate ds jobs s out).
 { eapply SourceSchedulerRecordTrace.primitive_append;[exact Run|eapply SourceSchedulerRecordTrace.primitive_more;[exact Last|exact(proj2 Cursor2)|constructor]]. }
 destruct(SourceSchedulerQueueActorExecution.history V hash base gate ds jobs s out(SourceSchedulerRecordTrace.primitive_actual V hash base gate ds jobs s out Execution)Valid Quiet)as[After[Ready Raw]].
 exists out,actual;split;[exact Execution|split;[exact After|split;[exact Ready|split]]].
 - unfold SourceSchedulerQueueActorCounterTicks.Frames in *;rewrite Frames2;exact Frames1.
 - split;[rewrite Buffers2,Buffers1;reflexivity|split].
   + intro actor;rewrite Locals2;apply Locals1.
   + split.
     * destruct Physical1 as[Raw1 Tx1];destruct Physical2 as[Raw2 Tx2];split;[rewrite Raw2;exact Raw1|rewrite Tx2;exact Tx1].
     * split;[intros other Different;rewrite Others2 by exact Different;apply Others1;exact Different|split].
       -- exists final;split;assumption.
       -- split;[exists index;rewrite Receipts2,Receipts1;reflexivity|].
          destruct Cursor1 as[Cursor1 Records1];destruct Cursor2 as[Cursor2 Records2];split;[rewrite Cursor2;exact Cursor1|rewrite Records2;exact Records1].
Qed.
End Payload.
End SourceSchedulerReleaseTraceCount.
Print Assumptions SourceSchedulerReleaseTraceCount.pending.
