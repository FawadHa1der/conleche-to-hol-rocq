(** A real decCount reply resumes the exact release loop.  The boolean
    comes from the reference protocol and is routed once into the caller's
    buffer; it is never supplied as a completion certificate. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerReleaseControl SourceSchedulerReleaseControlCounter
 SourceSchedulerCounterRecordFrames SourceSchedulerQueueActorCounterTicks SourceSchedulerCounterTickProgress
 SourceSchedulerCounterCells SourceSchedulerCounterArrayCalls SourceSchedulerReachableCounter
 SourceSchedulerQueueActorState SourceSchedulerQueueActorAmbientExecution SourceSchedulerRecordTrace
 SourceSchedulerGlobalState SourceSchedulerGlobalSteps SourceSchedulerRoutedState SourceSchedulerQueueActorRouting
 SourceSchedulerRawDeferredInterleave SourceSchedulerRawDeferredState SourceSchedulerReadyBuffers
 SourceSchedulerCountCalls SourceTypedRefProtocol.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerReleaseControlReply.
Section Payload.
Context(V:Type).
Variables(owner parent:nat).
Theorem append hash base gate ds jobs before mid after:
 SourceSchedulerReleaseControl.Runs V hash base gate ds jobs owner parent before mid->
 SourceSchedulerReleaseControl.Runs V hash base gate ds jobs owner parent mid after->
 SourceSchedulerReleaseControl.Runs V hash base gate ds jobs owner parent before after.
Proof.
 intro Run;induction Run;intro Tail;[exact Tail|eapply SourceSchedulerReleaseControl.more;[exact H|apply IHRun;exact Tail]].
Qed.
Theorem receive hash base gate ds jobs s key cell after index ready:
 nth_error(SourceSchedulerGlobalState.counts V(SourceSchedulerQueueActorCounterTicks.scheduler V s))key=Some cell->SourceSchedulerCounterCells.deliver owner cell=Some(after,(index,ready))->exists out,
 SourceSchedulerReleaseControl.Step V hash base gate ds jobs owner parent
 (SourceSchedulerReleaseControl.state V s(SourceSchedulerReleaseControl.Waiting key))
 (SourceSchedulerReleaseControl.state V out SourceSchedulerReleaseControl.Collect) /\ nth_error(SourceSchedulerGlobalState.counts V(SourceSchedulerQueueActorCounterTicks.scheduler V out))key=Some after /\
 SourceSchedulerQueueActorCounterTicks.Frames V s out /\ SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V out)owner=(if ready then SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s)owner++[key]else SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s)owner) /\ SourceSchedulerQueueActorCounterTicks.Locals V s out /\ SourceSchedulerQueueActorCounterTicks.Physical V s out /\ SourceSchedulerQueueActorCounterTicks.OtherCounts V key s out /\ SourceSchedulerQueueActorCounterTicks.receipts V out=SourceSchedulerQueueActorCounterTicks.receipts V s++[(key,(index,ready))] /\ SourceSchedulerCounterRecordFrames.Cursor V s out.
Proof.
 intros At Call;exists(SourceSchedulerQueueActorCounterTicks.advanced V s None(Some(key,(index,ready)))(SourceSchedulerGlobalSteps.replaced V(SourceSchedulerQueueActorCounterTicks.scheduler V s)key after)(Some owner)).
 split;[eapply SourceSchedulerReleaseControl.receive;[exact At|exact Call]|split].
 - cbn[SourceSchedulerQueueActorCounterTicks.advanced SourceSchedulerQueueActorCounterTicks.scheduler SourceSchedulerQueueActorCounterTicks.routing SourceSchedulerQueueActorRouting.replace SourceSchedulerRawDeferredInterleave.route SourceSchedulerQueueActorState.shared SourceSchedulerRoutedState.advance SourceSchedulerRawDeferredState.routing SourceSchedulerRoutedState.scheduler SourceSchedulerGlobalSteps.replaced SourceSchedulerGlobalState.counts];eapply SourceSchedulerCounterArrayCalls.same;exact At.
 - split;[reflexivity|split;[destruct ready;[apply SourceSchedulerReadyBuffers.same|reflexivity]|split;[intro;reflexivity|split;[split;reflexivity|]]]].
   split;[intros other Different;apply SourceSchedulerCounterArrayCalls.other;exact Different|split;[reflexivity|split;reflexivity]].
Qed.
Theorem pending hash base gate ds jobs s key cell:
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs s->
 nth_error(SourceSchedulerGlobalState.counts V(SourceSchedulerQueueActorCounterTicks.scheduler V s))key=Some cell->
 SourceTypedRefProtocol.threads(SourceSchedulerCounterTickProgress.reference cell)owner=SourceTypedRefProtocol.WaitingModify SourceSchedulerCountCalls.decrement->exists out actual,
 SourceSchedulerReleaseControl.Runs V hash base gate ds jobs owner parent
 (SourceSchedulerReleaseControl.state V s(SourceSchedulerReleaseControl.Waiting key))
 (SourceSchedulerReleaseControl.state V out SourceSchedulerReleaseControl.Collect) /\ SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\
 SourceSchedulerQueueActorCounterTicks.Frames V s out /\
 SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V out)owner=(if (actual-1)=?0 then SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s)owner++[key]else SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s)owner) /\
 SourceSchedulerQueueActorCounterTicks.Locals V s out /\ SourceSchedulerQueueActorCounterTicks.Physical V s out /\ SourceSchedulerQueueActorCounterTicks.OtherCounts V key s out /\
 (exists final,nth_error(SourceSchedulerGlobalState.counts V(SourceSchedulerQueueActorCounterTicks.scheduler V out))key=Some final /\ SourceTypedRefProtocol.threads(SourceSchedulerCounterTickProgress.reference final)owner=SourceTypedRefProtocol.Returned(inr(actual-1))) /\
 (exists index,SourceSchedulerQueueActorCounterTicks.receipts V out=SourceSchedulerQueueActorCounterTicks.receipts V s++[(key,(index,(actual-1)=?0))]) /\ SourceSchedulerCounterRecordFrames.Cursor V s out.
Proof.
 intros Before At Waiting.
 pose proof(proj1 Before)as Valid;pose proof(proj1(proj2 Before))as Quiet.
 pose proof(proj1(proj1(SourceSchedulerQueueActorState.shared_valid V hash base gate ds jobs s Valid)))as History.
 destruct(SourceSchedulerReachableCounter.good V hash base gate ds jobs _ _ _ key cell History At)as[CellValid[value Good]].
 destruct(SourceSchedulerCounterTickProgress.pending cell owner value CellValid Good Waiting)as[prefix[actual[index[final[[returned[Ticks Delivered]][Bound[FinalValid Reply]]]]]]].
 destruct(SourceSchedulerReleaseControlCounter.ticks V owner parent hash base gate ds jobs cell _ returned Ticks s key At)as[mid[Run[MidAt[Frames1[Buffers1[Locals1[Physical1[Others1[Receipts1 Cursor1]]]]]]]]].
 change(SourceSchedulerQueueActorCounterTicks.Frames V s mid)in Frames1.
 change(SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V mid)=SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s))in Buffers1.
 change(SourceSchedulerQueueActorCounterTicks.OtherCounts V key s mid)in Others1.
 change(SourceSchedulerQueueActorCounterTicks.receipts V mid=SourceSchedulerQueueActorCounterTicks.receipts V s)in Receipts1.
 destruct(receive hash base gate ds jobs mid key returned final index((actual-1)=?0)MidAt Delivered)
 as[out[Last[LastAt[Frames2[Buffers2[Locals2[Physical2[Others2[Receipts2 Cursor2]]]]]]]]].
 assert(Execution:SourceSchedulerReleaseControl.Runs V hash base gate ds jobs owner parent
 (SourceSchedulerReleaseControl.state V s(SourceSchedulerReleaseControl.Waiting key))
 (SourceSchedulerReleaseControl.state V out SourceSchedulerReleaseControl.Collect)).
 { eapply append;[exact Run|eapply SourceSchedulerReleaseControl.more;[exact Last|constructor]]. }
 pose proof(SourceSchedulerReleaseControl.actual V hash base gate ds jobs owner parent _ _ Execution)as Actual.
 destruct(SourceSchedulerQueueActorAmbientExecution.history V hash base gate ds jobs s out(SourceSchedulerRecordTrace.ambient_actual V hash base gate ds jobs s out Actual)Before)as[After[Ready Rest]].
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
End SourceSchedulerReleaseControlReply.
Print Assumptions SourceSchedulerReleaseControlReply.pending.
