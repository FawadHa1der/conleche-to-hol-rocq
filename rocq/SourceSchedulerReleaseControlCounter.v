(** Actual pending dependency-counter ticks retain their literal release
    continuation, together with the existing shared-state frames. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerCounterRecordFrames SourceSchedulerReleaseControl
 SourceSchedulerCounterTickProgress SourceSchedulerCounterCells SourceSchedulerCounterArrayCalls
 SourceSchedulerGlobalState SourceSchedulerGlobalSteps SourceSchedulerRoutedState
 SourceSchedulerQueueActorRouting SourceSchedulerRawDeferredInterleave SourceSchedulerRawDeferredState
 SourceSchedulerQueueActorState.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerReleaseControlCounter.
Section Payload.
Context(V:Type).
Variables(owner parent:nat).
Local Notation scheduler := (SourceSchedulerCounterRecordFrames.scheduler V).
Local Notation routing := (SourceSchedulerCounterRecordFrames.routing V).
Local Notation advanced := (SourceSchedulerCounterRecordFrames.advanced V).
Local Notation receipts := (SourceSchedulerCounterRecordFrames.receipts V).
Local Notation Frames := (SourceSchedulerCounterRecordFrames.Frames V).
Local Notation Locals := (SourceSchedulerCounterRecordFrames.Locals V).
Local Notation Physical := (SourceSchedulerCounterRecordFrames.Physical V).
Local Notation OtherCounts := (SourceSchedulerCounterRecordFrames.OtherCounts V).
Local Notation Cursor := (SourceSchedulerCounterRecordFrames.Cursor V).
Theorem tick hash base gate ds jobs s key cell who after event:
 nth_error(SourceSchedulerGlobalState.counts V(scheduler s))key=Some cell->SourceSchedulerCounterCells.advance who cell=Some(after,event)->exists out,
 SourceSchedulerReleaseControl.Step V hash base gate ds jobs owner parent
 (SourceSchedulerReleaseControl.state V s(SourceSchedulerReleaseControl.Waiting key))
 (SourceSchedulerReleaseControl.state V out(SourceSchedulerReleaseControl.Waiting key)) /\ nth_error(SourceSchedulerGlobalState.counts V(scheduler out))key=Some after /\
 Frames s out /\ SourceSchedulerRoutedState.buffers V(routing out)=SourceSchedulerRoutedState.buffers V(routing s) /\ Locals s out /\ Physical s out /\ OtherCounts key s out /\ receipts out=receipts s /\ Cursor s out.
Proof.
 intros At Call;exists(advanced s(Some(key,event))None(SourceSchedulerGlobalSteps.replaced V(scheduler s)key after)None).
 split;[eapply SourceSchedulerReleaseControl.tick;[exact At|exact Call]|split].
 - cbn[SourceSchedulerCounterRecordFrames.advanced SourceSchedulerCounterRecordFrames.scheduler SourceSchedulerCounterRecordFrames.routing SourceSchedulerQueueActorRouting.replace SourceSchedulerRawDeferredInterleave.route SourceSchedulerQueueActorState.shared SourceSchedulerRoutedState.advance SourceSchedulerRawDeferredState.routing SourceSchedulerRoutedState.scheduler SourceSchedulerGlobalSteps.replaced SourceSchedulerGlobalState.counts];eapply SourceSchedulerCounterArrayCalls.same;exact At.
 - split;[reflexivity|split;[reflexivity|split;[intro;reflexivity|split;[split;reflexivity|]]]].
   split;[intros other Different;apply SourceSchedulerCounterArrayCalls.other;exact Different|split;[unfold SourceSchedulerCounterRecordFrames.receipts;cbn;apply app_nil_r|split;reflexivity]].
Qed.
Theorem ticks hash base gate ds jobs cell events final:SourceSchedulerCounterTickProgress.Runs cell events final->forall s key,
 nth_error(SourceSchedulerGlobalState.counts V(scheduler s))key=Some cell->exists out,
 SourceSchedulerReleaseControl.Runs V hash base gate ds jobs owner parent
 (SourceSchedulerReleaseControl.state V s(SourceSchedulerReleaseControl.Waiting key))
 (SourceSchedulerReleaseControl.state V out(SourceSchedulerReleaseControl.Waiting key)) /\ nth_error(SourceSchedulerGlobalState.counts V(scheduler out))key=Some final /\
 Frames s out /\ SourceSchedulerRoutedState.buffers V(routing out)=SourceSchedulerRoutedState.buffers V(routing s) /\ Locals s out /\ Physical s out /\ OtherCounts key s out /\ receipts out=receipts s /\ Cursor s out.
Proof.
 intro Run;induction Run as[cell|cell who event mid events final First Rest IH];intros s key At.
 - exists s;split;[apply SourceSchedulerReleaseControl.done|].
   split;[exact At|].
   split;[unfold SourceSchedulerCounterRecordFrames.Frames;reflexivity|].
   split;[reflexivity|].
   split;[intro;reflexivity|].
   split;[split;reflexivity|split;[intros other Different;reflexivity|split;[reflexivity|split;reflexivity]]].
 - destruct(tick hash base gate ds jobs s key cell who mid event At First)as[next[One[Mid[Frame1[Buffers1[Locals1[Physical1[Others1[Receipts1 Cursor1]]]]]]]]].
   destruct(IH next key Mid)as[out[Tail[Last[Frame2[Buffers2[Locals2[Physical2[Others2[Receipts2 Cursor2]]]]]]]]].
   exists out;split;[eapply SourceSchedulerReleaseControl.more;[exact One|exact Tail]|split;[exact Last|split]].
   + unfold SourceSchedulerCounterRecordFrames.Frames in *;rewrite Frame2;exact Frame1.
   + split;[rewrite Buffers2;exact Buffers1|split;[intro actor;rewrite Locals2;apply Locals1|split]].
     * destruct Physical1 as[Raw1 Tx1];destruct Physical2 as[Raw2 Tx2];split;[rewrite Raw2;exact Raw1|rewrite Tx2;exact Tx1].
     * split;[intros other Different;rewrite Others2 by exact Different;apply Others1;exact Different|split;[rewrite Receipts2;exact Receipts1|destruct Cursor1 as[Cursor1 Records1];destruct Cursor2 as[Cursor2 Records2];split;[rewrite Cursor2;exact Cursor1|rewrite Records2;exact Records1]]].
Qed.
End Payload.
End SourceSchedulerReleaseControlCounter.
Print Assumptions SourceSchedulerReleaseControlCounter.ticks.
