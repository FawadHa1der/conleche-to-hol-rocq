(** Actual counter ticks preserve records at each intermediate step,
    strengthening the earlier endpoint frame to the trace needed by the
    caller machine. No final-state frame is used to guess intermediate effects. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerCounterRecordFrames SourceSchedulerRecordTrace
 SourceSchedulerCounterTickProgress SourceSchedulerQueueActorExecution SourceSchedulerGlobalState SourceSchedulerRoutedState.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerCounterRecordTrace.
Section Payload.
Context(V:Type).
Local Notation scheduler := (SourceSchedulerCounterRecordFrames.scheduler V).
Local Notation routing := (SourceSchedulerCounterRecordFrames.routing V).
Local Notation receipts := (SourceSchedulerCounterRecordFrames.receipts V).
Local Notation Frames := (SourceSchedulerCounterRecordFrames.Frames V).
Local Notation Locals := (SourceSchedulerCounterRecordFrames.Locals V).
Local Notation Physical := (SourceSchedulerCounterRecordFrames.Physical V).
Local Notation OtherCounts := (SourceSchedulerCounterRecordFrames.OtherCounts V).
Local Notation Cursor := (SourceSchedulerCounterRecordFrames.Cursor V).
Theorem ticks hash base gate ds jobs cell events final:SourceSchedulerCounterTickProgress.Runs cell events final->forall s key,
 nth_error(SourceSchedulerGlobalState.counts V(scheduler s))key=Some cell->exists out,
 SourceSchedulerRecordTrace.Primitive V hash base gate ds jobs s out /\ nth_error(SourceSchedulerGlobalState.counts V(scheduler out))key=Some final /\
 Frames s out /\ SourceSchedulerRoutedState.buffers V(routing out)=SourceSchedulerRoutedState.buffers V(routing s) /\ Locals s out /\ Physical s out /\ OtherCounts key s out /\ receipts out=receipts s /\ Cursor s out.
Proof.
 intro Run;induction Run as[cell|cell who event mid events final First Rest IH];intros s key At.
 - exists s;split;[apply SourceSchedulerRecordTrace.primitive_done|].
   split;[exact At|].
   split;[unfold Frames;reflexivity|].
   split;[reflexivity|].
   split;[intro;reflexivity|].
   split;[split;reflexivity|split;[intros other Different;reflexivity|split;[reflexivity|split;reflexivity]]].
 - destruct(SourceSchedulerCounterRecordFrames.tick V hash base gate ds jobs s key cell who mid event At First)as[next[One[Mid[Frame1[Buffers1[Locals1[Physical1[Others1[Receipts1 Cursor1]]]]]]]]].
   destruct(IH next key Mid)as[out[Tail[Last[Frame2[Buffers2[Locals2[Physical2[Others2[Receipts2 Cursor2]]]]]]]]].
   exists out;split;[eapply SourceSchedulerRecordTrace.primitive_more;[exact One|exact(proj2 Cursor1)|exact Tail]|split;[exact Last|split]].
   + unfold Frames in *;rewrite Frame2;exact Frame1.
   + split;[rewrite Buffers2;exact Buffers1|split;[intro actor;rewrite Locals2;apply Locals1|split]].
     * destruct Physical1 as[Raw1 Tx1];destruct Physical2 as[Raw2 Tx2];split;[rewrite Raw2;exact Raw1|rewrite Tx2;exact Tx1].
     * split;[intros other Different;rewrite Others2 by exact Different;apply Others1;exact Different|split;[rewrite Receipts2;exact Receipts1|destruct Cursor1 as[Cursor1 Records1];destruct Cursor2 as[Cursor2 Records2];split;[rewrite Cursor2;exact Cursor1|rewrite Records2;exact Records1]]].
Qed.
End Payload.
End SourceSchedulerCounterRecordTrace.
