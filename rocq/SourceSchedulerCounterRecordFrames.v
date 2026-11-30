(** Actual dependency-counter tick paths preserve the complete shared
    cursor, including every worker-local block. This stronger frame is
    needed when returning nextReady's updated local bounds and record availability. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceTypedRefProtocol SourceSchedulerCounterCells SourceSchedulerCounterArrayCalls
 SourceSchedulerCounterTickProgress SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution
 SourceSchedulerQueueActorRouting SourceSchedulerQueueActorPaths SourceSchedulerRawDeferredState
 SourceSchedulerRawDeferredInterleave SourceSchedulerRoutedState SourceSchedulerGlobalState
 SourceSchedulerGlobalSteps SourceDependencyGraph SourceSchedulerReadyBuffers.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerCounterRecordFrames.
Section Payload.
Context(V:Type).
Definition routing s:=SourceSchedulerRawDeferredState.routing V(SourceSchedulerQueueActorState.shared V s).
Definition scheduler s:=SourceSchedulerRoutedState.scheduler V(routing s).
Definition receipts s:=SourceSchedulerRoutedState.receipts V(routing s).
Definition advanced s event receipt global destination:=SourceSchedulerQueueActorRouting.replace V s
 (SourceSchedulerRawDeferredInterleave.route V(SourceSchedulerQueueActorState.shared V s)(SourceSchedulerRoutedState.advance V(routing s)event receipt global destination)).
Definition Cursor s out:=SourceSchedulerGlobalState.cursor V(scheduler out)=SourceSchedulerGlobalState.cursor V(scheduler s) /\ SourceSchedulerGlobalState.records V(scheduler out)=SourceSchedulerGlobalState.records V(scheduler s).
Definition Frames s out:=SourceSchedulerGlobalState.frames V(scheduler out)=SourceSchedulerGlobalState.frames V(scheduler s).
Definition Locals s out:=forall who,SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.actors V s who.
Definition Physical s out:=SourceSchedulerRawDeferredState.raw V(SourceSchedulerQueueActorState.shared V out)=SourceSchedulerRawDeferredState.raw V(SourceSchedulerQueueActorState.shared V s) /\ SourceSchedulerRawDeferredState.transaction V(SourceSchedulerQueueActorState.shared V out)=SourceSchedulerRawDeferredState.transaction V(SourceSchedulerQueueActorState.shared V s).
Definition OtherCounts key s out:=forall other,other<>key->nth_error(SourceSchedulerGlobalState.counts V(scheduler out))other=nth_error(SourceSchedulerGlobalState.counts V(scheduler s))other.
Theorem tick hash base gate ds jobs s key cell who after event:
 nth_error(SourceSchedulerGlobalState.counts V(scheduler s))key=Some cell->SourceSchedulerCounterCells.advance who cell=Some(after,event)->exists out,
 SourceSchedulerQueueActorExecution.Step V hash base gate ds jobs s out /\ nth_error(SourceSchedulerGlobalState.counts V(scheduler out))key=Some after /\
 Frames s out /\ SourceSchedulerRoutedState.buffers V(routing out)=SourceSchedulerRoutedState.buffers V(routing s) /\ Locals s out /\ Physical s out /\ OtherCounts key s out /\ receipts out=receipts s /\ Cursor s out.
Proof.
 intros At Call;exists(advanced s(Some(key,event))None(SourceSchedulerGlobalSteps.replaced V(scheduler s)key after)None).
 split;[apply SourceSchedulerQueueActorExecution.routing;apply SourceSchedulerQueueActorRouting.scheduler;eapply SourceSchedulerGlobalSteps.count_tick;[exact At|exact Call]|split].
 - cbn[advanced scheduler routing SourceSchedulerQueueActorRouting.replace SourceSchedulerRawDeferredInterleave.route SourceSchedulerQueueActorState.shared SourceSchedulerRoutedState.advance SourceSchedulerRawDeferredState.routing SourceSchedulerRoutedState.scheduler SourceSchedulerGlobalSteps.replaced SourceSchedulerGlobalState.counts];eapply SourceSchedulerCounterArrayCalls.same;exact At.
 - split;[reflexivity|split;[reflexivity|split;[intro;reflexivity|split;[split;reflexivity|]]]].
   split;[intros other Different;apply SourceSchedulerCounterArrayCalls.other;exact Different|split;[unfold receipts;cbn;apply app_nil_r|split;reflexivity]].
Qed.
Theorem ticks hash base gate ds jobs cell events final:SourceSchedulerCounterTickProgress.Runs cell events final->forall s key,
 nth_error(SourceSchedulerGlobalState.counts V(scheduler s))key=Some cell->exists out,
 SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs s out /\ nth_error(SourceSchedulerGlobalState.counts V(scheduler out))key=Some final /\
 Frames s out /\ SourceSchedulerRoutedState.buffers V(routing out)=SourceSchedulerRoutedState.buffers V(routing s) /\ Locals s out /\ Physical s out /\ OtherCounts key s out /\ receipts out=receipts s /\ Cursor s out.
Proof.
 intro Run;induction Run as[cell|cell who event mid events final First Rest IH];intros s key At.
 - exists s;split;[apply SourceSchedulerQueueActorExecution.done|].
   split;[exact At|].
   split;[unfold Frames;reflexivity|].
   split;[reflexivity|].
   split;[intro;reflexivity|].
   split;[split;reflexivity|split;[intros other Different;reflexivity|split;[reflexivity|split;reflexivity]]].
 - destruct(tick hash base gate ds jobs s key cell who mid event At First)as[next[One[Mid[Frame1[Buffers1[Locals1[Physical1[Others1[Receipts1 Cursor1]]]]]]]]].
   destruct(IH next key Mid)as[out[Tail[Last[Frame2[Buffers2[Locals2[Physical2[Others2[Receipts2 Cursor2]]]]]]]]].
   exists out;split;[eapply SourceSchedulerQueueActorExecution.more;[exact One|exact Tail]|split;[exact Last|split]].
   + unfold Frames in *;rewrite Frame2;exact Frame1.
   + split;[rewrite Buffers2;exact Buffers1|split;[intro actor;rewrite Locals2;apply Locals1|split]].
     * destruct Physical1 as[Raw1 Tx1];destruct Physical2 as[Raw2 Tx2];split;[rewrite Raw2;exact Raw1|rewrite Tx2;exact Tx1].
     * split;[intros other Different;rewrite Others2 by exact Different;apply Others1;exact Different|split;[rewrite Receipts2;exact Receipts1|destruct Cursor1 as[Cursor1 Records1];destruct Cursor2 as[Cursor2 Records2];split;[rewrite Cursor2;exact Cursor1|rewrite Records2;exact Records1]]].
Qed.
End Payload.
End SourceSchedulerCounterRecordFrames.
Print Assumptions SourceSchedulerCounterRecordFrames.ticks.
