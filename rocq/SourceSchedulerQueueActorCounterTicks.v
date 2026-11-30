(** Dependency counter ticks and deliveries execute in the same shared
    scheduler as all queue callers. Their concrete routing preserves the
    release frames and every private queue continuation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceTypedRefProtocol SourceSchedulerCounterCells SourceSchedulerCounterArrayCalls
 SourceSchedulerCounterTickProgress SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution
 SourceSchedulerQueueActorRouting SourceSchedulerQueueActorPaths SourceSchedulerRawDeferredState
 SourceSchedulerRawDeferredInterleave SourceSchedulerRoutedState SourceSchedulerGlobalState
 SourceSchedulerGlobalSteps SourceDependencyGraph SourceSchedulerReadyBuffers.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorCounterTicks.
Section Payload.
Context(V:Type).
Definition routing s:=SourceSchedulerRawDeferredState.routing V(SourceSchedulerQueueActorState.shared V s).
Definition scheduler s:=SourceSchedulerRoutedState.scheduler V(routing s).
Definition receipts s:=SourceSchedulerRoutedState.receipts V(routing s).
Definition advanced s event receipt global destination:=SourceSchedulerQueueActorRouting.replace V s
 (SourceSchedulerRawDeferredInterleave.route V(SourceSchedulerQueueActorState.shared V s)(SourceSchedulerRoutedState.advance V(routing s)event receipt global destination)).
Definition Frames s out:=SourceSchedulerGlobalState.frames V(scheduler out)=SourceSchedulerGlobalState.frames V(scheduler s).
Definition Locals s out:=forall who,SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.actors V s who.
Definition Physical s out:=SourceSchedulerRawDeferredState.raw V(SourceSchedulerQueueActorState.shared V out)=SourceSchedulerRawDeferredState.raw V(SourceSchedulerQueueActorState.shared V s) /\ SourceSchedulerRawDeferredState.transaction V(SourceSchedulerQueueActorState.shared V out)=SourceSchedulerRawDeferredState.transaction V(SourceSchedulerQueueActorState.shared V s).
Definition OtherCounts key s out:=forall other,other<>key->nth_error(SourceSchedulerGlobalState.counts V(scheduler out))other=nth_error(SourceSchedulerGlobalState.counts V(scheduler s))other.
Theorem tick hash base gate ds jobs s key cell who after event:
 nth_error(SourceSchedulerGlobalState.counts V(scheduler s))key=Some cell->SourceSchedulerCounterCells.advance who cell=Some(after,event)->exists out,
 SourceSchedulerQueueActorExecution.Step V hash base gate ds jobs s out /\ nth_error(SourceSchedulerGlobalState.counts V(scheduler out))key=Some after /\
 Frames s out /\ SourceSchedulerRoutedState.buffers V(routing out)=SourceSchedulerRoutedState.buffers V(routing s) /\ Locals s out /\ Physical s out /\ OtherCounts key s out /\ receipts out=receipts s.
Proof.
 intros At Call;exists(advanced s(Some(key,event))None(SourceSchedulerGlobalSteps.replaced V(scheduler s)key after)None).
 split;[apply SourceSchedulerQueueActorExecution.routing;apply SourceSchedulerQueueActorRouting.scheduler;eapply SourceSchedulerGlobalSteps.count_tick;[exact At|exact Call]|split].
 - cbn[advanced scheduler routing SourceSchedulerQueueActorRouting.replace SourceSchedulerRawDeferredInterleave.route SourceSchedulerQueueActorState.shared SourceSchedulerRoutedState.advance SourceSchedulerRawDeferredState.routing SourceSchedulerRoutedState.scheduler SourceSchedulerGlobalSteps.replaced SourceSchedulerGlobalState.counts];eapply SourceSchedulerCounterArrayCalls.same;exact At.
 - split;[reflexivity|split;[reflexivity|split;[intro;reflexivity|split;[split;reflexivity|]]]].
   split;[intros other Different;apply SourceSchedulerCounterArrayCalls.other;exact Different|unfold receipts;cbn;apply app_nil_r].
Qed.
Theorem ticks hash base gate ds jobs cell events final:SourceSchedulerCounterTickProgress.Runs cell events final->forall s key,
 nth_error(SourceSchedulerGlobalState.counts V(scheduler s))key=Some cell->exists out,
 SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs s out /\ nth_error(SourceSchedulerGlobalState.counts V(scheduler out))key=Some final /\
 Frames s out /\ SourceSchedulerRoutedState.buffers V(routing out)=SourceSchedulerRoutedState.buffers V(routing s) /\ Locals s out /\ Physical s out /\ OtherCounts key s out /\ receipts out=receipts s.
Proof.
 intro Run;induction Run as[cell|cell who event mid events final First Rest IH];intros s key At.
 - exists s;split;[apply SourceSchedulerQueueActorExecution.done|].
   split;[exact At|].
   split;[unfold Frames;reflexivity|].
   split;[reflexivity|].
   split;[intro;reflexivity|].
   split;[split;reflexivity|split;[intros other Different;reflexivity|reflexivity]].
 - destruct(tick hash base gate ds jobs s key cell who mid event At First)as[next[One[Mid[Frame1[Buffers1[Locals1[Physical1[Others1 Receipts1]]]]]]]].
   destruct(IH next key Mid)as[out[Tail[Last[Frame2[Buffers2[Locals2[Physical2[Others2 Receipts2]]]]]]]].
   exists out;split;[eapply SourceSchedulerQueueActorExecution.more;[exact One|exact Tail]|split;[exact Last|split]].
   + unfold Frames in *;rewrite Frame2;exact Frame1.
   + split;[rewrite Buffers2;exact Buffers1|split;[intro actor;rewrite Locals2;apply Locals1|split]].
     * destruct Physical1 as[Raw1 Tx1];destruct Physical2 as[Raw2 Tx2];split;[rewrite Raw2;exact Raw1|rewrite Tx2;exact Tx1].
     * split;[intros other Different;rewrite Others2 by exact Different;apply Others1;exact Different|rewrite Receipts2;exact Receipts1].
Qed.
Theorem receive hash base gate ds jobs s key cell who after index ready:
 nth_error(SourceSchedulerGlobalState.counts V(scheduler s))key=Some cell->SourceSchedulerCounterCells.deliver who cell=Some(after,(index,ready))->exists out,
 SourceSchedulerQueueActorExecution.Step V hash base gate ds jobs s out /\ nth_error(SourceSchedulerGlobalState.counts V(scheduler out))key=Some after /\
 Frames s out /\ SourceSchedulerRoutedState.buffers V(routing out)who=(if ready then SourceSchedulerRoutedState.buffers V(routing s)who++[key]else SourceSchedulerRoutedState.buffers V(routing s)who) /\ Locals s out /\ Physical s out /\ OtherCounts key s out /\ receipts out=receipts s++[(key,(index,ready))].
Proof.
 intros At Call;exists(advanced s None(Some(key,(index,ready)))(SourceSchedulerGlobalSteps.replaced V(scheduler s)key after)(Some who)).
 split;[apply SourceSchedulerQueueActorExecution.routing;apply SourceSchedulerQueueActorRouting.scheduler;eapply SourceSchedulerGlobalSteps.count_receive;[exact At|exact Call]|split].
 - cbn[advanced scheduler routing SourceSchedulerQueueActorRouting.replace SourceSchedulerRawDeferredInterleave.route SourceSchedulerQueueActorState.shared SourceSchedulerRoutedState.advance SourceSchedulerRawDeferredState.routing SourceSchedulerRoutedState.scheduler SourceSchedulerGlobalSteps.replaced SourceSchedulerGlobalState.counts];eapply SourceSchedulerCounterArrayCalls.same;exact At.
 - split;[reflexivity|split;[destruct ready;[apply SourceSchedulerReadyBuffers.same|reflexivity]|split;[intro;reflexivity|split;[split;reflexivity|]]]].
   split;[intros other Different;apply SourceSchedulerCounterArrayCalls.other;exact Different|reflexivity].
Qed.
End Payload.
End SourceSchedulerQueueActorCounterTicks.
Print Assumptions SourceSchedulerQueueActorCounterTicks.ticks.
Print Assumptions SourceSchedulerQueueActorCounterTicks.receive.
