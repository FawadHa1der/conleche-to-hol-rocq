(** A nextReady decrement reply is delivered to its caller without
    appending it to a release buffer. The delivery is still the actual
    indexed counter-cell operation and records its unique receipt. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerQueueActorCounterTicks
 SourceSchedulerCounterCells SourceSchedulerCounterArrayCalls SourceSchedulerQueueActorState
 SourceSchedulerQueueActorExecution SourceSchedulerQueueActorRouting SourceSchedulerRawDeferredState
 SourceSchedulerRawDeferredInterleave SourceSchedulerRoutedState SourceSchedulerGlobalState SourceSchedulerGlobalSteps.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerCursorRecordReply.
Import SourceSchedulerQueueActorCounterTicks.
Section Payload.
Context(V:Type).
Theorem receive hash base gate ds jobs s key cell who after index ready:
 nth_error(SourceSchedulerGlobalState.counts V(scheduler V s))key=Some cell->SourceSchedulerCounterCells.deliver who cell=Some(after,(index,ready))->exists out,
 SourceSchedulerQueueActorExecution.Step V hash base gate ds jobs s out /\ nth_error(SourceSchedulerGlobalState.counts V(scheduler V out))key=Some after /\
 Frames V s out /\ SourceSchedulerRoutedState.buffers V(routing V out)=SourceSchedulerRoutedState.buffers V(routing V s) /\ Locals V s out /\ Physical V s out /\ OtherCounts V key s out /\ receipts V out=receipts V s++[(key,(index,ready))] /\ SourceSchedulerGlobalState.cursor V(scheduler V out)=SourceSchedulerGlobalState.cursor V(scheduler V s) /\ SourceSchedulerGlobalState.records V(scheduler V out)=SourceSchedulerGlobalState.records V(scheduler V s).
Proof.
 intros At Call;exists(advanced V s None(Some(key,(index,ready)))(SourceSchedulerGlobalSteps.replaced V(scheduler V s)key after)None).
 split;[apply SourceSchedulerQueueActorExecution.routing;apply SourceSchedulerQueueActorRouting.scheduler;eapply SourceSchedulerGlobalSteps.count_receive;[exact At|exact Call]|split].
 - cbn[advanced scheduler routing SourceSchedulerQueueActorRouting.replace SourceSchedulerRawDeferredInterleave.route SourceSchedulerQueueActorState.shared SourceSchedulerRoutedState.advance SourceSchedulerRawDeferredState.routing SourceSchedulerRoutedState.scheduler SourceSchedulerGlobalSteps.replaced SourceSchedulerGlobalState.counts];eapply SourceSchedulerCounterArrayCalls.same;exact At.
 - split;[reflexivity|split;[reflexivity|split;[intro;reflexivity|split;[split;reflexivity|]]]].
   split;[intros other Different;apply SourceSchedulerCounterArrayCalls.other;exact Different|split;[reflexivity|split;reflexivity]].
Qed.
End Payload.
End SourceSchedulerCursorRecordReply.
Print Assumptions SourceSchedulerCursorRecordReply.receive.
