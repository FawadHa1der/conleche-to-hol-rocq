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
From ConLeche Require Import SourceSchedulerQueueActorCounterTicks SourceSchedulerCounterRecordFrames.
Module SourceSchedulerReleaseRecordReply.
Section Payload.
Context(V:Type).
Theorem receive hash base gate ds jobs s key cell who after index ready:
 nth_error(SourceSchedulerGlobalState.counts V(SourceSchedulerQueueActorCounterTicks.scheduler V s))key=Some cell->SourceSchedulerCounterCells.deliver who cell=Some(after,(index,ready))->exists out,
 SourceSchedulerQueueActorExecution.Step V hash base gate ds jobs s out /\ nth_error(SourceSchedulerGlobalState.counts V(SourceSchedulerQueueActorCounterTicks.scheduler V out))key=Some after /\
 SourceSchedulerQueueActorCounterTicks.Frames V s out /\ SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V out)who=(if ready then SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s)who++[key]else SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s)who) /\ SourceSchedulerQueueActorCounterTicks.Locals V s out /\ SourceSchedulerQueueActorCounterTicks.Physical V s out /\ SourceSchedulerQueueActorCounterTicks.OtherCounts V key s out /\ SourceSchedulerQueueActorCounterTicks.receipts V out=SourceSchedulerQueueActorCounterTicks.receipts V s++[(key,(index,ready))] /\ SourceSchedulerCounterRecordFrames.Cursor V s out.
Proof.
 intros At Call;exists(SourceSchedulerQueueActorCounterTicks.advanced V s None(Some(key,(index,ready)))(SourceSchedulerGlobalSteps.replaced V(SourceSchedulerQueueActorCounterTicks.scheduler V s)key after)(Some who)).
 split;[apply SourceSchedulerQueueActorExecution.routing;apply SourceSchedulerQueueActorRouting.scheduler;eapply SourceSchedulerGlobalSteps.count_receive;[exact At|exact Call]|split].
 - cbn[SourceSchedulerQueueActorCounterTicks.advanced SourceSchedulerQueueActorCounterTicks.scheduler SourceSchedulerQueueActorCounterTicks.routing SourceSchedulerQueueActorRouting.replace SourceSchedulerRawDeferredInterleave.route SourceSchedulerQueueActorState.shared SourceSchedulerRoutedState.advance SourceSchedulerRawDeferredState.routing SourceSchedulerRoutedState.scheduler SourceSchedulerGlobalSteps.replaced SourceSchedulerGlobalState.counts];eapply SourceSchedulerCounterArrayCalls.same;exact At.
 - split;[reflexivity|split;[destruct ready;[apply SourceSchedulerReadyBuffers.same|reflexivity]|split;[intro;reflexivity|split;[split;reflexivity|]]]].
   split;[intros other Different;apply SourceSchedulerCounterArrayCalls.other;exact Different|split;[reflexivity|split;reflexivity]].
Qed.
End Payload.
End SourceSchedulerReleaseRecordReply.
Print Assumptions SourceSchedulerReleaseRecordReply.receive.
