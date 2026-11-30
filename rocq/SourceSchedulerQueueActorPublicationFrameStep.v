(** Execute every real state-array event in the same shared scheduler as
    nextReady and release. Only a publication activates a release frame;
    counter/cursor eligibility and the physical queue remain unchanged. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerPublicationActivation SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution
 SourceSchedulerQueueActorRouting SourceSchedulerQueueActorCounterTicks SourceSchedulerQueueActorCursorTicks
 SourceSchedulerQueueActorCursorEntry SourceSchedulerGlobalSteps SourceSchedulerGlobalState SourceInstallPublicationArray
 SourcePublicationFrameHistory SourceDependencyGraph SourceSchedulerRoutedState SourceTypedRefProtocol SourceInstallRecordState.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorPublicationFrameStep.
Section Payload.
Context(V:Type).
Definition NoWrite(event:SourceTypedRefProtocol.Event(SourceInstallRecordState.RecordState V)bool):=match event with SourceTypedRefProtocol.Swapped _ _ _=>False|_=>True end.
Theorem complete hash base gate ds jobs s key event refs:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->
 SourceInstallPublicationArray.Step V(SourceSchedulerGlobalState.records V(SourceSchedulerQueueActorCounterTicks.scheduler V s))(key,event)refs->exists out,
 SourceSchedulerQueueActorExecution.Step V hash base gate ds jobs s out /\
 SourceSchedulerGlobalState.records V(SourceSchedulerQueueActorCounterTicks.scheduler V out)=refs /\
 SourceSchedulerQueueActorCursorEntry.cursor V out=SourceSchedulerQueueActorCursorEntry.cursor V s /\
 SourceSchedulerQueueActorCursorTicks.Stable V s out /\ (NoWrite event->SourceSchedulerQueueActorCounterTicks.Frames V s out).
Proof.
 intros Valid Step;destruct(SourceSchedulerPublicationActivation.available V hash base gate ds jobs s key event refs Valid Step)as[frames Activate].
 exists(SourceSchedulerQueueActorCounterTicks.advanced V s None None(SourceSchedulerGlobalSteps.published V(SourceSchedulerQueueActorCounterTicks.scheduler V s)key event refs frames)None).
 split;[apply SourceSchedulerQueueActorExecution.routing;apply SourceSchedulerQueueActorRouting.scheduler;eapply SourceSchedulerGlobalSteps.publication;[exact Step|exact Activate]|split;[reflexivity|split;[reflexivity|]]].
 split.
 - split;[reflexivity|split;[reflexivity|split;[intro;reflexivity|split;[split;reflexivity|]]]].
   change(SourceSchedulerQueueActorCounterTicks.receipts V s++[]=SourceSchedulerQueueActorCounterTicks.receipts V s);apply app_nil_r.
 - intro NoSwap;change(frames=SourceSchedulerGlobalState.frames V(SourceSchedulerQueueActorCounterTicks.scheduler V s)).
   unfold SourcePublicationFrameHistory.activate in Activate;destruct event;try contradiction;injection Activate as Equal;symmetry;exact Equal.
Qed.
End Payload.
End SourceSchedulerQueueActorPublicationFrameStep.
Print Assumptions SourceSchedulerQueueActorPublicationFrameStep.complete.
