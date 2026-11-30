(** Every actual state-array event has its concrete release-frame update.
    Index and frame bounds come from the initialized shared history. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerQueueActorPublishedRelease SourceSchedulerQueueActorState
 SourceSchedulerQueueActorCounterTicks SourceSchedulerGlobalState SourceSchedulerGlobalPreservation SourceSchedulerGlobalReady
 SourceInstallPublicationArray SourcePublicationFrameHistory SourceDependencyGraph SourceReleaseFrameLifecycle
 SourceSchedulerQueueActorState SourceTypedRefProtocol ExportRoundsSet SourceSchedulerReleaseTraversal.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerPublicationActivation.
Section Payload.
Context(V:Type).
Theorem available hash base gate ds jobs s key event refs:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->
 SourceInstallPublicationArray.Step V(SourceSchedulerGlobalState.records V(SourceSchedulerQueueActorCounterTicks.scheduler V s))(key,event)refs->exists frames,
 SourcePublicationFrameHistory.activate V(SourceDependencyGraph.run hash base gate ds jobs)key event(SourceSchedulerGlobalState.frames V(SourceSchedulerQueueActorCounterTicks.scheduler V s))=Some frames.
Proof.
 intros Valid Publish;destruct event as[|who value|who old answer new|who old new];
 try(exists(SourceSchedulerGlobalState.frames V(SourceSchedulerQueueActorCounterTicks.scheduler V s));reflexivity).
 pose proof(proj1(proj1(SourceSchedulerQueueActorState.shared_valid V hash base gate ds jobs s Valid)))as History.
 pose proof(SourceSchedulerGlobalPreservation.history V _ _ _ _ _ _ History(SourceSchedulerGlobalReady.initialized V hash base gate ds jobs))as Global.
 pose proof(proj1(proj1 Global))as Records.
 pose proof(proj1(proj1(proj2(proj1 Global))))as Rows.
 pose proof(SourceInstallPublicationArray.length_preserved V _ _ _ Records)as RecordSize.
 unfold SourceInstallPublicationArray.initial in RecordSize;rewrite repeat_length in RecordSize.
 pose proof(SourceSchedulerQueueActorPublishedRelease.related_lengths _ _ _ _ _ Rows)as FrameSize.
 assert(Inside:key<length ds).
 { rewrite<-(SourceDependencyGraph.size hash base gate ds jobs),<-RecordSize.
   eapply SourceInstallPublicationArray.event_inside with(events:=[(key,SourceTypedRefProtocol.Swapped who old new)])(out:=refs).
   - eapply SourceInstallPublicationArray.more;[exact Publish|constructor].
   - left;reflexivity. }
 destruct(SourceDependencyGraph.source hash base gate ds jobs key Inside)as[deps[Row Rest]].
 assert(FrameBound:key<length(SourceSchedulerGlobalState.frames V(SourceSchedulerQueueActorCounterTicks.scheduler V s))).
 { unfold SourceSchedulerQueueActorCounterTicks.scheduler,SourceSchedulerQueueActorCounterTicks.routing;rewrite FrameSize,SourceDependencyGraph.size;exact Inside. }
 destruct(nth_error(SourceSchedulerGlobalState.frames V(SourceSchedulerQueueActorCounterTicks.scheduler V s))key)as[slot|]eqn:Frame;[|apply nth_error_Some in FrameBound;contradiction].
 set(frames:=ExportRoundsSet.set SourceReleaseFrameLifecycle.Slot(SourceSchedulerGlobalState.frames V(SourceSchedulerQueueActorCounterTicks.scheduler V s))key(SourceReleaseFrameLifecycle.mkSlot(SourceSchedulerReleaseTraversal.initial deps)true)).
 assert(Activate:SourcePublicationFrameHistory.activate V(SourceDependencyGraph.run hash base gate ds jobs)key(SourceTypedRefProtocol.Swapped who old new)(SourceSchedulerGlobalState.frames V(SourceSchedulerQueueActorCounterTicks.scheduler V s))=Some frames).
 { unfold SourcePublicationFrameHistory.activate,SourceReleaseFrameLifecycle.activate;rewrite Row,Frame;reflexivity. }
 exists frames;exact Activate.
Qed.
End Payload.
End SourceSchedulerPublicationActivation.
Print Assumptions SourceSchedulerPublicationActivation.available.
