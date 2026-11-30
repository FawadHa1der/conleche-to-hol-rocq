(** The release frame is produced by the actual set(done q) publication
    event. Its row and array bounds follow from initialized scheduler
    history; the caller does not supply a frame activation witness.
    The intervening commit-wait handshake and worker call placement remain
    responsibilities of the enclosing source control-flow proof. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution
 SourceSchedulerQueueActorRouting SourceSchedulerQueueActorCounterTicks SourceSchedulerGlobalState
 SourceSchedulerGlobalSteps SourceSchedulerGlobalPreservation SourceSchedulerGlobalReady SourceSchedulerRoutedState
 SourceReleaseFrameLifecycle SourceReleaseFramePreservation SourceSchedulerReleaseTraversal SourceDependencyGraph
 SourceInstallPublicationArray SourceInstallPublicationControl SourcePublicationFrameHistory SourceTypedRefProtocol
 SourceInstallRecordState ExportRoundsSet SourceSchedulerRawDeferredState.
Import ListNotations.
From ConLeche Require Import SourceSchedulerQueueActorCursorEntry.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorPublishedCursor.
Lemma related_lengths(X Y:Type)(rel:X->Y->Prop)xs ys:Forall2 rel xs ys->length ys=length xs.
Proof. intro Related;induction Related;[reflexivity|cbn[length];f_equal;exact IHRelated]. Qed.
Section Payload.
Context(V:Type).
Theorem published hash base gate ds jobs s key who old value refs:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->
 SourceInstallPublicationArray.Step V(SourceSchedulerGlobalState.records V(SourceSchedulerQueueActorCounterTicks.scheduler V s))(key,SourceTypedRefProtocol.Swapped who old(SourceInstallRecordState.Done V value))refs->exists out deps,
 SourceSchedulerQueueActorExecution.Step V hash base gate ds jobs s out /\ nth_error(SourceDependencyGraph.run hash base gate ds jobs)key=Some deps /\
 nth_error(SourceSchedulerGlobalState.frames V(SourceSchedulerQueueActorCounterTicks.scheduler V out))key=Some(SourceReleaseFrameLifecycle.mkSlot(SourceSchedulerReleaseTraversal.initial deps)true) /\
 SourceSchedulerGlobalState.records V(SourceSchedulerQueueActorCounterTicks.scheduler V out)=refs /\ SourceSchedulerGlobalState.counts V(SourceSchedulerQueueActorCounterTicks.scheduler V out)=SourceSchedulerGlobalState.counts V(SourceSchedulerQueueActorCounterTicks.scheduler V s) /\
 SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V out)=SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s) /\
 SourceSchedulerQueueActorCounterTicks.Locals V s out /\ SourceSchedulerQueueActorCounterTicks.Physical V s out /\ SourceSchedulerQueueActorCounterTicks.receipts V out=SourceSchedulerQueueActorCounterTicks.receipts V s /\ SourceSchedulerQueueActorCursorEntry.cursor V out=SourceSchedulerQueueActorCursorEntry.cursor V s.
Proof.
 intros Valid Publish;pose proof(proj1(proj1(SourceSchedulerQueueActorState.shared_valid V hash base gate ds jobs s Valid)))as History.
 pose proof(SourceSchedulerGlobalPreservation.history V _ _ _ _ _ _ History(SourceSchedulerGlobalReady.initialized V hash base gate ds jobs))as Global.
 pose proof(proj1(proj1 Global))as Records.
 pose proof(proj1(proj1(proj2(proj1 Global))))as Rows.
 pose proof(SourceInstallPublicationArray.length_preserved V _ _ _ Records)as RecordSize.
 unfold SourceInstallPublicationArray.initial in RecordSize;rewrite repeat_length in RecordSize.
 pose proof(related_lengths _ _ _ _ _ Rows)as FrameSize.
 assert(Inside:key<length ds).
 { rewrite<-(SourceDependencyGraph.size hash base gate ds jobs),<-RecordSize.
   eapply SourceInstallPublicationArray.event_inside with(events:=[(key,SourceTypedRefProtocol.Swapped who old(SourceInstallRecordState.Done V value))])(out:=refs).
   - eapply SourceInstallPublicationArray.more;[exact Publish|constructor].
   - left;reflexivity. }
 destruct(SourceDependencyGraph.source hash base gate ds jobs key Inside)as[deps[Row Rest]].
 assert(FrameBound:key<length(SourceSchedulerGlobalState.frames V(SourceSchedulerQueueActorCounterTicks.scheduler V s))).
 { unfold SourceSchedulerQueueActorCounterTicks.scheduler,SourceSchedulerQueueActorCounterTicks.routing;rewrite FrameSize,SourceDependencyGraph.size;exact Inside. }
 destruct(nth_error(SourceSchedulerGlobalState.frames V(SourceSchedulerQueueActorCounterTicks.scheduler V s))key)as[slot|]eqn:Frame;[|apply nth_error_Some in FrameBound;contradiction].
 set(frames:=ExportRoundsSet.set SourceReleaseFrameLifecycle.Slot(SourceSchedulerGlobalState.frames V(SourceSchedulerQueueActorCounterTicks.scheduler V s))key(SourceReleaseFrameLifecycle.mkSlot(SourceSchedulerReleaseTraversal.initial deps)true)).
 assert(Activate:SourcePublicationFrameHistory.activate V(SourceDependencyGraph.run hash base gate ds jobs)key(SourceTypedRefProtocol.Swapped who old(SourceInstallRecordState.Done V value))(SourceSchedulerGlobalState.frames V(SourceSchedulerQueueActorCounterTicks.scheduler V s))=Some frames).
 { unfold SourcePublicationFrameHistory.activate,SourceReleaseFrameLifecycle.activate;rewrite Row,Frame;reflexivity. }
 exists(SourceSchedulerQueueActorCounterTicks.advanced V s None None(SourceSchedulerGlobalSteps.published V(SourceSchedulerQueueActorCounterTicks.scheduler V s)key(SourceTypedRefProtocol.Swapped who old(SourceInstallRecordState.Done V value))refs frames)None),deps.
 split;[apply SourceSchedulerQueueActorExecution.routing;apply SourceSchedulerQueueActorRouting.scheduler;eapply SourceSchedulerGlobalSteps.publication;[exact Publish|exact Activate]|split;[exact Row|split]].
 - eapply SourceReleaseFramePreservation.read_same;exact Frame.
 - split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[intro;reflexivity|split;[split;reflexivity|]]]]].
   split;[unfold SourceSchedulerQueueActorCounterTicks.receipts;cbn;apply app_nil_r|reflexivity].
Qed.
End Payload.
End SourceSchedulerQueueActorPublishedCursor.
Print Assumptions SourceSchedulerQueueActorPublishedCursor.published.
