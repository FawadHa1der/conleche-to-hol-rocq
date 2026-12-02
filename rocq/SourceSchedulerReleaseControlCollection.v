(** The finite source dependency loop executes every indexed decrement
    and actual reply in order. Its returned control is exactly the entry
    to the collected-tail queue program, with the head still unconsumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceSchedulerReleaseControl SourceSchedulerReleaseControlReply
 SourceSchedulerReleaseControlIteration SourceSchedulerQueueActorReleaseCollection
 SourceSchedulerQueueActorState SourceSchedulerQueueActorAmbientExecution SourceSchedulerRecordTrace
 SourceSchedulerQueueActorReleaseEntry SourceSchedulerQueueActorCounterTicks SourceSchedulerRoutedState
 SourceSchedulerGlobalState SourceReleaseFrameLifecycle SourceSchedulerReleaseTraversal
 SourceSchedulerReadyRecords SourceSchedulerCounterRecordFrames.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerReleaseControlCollection.
Section Payload.
Context(V:Type).
Variables(owner parent:nat).
Theorem remaining amount hash base gate ds jobs:forall s slot,
 length(SourceSchedulerReleaseTraversal.dependencies(SourceReleaseFrameLifecycle.frame slot))=SourceSchedulerReleaseTraversal.position(SourceReleaseFrameLifecycle.frame slot)+amount->
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorReleaseEntry.Ready V owner s->
 nth_error(SourceSchedulerGlobalState.frames V(SourceSchedulerQueueActorCounterTicks.scheduler V s))parent=Some slot->SourceReleaseFrameLifecycle.active slot=true->exists out replies,
 SourceSchedulerReleaseControl.Runs V hash base gate ds jobs owner parent
 (SourceSchedulerReleaseControl.state V s SourceSchedulerReleaseControl.Collect)
 (SourceSchedulerReleaseControl.state V out SourceSchedulerReleaseControl.Collect) /\ SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\ SourceSchedulerQueueActorReleaseEntry.Ready V owner out /\
 nth_error(SourceSchedulerGlobalState.frames V(SourceSchedulerQueueActorCounterTicks.scheduler V out))parent=Some(SourceSchedulerQueueActorReleaseCollection.finished slot) /\
 SourceSchedulerQueueActorCounterTicks.receipts V out=SourceSchedulerQueueActorCounterTicks.receipts V s++replies /\
 map fst replies=skipn(SourceSchedulerReleaseTraversal.position(SourceReleaseFrameLifecycle.frame slot))(SourceSchedulerReleaseTraversal.dependencies(SourceReleaseFrameLifecycle.frame slot)) /\
 SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V out)owner=SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s)owner++SourceSchedulerReadyRecords.ready replies /\
 SourceSchedulerQueueActorCounterTicks.Locals V s out /\ SourceSchedulerQueueActorCounterTicks.Physical V s out /\ SourceSchedulerCounterRecordFrames.Cursor V s out.
Proof.
 induction amount as[|amount IH];intros s slot Size Before Available Frame Active.
 all: pose proof(proj1 Before)as Valid;pose proof(proj1(proj2 Before))as Quiet.
 - assert(Position:SourceSchedulerReleaseTraversal.position(SourceReleaseFrameLifecycle.frame slot)=length(SourceSchedulerReleaseTraversal.dependencies(SourceReleaseFrameLifecycle.frame slot)))by lia.
   assert(Finished:SourceSchedulerQueueActorReleaseCollection.finished slot=slot).
   { destruct slot as[[deps pos newly]active];cbn[SourceReleaseFrameLifecycle.active]in Active;subst active;cbn[SourceSchedulerReleaseTraversal.position SourceSchedulerReleaseTraversal.dependencies SourceReleaseFrameLifecycle.frame]in Position;subst pos;reflexivity. }
   exists s,[];split;[apply SourceSchedulerReleaseControl.done|split;[exact Valid|split;[exact Quiet|split;[exact Available|split]]]].
   + rewrite Finished;exact Frame.
   + split;[rewrite app_nil_r;reflexivity|split].
     * rewrite Position,skipn_all;reflexivity.
     * split;[rewrite app_nil_r;reflexivity|split;[intro;reflexivity|split;[split;reflexivity|split;reflexivity]]].
 - assert(Inside:SourceSchedulerReleaseTraversal.position(SourceReleaseFrameLifecycle.frame slot)<length(SourceSchedulerReleaseTraversal.dependencies(SourceReleaseFrameLifecycle.frame slot)))by lia.
   destruct(nth_error(SourceSchedulerReleaseTraversal.dependencies(SourceReleaseFrameLifecycle.frame slot))(SourceSchedulerReleaseTraversal.position(SourceReleaseFrameLifecycle.frame slot)))as[key|]eqn:Read;[|apply nth_error_Some in Inside;contradiction].
   destruct(SourceSchedulerReleaseControlIteration.complete V owner parent hash base gate ds jobs s slot key Before Available Frame Active Read)
   as[mid[actual[First[MidValid[MidQuiet[MidReady[MidFrame[Buffers1[Locals1[Physical1[[index Receipts1] Cursor1]]]]]]]]]]].
   assert(NextSize:length(SourceSchedulerReleaseTraversal.dependencies(SourceReleaseFrameLifecycle.frame(SourceSchedulerQueueActorReleaseEntry.next slot)))=SourceSchedulerReleaseTraversal.position(SourceReleaseFrameLifecycle.frame(SourceSchedulerQueueActorReleaseEntry.next slot))+amount)by(cbn[SourceSchedulerQueueActorReleaseEntry.next SourceReleaseFrameLifecycle.frame SourceSchedulerReleaseTraversal.dependencies SourceSchedulerReleaseTraversal.position];lia).
   pose proof(SourceSchedulerReleaseControl.actual V hash base gate ds jobs owner parent _ _ First)as Actual.
   pose proof(SourceSchedulerQueueActorAmbientExecution.history V hash base gate ds jobs s mid(SourceSchedulerRecordTrace.ambient_actual V hash base gate ds jobs s mid Actual)Before)as Middle.
   destruct(IH mid(SourceSchedulerQueueActorReleaseEntry.next slot)NextSize Middle MidReady MidFrame eq_refl)
   as[out[replies[Tail[After[Ready[AvailableOut[Last[Receipts2[Keys[Buffers2[Locals2[Physical2 Cursor2]]]]]]]]]]]].
   exists out,((key,(index,(actual-1)=?0))::replies).
   split;[eapply SourceSchedulerReleaseControlReply.append;[exact First|exact Tail]|split;[exact After|split;[exact Ready|split;[exact AvailableOut|split]]]].
   + exact Last.
   + split.
     * rewrite Receipts2,Receipts1,<-app_assoc;reflexivity.
     * split.
       -- cbn[map fst];rewrite Keys;cbn[SourceSchedulerQueueActorReleaseEntry.next SourceReleaseFrameLifecycle.frame SourceSchedulerReleaseTraversal.position SourceSchedulerReleaseTraversal.dependencies];symmetry;apply SourceSchedulerQueueActorReleaseCollection.skipn_step;exact Read.
       -- split.
          ++ rewrite Buffers2,Buffers1;destruct((actual-1)=?0);cbn[SourceSchedulerReadyRecords.ready];[rewrite<-app_assoc;reflexivity|reflexivity].
          ++ split;[intro actor;rewrite Locals2;apply Locals1|].
             split;[destruct Physical1 as[Raw1 Tx1];destruct Physical2 as[Raw2 Tx2];split;[rewrite Raw2;exact Raw1|rewrite Tx2;exact Tx1]|].
             destruct Cursor1 as[Cursor1 Records1];destruct Cursor2 as[Cursor2 Records2];split;[rewrite Cursor2;exact Cursor1|rewrite Records2;exact Records1].
Qed.
Theorem initialized hash base gate ds jobs s deps:
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorReleaseEntry.Ready V owner s->
 nth_error(SourceSchedulerGlobalState.frames V(SourceSchedulerQueueActorCounterTicks.scheduler V s))parent=Some(SourceReleaseFrameLifecycle.mkSlot(SourceSchedulerReleaseTraversal.initial deps)true)->
 SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s)owner=[]->exists out replies,
 SourceSchedulerReleaseControl.Runs V hash base gate ds jobs owner parent
 (SourceSchedulerReleaseControl.state V s SourceSchedulerReleaseControl.Begin)
 (SourceSchedulerReleaseControl.state V out SourceSchedulerReleaseControl.QueueEntry) /\ SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\ SourceSchedulerQueueActorReleaseEntry.Ready V owner out /\
 nth_error(SourceSchedulerGlobalState.frames V(SourceSchedulerQueueActorCounterTicks.scheduler V out))parent=Some(SourceReleaseFrameLifecycle.mkSlot(SourceSchedulerReleaseTraversal.mkFrame deps(length deps)[])true) /\
 SourceSchedulerQueueActorCounterTicks.receipts V out=SourceSchedulerQueueActorCounterTicks.receipts V s++replies /\ map fst replies=deps /\
 SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V out)owner=SourceSchedulerReadyRecords.ready replies /\ SourceSchedulerQueueActorCounterTicks.Locals V s out /\ SourceSchedulerQueueActorCounterTicks.Physical V s out /\ SourceSchedulerCounterRecordFrames.Cursor V s out.
Proof.
 intros Before Available Frame Empty.
 destruct(remaining(length deps)hash base gate ds jobs s(SourceReleaseFrameLifecycle.mkSlot(SourceSchedulerReleaseTraversal.initial deps)true)eq_refl Before Available Frame eq_refl)
 as[out[replies[Run[After[Ready[AvailableOut[Last[Receipts[Keys[Buffers Rest]]]]]]]]]].
 exists out,replies;split.
 - eapply SourceSchedulerReleaseControl.more;[eapply SourceSchedulerReleaseControl.begin;[exact Frame|exact Empty]|].
   eapply SourceSchedulerReleaseControlReply.append;[exact Run|].
   eapply SourceSchedulerReleaseControl.more;[eapply SourceSchedulerReleaseControl.collected;[exact Last|reflexivity]|constructor].
 -
 split;[exact After|].
 split;[exact Ready|].
 split;[exact AvailableOut|].
 split;[exact Last|].
 split;[exact Receipts|].
 split;[exact Keys|].
 split;[rewrite Buffers,Empty;reflexivity|exact Rest].
Qed.
End Payload.
End SourceSchedulerReleaseControlCollection.
Print Assumptions SourceSchedulerReleaseControlCollection.initialized.
