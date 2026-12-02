(** Strengthens the checked release path with record preservation at every
    actual intermediate step, for the pending-caller execution bridge. *)
(** The complete finite release collection loop executes every remaining
    dependency exactly once in source order. Its buffer is precisely the
    true replies in the newly appended real scheduler receipt history.
    Queue insertion of the collected tail is the following call stage. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution
 SourceSchedulerQueueActorCounterTicks SourceSchedulerQueueActorReleaseEntry SourceSchedulerQueueActorReleaseIteration
 SourceSchedulerQueueActorPaths SourceSchedulerGlobalState SourceSchedulerRoutedState SourceReleaseFrameLifecycle
 SourceSchedulerReleaseTraversal SourceSchedulerReadyRecords SourceSchedulerRawDeferredState
 SourceSchedulerGlobalReady SourceSchedulerCounterArrayCalls SourceSchedulerCounterCells SourceSchedulerLabelledRef SourceSchedulerCounterTickProgress.
Import ListNotations.
From ConLeche Require Import SourceSchedulerRecordTrace SourceSchedulerCounterRecordTrace SourceSchedulerReleaseTraceCount SourceSchedulerReleaseTraceIteration.
Unset Implicit Arguments.
From ConLeche Require Import SourceSchedulerQueueActorReleaseCollection SourceSchedulerReleaseRecordIteration SourceSchedulerCounterRecordFrames.
Module SourceSchedulerReleaseTraceCollection.
Section Payload.
Context(V:Type).
Theorem remaining amount hash base gate ds jobs who parent:forall s slot,
 length(SourceSchedulerReleaseTraversal.dependencies(SourceReleaseFrameLifecycle.frame slot))=SourceSchedulerReleaseTraversal.position(SourceReleaseFrameLifecycle.frame slot)+amount->
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->SourceSchedulerQueueActorReleaseEntry.Ready V who s->
 nth_error(SourceSchedulerGlobalState.frames V(SourceSchedulerQueueActorCounterTicks.scheduler V s))parent=Some slot->SourceReleaseFrameLifecycle.active slot=true->exists out replies,
 SourceSchedulerRecordTrace.Primitive V hash base gate ds jobs s out /\ SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\ SourceSchedulerQueueActorReleaseEntry.Ready V who out /\
 nth_error(SourceSchedulerGlobalState.frames V(SourceSchedulerQueueActorCounterTicks.scheduler V out))parent=Some(SourceSchedulerQueueActorReleaseCollection.finished slot) /\
 SourceSchedulerQueueActorCounterTicks.receipts V out=SourceSchedulerQueueActorCounterTicks.receipts V s++replies /\
 map fst replies=skipn(SourceSchedulerReleaseTraversal.position(SourceReleaseFrameLifecycle.frame slot))(SourceSchedulerReleaseTraversal.dependencies(SourceReleaseFrameLifecycle.frame slot)) /\
 SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V out)who=SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s)who++SourceSchedulerReadyRecords.ready replies /\
 SourceSchedulerQueueActorCounterTicks.Locals V s out /\ SourceSchedulerQueueActorCounterTicks.Physical V s out /\ SourceSchedulerCounterRecordFrames.Cursor V s out.
Proof.
 induction amount as[|amount IH];intros s slot Size Valid Quiet Available Frame Active.
 - assert(Position:SourceSchedulerReleaseTraversal.position(SourceReleaseFrameLifecycle.frame slot)=length(SourceSchedulerReleaseTraversal.dependencies(SourceReleaseFrameLifecycle.frame slot)))by lia.
   assert(Finished:SourceSchedulerQueueActorReleaseCollection.finished slot=slot).
   { destruct slot as[[deps pos newly]active];cbn[SourceReleaseFrameLifecycle.active]in Active;subst active;cbn[SourceSchedulerReleaseTraversal.position SourceSchedulerReleaseTraversal.dependencies SourceReleaseFrameLifecycle.frame]in Position;subst pos;reflexivity. }
   exists s,[];split;[apply SourceSchedulerRecordTrace.primitive_done|split;[exact Valid|split;[exact Quiet|split;[exact Available|split]]]].
   + rewrite Finished;exact Frame.
   + split;[rewrite app_nil_r;reflexivity|split].
     * rewrite Position,skipn_all;reflexivity.
     * split;[rewrite app_nil_r;reflexivity|split;[intro;reflexivity|split;[split;reflexivity|split;reflexivity]]].
 - assert(Inside:SourceSchedulerReleaseTraversal.position(SourceReleaseFrameLifecycle.frame slot)<length(SourceSchedulerReleaseTraversal.dependencies(SourceReleaseFrameLifecycle.frame slot)))by lia.
   destruct(nth_error(SourceSchedulerReleaseTraversal.dependencies(SourceReleaseFrameLifecycle.frame slot))(SourceSchedulerReleaseTraversal.position(SourceReleaseFrameLifecycle.frame slot)))as[key|]eqn:Read;[|apply nth_error_Some in Inside;contradiction].
   destruct(SourceSchedulerReleaseTraceIteration.complete V hash base gate ds jobs s who parent slot key Valid Quiet Available Frame Active Read)
   as[mid[actual[First[MidValid[MidQuiet[MidReady[MidFrame[Buffers1[Locals1[Physical1[[index Receipts1] Cursor1]]]]]]]]]]].
   assert(NextSize:length(SourceSchedulerReleaseTraversal.dependencies(SourceReleaseFrameLifecycle.frame(SourceSchedulerQueueActorReleaseEntry.next slot)))=SourceSchedulerReleaseTraversal.position(SourceReleaseFrameLifecycle.frame(SourceSchedulerQueueActorReleaseEntry.next slot))+amount)by(cbn[SourceSchedulerQueueActorReleaseEntry.next SourceReleaseFrameLifecycle.frame SourceSchedulerReleaseTraversal.dependencies SourceSchedulerReleaseTraversal.position];lia).
   destruct(IH mid(SourceSchedulerQueueActorReleaseEntry.next slot)NextSize MidValid MidQuiet MidReady MidFrame eq_refl)
   as[out[replies[Tail[After[Ready[AvailableOut[Last[Receipts2[Keys[Buffers2[Locals2[Physical2 Cursor2]]]]]]]]]]]].
   exists out,((key,(index,(actual-1)=?0))::replies).
   split;[eapply SourceSchedulerRecordTrace.primitive_append;[exact First|exact Tail]|split;[exact After|split;[exact Ready|split;[exact AvailableOut|split]]]].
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
Theorem initialized hash base gate ds jobs s who parent deps:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->SourceSchedulerQueueActorReleaseEntry.Ready V who s->
 nth_error(SourceSchedulerGlobalState.frames V(SourceSchedulerQueueActorCounterTicks.scheduler V s))parent=Some(SourceReleaseFrameLifecycle.mkSlot(SourceSchedulerReleaseTraversal.initial deps)true)->
 SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s)who=[]->exists out replies,
 SourceSchedulerRecordTrace.Primitive V hash base gate ds jobs s out /\ SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\ SourceSchedulerQueueActorReleaseEntry.Ready V who out /\
 nth_error(SourceSchedulerGlobalState.frames V(SourceSchedulerQueueActorCounterTicks.scheduler V out))parent=Some(SourceReleaseFrameLifecycle.mkSlot(SourceSchedulerReleaseTraversal.mkFrame deps(length deps)[])true) /\
 SourceSchedulerQueueActorCounterTicks.receipts V out=SourceSchedulerQueueActorCounterTicks.receipts V s++replies /\ map fst replies=deps /\
 SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V out)who=SourceSchedulerReadyRecords.ready replies /\ SourceSchedulerQueueActorCounterTicks.Locals V s out /\ SourceSchedulerQueueActorCounterTicks.Physical V s out /\ SourceSchedulerCounterRecordFrames.Cursor V s out.
Proof.
 intros Valid Quiet Available Frame Empty.
 destruct(remaining(length deps)hash base gate ds jobs who parent s(SourceReleaseFrameLifecycle.mkSlot(SourceSchedulerReleaseTraversal.initial deps)true)eq_refl Valid Quiet Available Frame eq_refl)
 as[out[replies[Run[After[Ready[AvailableOut[Last[Receipts[Keys[Buffers Rest]]]]]]]]]].
 exists out,replies;split;[exact Run|].
 split;[exact After|].
 split;[exact Ready|].
 split;[exact AvailableOut|].
 split;[exact Last|].
 split;[exact Receipts|].
 split;[exact Keys|].
 split;[rewrite Buffers,Empty;reflexivity|exact Rest].
Qed.
End Payload.
End SourceSchedulerReleaseTraceCollection.
Print Assumptions SourceSchedulerReleaseTraceCollection.remaining.
Print Assumptions SourceSchedulerReleaseTraceCollection.initialized.
