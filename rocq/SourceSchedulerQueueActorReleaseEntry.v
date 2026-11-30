(** The release loop reads a real dependency index and starts the actual
    decrement at its indexed count cell. Count-array bounds are derived
    from the initialized dependency graph and current frame invariant. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefThreadFrames
 SourceSchedulerCounterCells SourceSchedulerCounterTickProgress SourceSchedulerCounterArrayCalls
 SourceSchedulerQueueActorCounterTicks SourceSchedulerReachableCounter SourceSchedulerGlobalState
 SourceSchedulerGlobalSteps SourceSchedulerGlobalPreservation SourceSchedulerGlobalReady
 SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution SourceSchedulerQueueActorRouting
 SourceSchedulerRawDeferredState SourceSchedulerRoutedState SourceSchedulerCountCalls
 SourceReleaseFrameLifecycle SourceReleaseFramePreservation SourceSchedulerReleaseTraversal
 SourceDependencyGraph SourceSchedulerLabelledRef ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorReleaseEntry.
Section Payload.
Context(V:Type).
Definition Available who cell:=SourceTypedRefProtocol.threads(SourceSchedulerCounterTickProgress.reference cell)who=SourceTypedRefProtocol.Idle \/ exists answer,SourceTypedRefProtocol.threads(SourceSchedulerCounterTickProgress.reference cell)who=SourceTypedRefProtocol.Returned answer.
Definition Ready who s:=forall key cell,nth_error(SourceSchedulerGlobalState.counts V(SourceSchedulerQueueActorCounterTicks.scheduler V s))key=Some cell->Available who cell.
Definition next slot:=SourceReleaseFrameLifecycle.mkSlot(SourceSchedulerReleaseTraversal.mkFrame(SourceSchedulerReleaseTraversal.dependencies(SourceReleaseFrameLifecycle.frame slot))(S(SourceSchedulerReleaseTraversal.position(SourceReleaseFrameLifecycle.frame slot)))(SourceSchedulerReleaseTraversal.newly(SourceReleaseFrameLifecycle.frame slot)))true.
Theorem cell hash base gate ds jobs s parent slot key:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->nth_error(SourceSchedulerGlobalState.frames V(SourceSchedulerQueueActorCounterTicks.scheduler V s))parent=Some slot->
 nth_error(SourceSchedulerReleaseTraversal.dependencies(SourceReleaseFrameLifecycle.frame slot))(SourceSchedulerReleaseTraversal.position(SourceReleaseFrameLifecycle.frame slot))=Some key->exists cell,
 nth_error(SourceSchedulerGlobalState.counts V(SourceSchedulerQueueActorCounterTicks.scheduler V s))key=Some cell /\ SourceSchedulerCounterCells.Valid cell.
Proof.
 intros Valid Frame Read;pose proof(proj1(proj1(SourceSchedulerQueueActorState.shared_valid V hash base gate ds jobs s Valid)))as History.
 pose proof(SourceSchedulerGlobalPreservation.history V _ _ _ _ _ _ History(SourceSchedulerGlobalReady.initialized V hash base gate ds jobs))as Global.
 pose proof(proj1(proj1(proj2(proj1 Global))))as Rows.
 destruct(SourceReleaseFramePreservation.right_lookup _ _ _ _ _ Rows parent slot Frame)as[row[Row[Data Dormant]]].
 assert(Parent:parent<length ds).
 { rewrite<-(SourceDependencyGraph.size hash base gate ds jobs);apply nth_error_Some;rewrite Row;discriminate. }
 destruct(SourceDependencyGraph.source hash base gate ds jobs parent Parent)as[deps[At[Unique[Sorted[Bounds Source]]]]].
 assert(Equal:deps=row)by congruence;subst deps.
 assert(Member:In key row)by(rewrite<-Data;eapply nth_error_In;exact Read).
 rewrite Forall_forall in Bounds;pose proof(proj2(Bounds key Member))as Inside.
 assert(Count:key<length(SourceSchedulerGlobalState.counts V(SourceSchedulerQueueActorCounterTicks.scheduler V s)))by(unfold SourceSchedulerQueueActorCounterTicks.scheduler,SourceSchedulerQueueActorCounterTicks.routing;rewrite(proj2(proj2(proj2 Global)));exact Inside).
 destruct(nth_error(SourceSchedulerGlobalState.counts V(SourceSchedulerQueueActorCounterTicks.scheduler V s))key)as[value|]eqn:AtCell.
 - exists value;split;[reflexivity|exact(proj1(SourceSchedulerReachableCounter.good V hash base gate ds jobs _ _ _ key value History AtCell))].
 - apply nth_error_Some in Count;contradiction.
Qed.
Theorem request who parent cell:SourceSchedulerCounterCells.Valid cell->Available who cell->exists after,
 SourceSchedulerCounterCells.request who(Some parent)cell=Some after /\ SourceTypedRefProtocol.threads(SourceSchedulerCounterTickProgress.reference after)who=SourceTypedRefProtocol.WaitingModify SourceSchedulerCountCalls.decrement.
Proof.
 intros Valid Quiet.
 set(raw:=SourceTypedRefProtocol.update(SourceSchedulerCounterTickProgress.reference cell)who(SourceTypedRefProtocol.WaitingModify SourceSchedulerCountCalls.decrement)).
 assert(Invoke:SourceTypedRefHistory.invoke nat nat who(SourceTypedRefHistory.ModifyGet SourceSchedulerCountCalls.decrement)(SourceSchedulerCounterTickProgress.reference cell)=Some raw).
 { unfold SourceTypedRefHistory.invoke;destruct Quiet as[Idle|[answer Returned]];[rewrite Idle|rewrite Returned];reflexivity. }
 set(label:=SourceSchedulerLabelledRef.called(SourceSchedulerCounterCells.counter cell)raw who(Some parent)).
 assert(Call:SourceSchedulerLabelledRef.invoke who(Some parent)(SourceSchedulerCounterCells.counter cell)=Some label)by(unfold SourceSchedulerLabelledRef.invoke;change(SourceTypedRefHistory.invoke nat nat who(SourceTypedRefHistory.ModifyGet SourceSchedulerCountCalls.decrement)(SourceSchedulerCounterTickProgress.reference cell))with(SourceTypedRefHistory.invoke nat nat who(SourceSchedulerLabelledRef.request(Some parent))(SourceSchedulerLabelledRef.reference(SourceSchedulerCounterCells.counter cell)))in Invoke;rewrite Invoke;reflexivity).
 destruct(SourceSchedulerCounterCells.requested who(Some parent)cell label Valid Call)as[after[Run[Same Good]]].
 exists after;split;[exact Run|unfold SourceSchedulerCounterTickProgress.reference;rewrite Same;change(SourceTypedRefProtocol.threads raw who=SourceTypedRefProtocol.WaitingModify SourceSchedulerCountCalls.decrement);exact(SourceTypedRefThreadFrames.invoke_owner nat nat _ _ _ _ Invoke)].
Qed.
Theorem start hash base gate ds jobs s who parent slot key:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->Ready who s->nth_error(SourceSchedulerGlobalState.frames V(SourceSchedulerQueueActorCounterTicks.scheduler V s))parent=Some slot->
 SourceReleaseFrameLifecycle.active slot=true->nth_error(SourceSchedulerReleaseTraversal.dependencies(SourceReleaseFrameLifecycle.frame slot))(SourceSchedulerReleaseTraversal.position(SourceReleaseFrameLifecycle.frame slot))=Some key->exists out after,
 SourceSchedulerQueueActorExecution.Step V hash base gate ds jobs s out /\ nth_error(SourceSchedulerGlobalState.counts V(SourceSchedulerQueueActorCounterTicks.scheduler V out))key=Some after /\
 SourceTypedRefProtocol.threads(SourceSchedulerCounterTickProgress.reference after)who=SourceTypedRefProtocol.WaitingModify SourceSchedulerCountCalls.decrement /\
 nth_error(SourceSchedulerGlobalState.frames V(SourceSchedulerQueueActorCounterTicks.scheduler V out))parent=Some(next slot) /\
 SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V out)=SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s) /\ SourceSchedulerQueueActorCounterTicks.Locals V s out /\ SourceSchedulerQueueActorCounterTicks.Physical V s out /\ SourceSchedulerQueueActorCounterTicks.OtherCounts V key s out /\ SourceSchedulerQueueActorCounterTicks.receipts V out=SourceSchedulerQueueActorCounterTicks.receipts V s.
Proof.
 intros Valid Quiet Frame Active Read.
 destruct(cell hash base gate ds jobs s parent slot key Valid Frame Read)as[before[At Good]].
 destruct(request who parent before Good(Quiet key before At))as[after[Call Waiting]].
 set(frames:=ExportRoundsSet.set SourceReleaseFrameLifecycle.Slot(SourceSchedulerGlobalState.frames V(SourceSchedulerQueueActorCounterTicks.scheduler V s))parent(next slot)).
 assert(Issue:SourceReleaseFrameLifecycle.issue parent(SourceSchedulerGlobalState.frames V(SourceSchedulerQueueActorCounterTicks.scheduler V s))=Some(frames,key))by(unfold SourceReleaseFrameLifecycle.issue;rewrite Frame,Active,Read;reflexivity).
 exists(SourceSchedulerQueueActorCounterTicks.advanced V s(Some(key,SourceTypedRefProtocol.Silent))None(SourceSchedulerGlobalSteps.released V(SourceSchedulerQueueActorCounterTicks.scheduler V s)parent key frames after)None),after.
 split;[apply SourceSchedulerQueueActorExecution.routing;apply SourceSchedulerQueueActorRouting.scheduler;eapply SourceSchedulerGlobalSteps.release_call;[exact Issue|exact At|exact Call]|split].
 - eapply SourceSchedulerCounterArrayCalls.same;exact At.
 - split;[exact Waiting|split;[eapply SourceReleaseFramePreservation.read_same;exact Frame|split;[reflexivity|split;[intro;reflexivity|split;[split;reflexivity|]]]]].
   split;[intros other Different;apply SourceSchedulerCounterArrayCalls.other;exact Different|unfold SourceSchedulerQueueActorCounterTicks.receipts;cbn;apply app_nil_r].
Qed.
End Payload.
End SourceSchedulerQueueActorReleaseEntry.
Print Assumptions SourceSchedulerQueueActorReleaseEntry.cell.
Print Assumptions SourceSchedulerQueueActorReleaseEntry.start.
