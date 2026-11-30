(** nextReady consumes its actual local cursor entry and invokes that
    record's actual decrement. The count-array lookup and source bounds
    follow from the initialized shared scheduler invariant. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceTypedRefProtocol SourceSchedulerLocalCursor
 SourceSchedulerGlobalState SourceSchedulerGlobalSteps SourceSchedulerGlobalReady SourceSchedulerGlobalPreservation
 SourceSchedulerCounterCells SourceSchedulerCounterArrayCalls SourceSchedulerCounterTickProgress
 SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution SourceSchedulerQueueActorRouting
 SourceSchedulerQueueActorCounterTicks SourceSchedulerQueueActorReleaseEntry
 SourceSchedulerRawDeferredState SourceSchedulerRoutedState SourceSchedulerCountCalls SourceDependencyGraph.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerCursorRecordEntry.
Module P:=SourceTypedRefProtocol.
Module W:=SourceSchedulerLocalCursor.
Module G:=SourceSchedulerGlobalState.
Module GS:=SourceSchedulerGlobalSteps.
Module CT:=SourceSchedulerQueueActorCounterTicks.
Module RE:=SourceSchedulerQueueActorReleaseEntry.
Module AS:=SourceSchedulerQueueActorState.
Module AX:=SourceSchedulerQueueActorExecution.
Section Payload.
Context(V:Type).
Definition cursor s:=G.cursor V(CT.scheduler V s).
Theorem global hash base gate ds jobs s:AS.Valid V hash base gate ds jobs s->
 G.Valid V(SourceDependencyGraph.run hash base gate ds jobs)(length ds)(CT.scheduler V s).
Proof.
 intro Valid;pose proof(proj1(proj1(AS.shared_valid V hash base gate ds jobs s Valid)))as History.
 exact(SourceSchedulerGlobalPreservation.history V _ _ _ _ _ _ History(SourceSchedulerGlobalReady.initialized V hash base gate ds jobs)).
Qed.
Theorem start hash base gate ds jobs s who local key:
 AS.Valid V hash base gate ds jobs s->RE.Ready V who s->W.consume who(cursor s)=Some(local,key)->exists out after,
 AX.Step V hash base gate ds jobs s out /\ cursor out=local /\
 nth_error(G.counts V(CT.scheduler V out))key=Some after /\
 P.threads(SourceSchedulerCounterTickProgress.reference after)who=P.WaitingModify SourceSchedulerCountCalls.decrement /\
 CT.Frames V s out /\ SourceSchedulerRoutedState.buffers V(CT.routing V out)=SourceSchedulerRoutedState.buffers V(CT.routing V s) /\
 CT.Locals V s out /\ CT.Physical V s out /\ CT.OtherCounts V key s out /\ CT.receipts V out=CT.receipts V s /\ G.records V(CT.scheduler V out)=G.records V(CT.scheduler V s).
Proof.
 intros Valid Available Take;destruct(global hash base gate ds jobs s Valid)as[Publications[Cursor[Cells Size]]].
 destruct(W.taken(length ds)(cursor s)who local key Cursor Take)as[Local[Inside[Fresh Used]]].
 assert(Bound:key<length(G.counts V(CT.scheduler V s)))by(rewrite Size;exact Inside).
 destruct(nth_error(G.counts V(CT.scheduler V s))key)as[cell|]eqn:At.
 2: { apply nth_error_Some in Bound;contradiction. }
 pose proof(SourceSchedulerCounterArrayCalls.member _ _ _ Cells At)as CellValid.
 destruct(RE.request who key cell CellValid(Available key cell At))as[after[Request Waiting]].
 exists(CT.advanced V s(Some(key,P.Silent))None(GS.walked V(GS.replaced V(CT.scheduler V s)key after)local)None),after.
 split;[apply AX.routing;apply SourceSchedulerQueueActorRouting.scheduler;eapply GS.cursor_take;[exact Take|exact At|exact Request]|].
 split;[reflexivity|split;[eapply SourceSchedulerCounterArrayCalls.same;exact At|split;[exact Waiting|]]].
 split;[reflexivity|split;[reflexivity|split;[intro;reflexivity|split;[split;reflexivity|]]]].
 split;[intros other Different;apply SourceSchedulerCounterArrayCalls.other;exact Different|split;[unfold CT.receipts;cbn;apply app_nil_r|reflexivity]].
Qed.
End Payload.
End SourceSchedulerCursorRecordEntry.
Print Assumptions SourceSchedulerCursorRecordEntry.start.
