(** Construct literal read/load/store calls in the shared live machine.
    Foreign holders are advanced by their actual pending actor controls.
    Get includes its separate duplication tick before returning a value. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceLiveMachine SourceLiveCommands SourceLiveCommandHistory
 SourceLiveMachineStore SourceLivePendingCoherence SourceLiveCoherencePreservation SourceLiveCoherentTicks
 SourceTypedRefProtocol SourceTypedRefGetCall SourceTypedRefSwapCall.
Import ListNotations.
Unset Implicit Arguments.
Module SourceLiveCoherentCalls.
Section Result.
Context(T:Type).
Theorem get owner field index next before cell value:
 SourceLivePendingCoherence.Coherent T before->
 SourceLiveMachine.actors T before owner=SourceLiveMachine.Running T(SourceLiveCommands.Get field index next)->
 nth_error(SourceLiveMachine.refs field(SourceLiveMachine.live T before))index=Some cell->
 SourceTypedRefProtocol.Good value cell->
 exists visits after (answer:nat),SourceLiveMachine.Trace T before visits after /\
 SourceLiveMachine.actors T after owner=SourceLiveMachine.Running T(next(Some answer)) /\
 SourceLivePendingCoherence.Coherent T after /\
 (forall other,other<>owner->SourceLiveMachine.actors T after other=SourceLiveMachine.actors T before other).
Proof.
 intros Coherent Program At Good.
 pose proof(SourceLivePendingCoherence.running_available T before owner _ Coherent Program field index cell At)as Ready.
 destruct(SourceTypedRefGetCall.complete nat unit owner cell value Good Ready)as(events & raw & answer & Call & Bound & Available & Last).
 destruct Call as(mid & Invoke & Ticks & Reply).
 set(invoked:=SourceLiveMachine.local T(SourceLiveMachine.changed T before field index mid)owner(SourceLiveMachine.Reading T field index next)).
 assert(InvokeStep:SourceLiveMachine.Step T before invoked).
 { eapply SourceLiveMachine.get_call;[exact Program|exact At|exact Invoke]. }
 assert(InvokedAt:nth_error(SourceLiveMachine.refs field(SourceLiveMachine.live T invoked))index=Some mid).
 { unfold invoked;cbn[SourceLiveMachine.local SourceLiveMachine.changed SourceLiveMachine.live];eapply SourceLiveMachineStore.updated;exact At. }
 assert(InvokedGood:SourceLivePendingCoherence.Coherent T invoked)by(eapply SourceLiveCoherencePreservation.one;[exact InvokeStep|exact Coherent]).
 destruct(SourceLiveCoherentTicks.lift T mid events raw Ticks invoked field index InvokedGood InvokedAt)
 as(tickVisits & ended & TickRun & EndGood & EndAt & EndActors).
 assert(EndControl:SourceLiveMachine.actors T ended owner=SourceLiveMachine.Reading T field index next).
 { rewrite EndActors;unfold invoked;apply SourceLiveCommandHistory.local_same. }
 set(after:=SourceLiveMachine.local T ended owner(SourceLiveMachine.Running T(next(Some answer)))).
 assert(ReturnStep:SourceLiveMachine.Step T ended after).
 { eapply SourceLiveMachine.get_return;[exact EndControl|exact EndAt|exact Reply]. }
 assert(ReturnRun:SourceLiveMachine.Trace T ended[ended;after]after)by(eapply SourceLiveMachine.more;[exact ReturnStep|constructor]).
 destruct(SourceLiveCoherentTicks.append T invoked tickVisits ended TickRun[ended;after]after ReturnRun)as[visits Run].
 exists(before::visits),after,answer;split;[eapply SourceLiveMachine.more;[exact InvokeStep|exact Run]|].
 split;[unfold after;apply SourceLiveCommandHistory.local_same|split].
 - eapply SourceLiveCoherencePreservation.one;[exact ReturnStep|exact EndGood].
 - intros other Different;unfold after;rewrite SourceLiveCommandHistory.local_other by exact Different.
   rewrite EndActors;unfold invoked;rewrite SourceLiveCommandHistory.local_other by exact Different;reflexivity.
Qed.
Theorem load owner field index next before cell value:
 SourceLivePendingCoherence.Coherent T before->
 SourceLiveMachine.actors T before owner=SourceLiveMachine.Running T(SourceLiveCommands.Load field index next)->
 nth_error(SourceLiveMachine.refs field(SourceLiveMachine.live T before))index=Some cell->
 SourceTypedRefProtocol.Good value cell->
 exists visits after (answer:nat),SourceLiveMachine.Trace T before visits after /\
 SourceLiveMachine.actors T after owner=SourceLiveMachine.Running T(next answer) /\
 SourceLivePendingCoherence.Coherent T after /\
 (forall other,other<>owner->SourceLiveMachine.actors T after other=SourceLiveMachine.actors T before other).
Proof.
 intros Coherent Program At Good.
 pose proof(SourceLivePendingCoherence.running_available T before owner _ Coherent Program field index cell At)as Ready.
 destruct(SourceTypedRefGetCall.complete nat unit owner cell value Good Ready)as(events & raw & answer & Call & Bound & Available & Last).
 destruct Call as(mid & Invoke & Ticks & Reply).
 set(invoked:=SourceLiveMachine.local T(SourceLiveMachine.changed T before field index mid)owner(SourceLiveMachine.Loading T field index next)).
 assert(InvokeStep:SourceLiveMachine.Step T before invoked).
 { eapply SourceLiveMachine.load_call;[exact Program|exact At|exact Invoke]. }
 assert(InvokedAt:nth_error(SourceLiveMachine.refs field(SourceLiveMachine.live T invoked))index=Some mid).
 { unfold invoked;cbn[SourceLiveMachine.local SourceLiveMachine.changed SourceLiveMachine.live];eapply SourceLiveMachineStore.updated;exact At. }
 assert(InvokedGood:SourceLivePendingCoherence.Coherent T invoked)by(eapply SourceLiveCoherencePreservation.one;[exact InvokeStep|exact Coherent]).
 destruct(SourceLiveCoherentTicks.lift T mid events raw Ticks invoked field index InvokedGood InvokedAt)
 as(tickVisits & ended & TickRun & EndGood & EndAt & EndActors).
 assert(EndControl:SourceLiveMachine.actors T ended owner=SourceLiveMachine.Loading T field index next).
 { rewrite EndActors;unfold invoked;apply SourceLiveCommandHistory.local_same. }
 set(after:=SourceLiveMachine.local T ended owner(SourceLiveMachine.Running T(next answer))).
 assert(ReturnStep:SourceLiveMachine.Step T ended after).
 { eapply SourceLiveMachine.load_return;[exact EndControl|exact EndAt|exact Reply]. }
 assert(ReturnRun:SourceLiveMachine.Trace T ended[ended;after]after)by(eapply SourceLiveMachine.more;[exact ReturnStep|constructor]).
 destruct(SourceLiveCoherentTicks.append T invoked tickVisits ended TickRun[ended;after]after ReturnRun)as[visits Run].
 exists(before::visits),after,answer;split;[eapply SourceLiveMachine.more;[exact InvokeStep|exact Run]|].
 split;[unfold after;apply SourceLiveCommandHistory.local_same|split].
 - eapply SourceLiveCoherencePreservation.one;[exact ReturnStep|exact EndGood].
 - intros other Different;unfold after;rewrite SourceLiveCommandHistory.local_other by exact Different.
   rewrite EndActors;unfold invoked;rewrite SourceLiveCommandHistory.local_other by exact Different;reflexivity.
Qed.
Theorem store owner field index replacement next before cell value:
 SourceLivePendingCoherence.Coherent T before->
 SourceLiveMachine.actors T before owner=SourceLiveMachine.Running T(SourceLiveCommands.Store field index replacement next)->
 nth_error(SourceLiveMachine.refs field(SourceLiveMachine.live T before))index=Some cell->
 SourceTypedRefProtocol.Good value cell->
 exists visits after (answer:nat),SourceLiveMachine.Trace T before visits after /\
 SourceLiveMachine.actors T after owner=SourceLiveMachine.Running T(next) /\
 SourceLivePendingCoherence.Coherent T after /\
 (forall other,other<>owner->SourceLiveMachine.actors T after other=SourceLiveMachine.actors T before other).
Proof.
 intros Coherent Program At Good.
 pose proof(SourceLivePendingCoherence.running_available T before owner _ Coherent Program field index cell At)as Ready.
 destruct(SourceTypedRefSwapCall.complete nat unit owner replacement cell value Good Ready)as(events & raw & answer & Call & Bound & Available & Last).
 destruct Call as(mid & Invoke & Ticks & Stored & Reply).
 set(invoked:=SourceLiveMachine.local T(SourceLiveMachine.changed T before field index mid)owner(SourceLiveMachine.Writing T field index replacement next)).
 assert(InvokeStep:SourceLiveMachine.Step T before invoked).
 { eapply SourceLiveMachine.set_call;[exact Program|exact At|exact Invoke]. }
 assert(InvokedAt:nth_error(SourceLiveMachine.refs field(SourceLiveMachine.live T invoked))index=Some mid).
 { unfold invoked;cbn[SourceLiveMachine.local SourceLiveMachine.changed SourceLiveMachine.live];eapply SourceLiveMachineStore.updated;exact At. }
 assert(InvokedGood:SourceLivePendingCoherence.Coherent T invoked)by(eapply SourceLiveCoherencePreservation.one;[exact InvokeStep|exact Coherent]).
 destruct(SourceLiveCoherentTicks.lift T mid events raw Ticks invoked field index InvokedGood InvokedAt)
 as(tickVisits & ended & TickRun & EndGood & EndAt & EndActors).
 assert(EndControl:SourceLiveMachine.actors T ended owner=SourceLiveMachine.Writing T field index replacement next).
 { rewrite EndActors;unfold invoked;apply SourceLiveCommandHistory.local_same. }
 set(after:=SourceLiveMachine.local T ended owner(SourceLiveMachine.Running T(next))).
 assert(ReturnStep:SourceLiveMachine.Step T ended after).
 { eapply SourceLiveMachine.set_return;[exact EndControl|exact EndAt|exact Reply]. }
 assert(ReturnRun:SourceLiveMachine.Trace T ended[ended;after]after)by(eapply SourceLiveMachine.more;[exact ReturnStep|constructor]).
 destruct(SourceLiveCoherentTicks.append T invoked tickVisits ended TickRun[ended;after]after ReturnRun)as[visits Run].
 exists(before::visits),after,answer;split;[eapply SourceLiveMachine.more;[exact InvokeStep|exact Run]|].
 split;[unfold after;apply SourceLiveCommandHistory.local_same|split].
 - eapply SourceLiveCoherencePreservation.one;[exact ReturnStep|exact EndGood].
 - intros other Different;unfold after;rewrite SourceLiveCommandHistory.local_other by exact Different.
   rewrite EndActors;unfold invoked;rewrite SourceLiveCommandHistory.local_other by exact Different;reflexivity.
Qed.
End Result.
End SourceLiveCoherentCalls.
Print Assumptions SourceLiveCoherentCalls.get.
Print Assumptions SourceLiveCoherentCalls.store.
