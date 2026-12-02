(** Finite literal live-array stores at a full cell. Invocation, the
    actual atomic swap and return are separate live-machine instructions.
    Missing optional entries take the source no-op branch. This constructs
    a chosen schedule; progress with a foreign holder is a separate case. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceLiveMachine SourceLiveCommands SourceLiveReferenceArray SourceLiveReferenceWrites
 SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefGetCall SourceLiveCommandHistory ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceLiveMachineStore.
Lemma updated field s index old raw:
 nth_error(SourceLiveMachine.refs field s)index=Some old->nth_error(SourceLiveMachine.refs field(SourceLiveMachine.update field index s raw))index=Some raw.
Proof.
 intro At;assert(Inside:index<length(SourceLiveMachine.refs field s))by(apply nth_error_Some;rewrite At;discriminate).
 apply Nat.ltb_lt in Inside;destruct field;cbn[SourceLiveMachine.update SourceLiveMachine.replace SourceLiveMachine.refs SourceLiveReferenceWrites.current SourceLiveReferenceWrites.starts]in *;
 rewrite ExportRoundsSet.lookup,Nat.eqb_refl,Inside;reflexivity.
Qed.
Section Result.
Context(T:Type).
Theorem present owner field index value next before cell old:
 SourceLiveMachine.actors T before owner=SourceLiveMachine.Running T(SourceLiveCommands.Store field index value next)->
 nth_error(SourceLiveMachine.refs field(SourceLiveMachine.live T before))index=Some cell->SourceTypedRefProtocol.cell cell=Some old->SourceTypedRefGetCall.Available nat unit owner cell->
 exists visits after raw,
 SourceLiveMachine.Trace T before visits after /\ SourceLiveMachine.actors T after owner=SourceLiveMachine.Running T next /\
 nth_error(SourceLiveMachine.refs field(SourceLiveMachine.live T after))index=Some raw /\ SourceTypedRefProtocol.cell raw=Some value /\ SourceTypedRefProtocol.threads raw owner=SourceTypedRefProtocol.Returned(inl old) /\
 (forall other,other<>owner->SourceLiveMachine.actors T after other=SourceLiveMachine.actors T before other).
Proof.
 intros Program At Full Ready.
 set(waiting:=SourceTypedRefProtocol.update cell owner(SourceTypedRefProtocol.WaitingSwap value)).
 assert(Invoke:SourceTypedRefHistory.invoke nat unit owner(SourceTypedRefHistory.Swap value)cell=Some waiting).
 { unfold SourceTypedRefHistory.invoke;destruct Ready as[Idle|[answer Returned]];rewrite Idle||rewrite Returned;reflexivity. }
 set(raw:=@SourceTypedRefProtocol.mkState nat unit(Some value)(SourceTypedRefProtocol.replace(SourceTypedRefProtocol.threads waiting)owner(SourceTypedRefProtocol.Returned(inl old)))).
 assert(Swap:SourceTypedRefProtocol.tick owner waiting=Some(raw,SourceTypedRefProtocol.Swapped owner old value)).
 { unfold SourceTypedRefProtocol.tick,waiting;cbn[SourceTypedRefProtocol.update SourceTypedRefProtocol.threads SourceTypedRefProtocol.cell];rewrite SourceTypedRefProtocol.same,Full;reflexivity. }
 assert(Reply:SourceTypedRefProtocol.threads raw owner=SourceTypedRefProtocol.Returned(inl old))by(unfold raw;cbn[SourceTypedRefProtocol.threads];apply SourceTypedRefProtocol.same).
 set(invoked:=SourceLiveMachine.local T(SourceLiveMachine.changed T before field index waiting)owner(SourceLiveMachine.Writing T field index value next)).
 assert(InvokedAt:nth_error(SourceLiveMachine.refs field(SourceLiveMachine.live T invoked))index=Some waiting).
 { unfold invoked;cbn[SourceLiveMachine.local SourceLiveMachine.changed SourceLiveMachine.live];eapply updated;exact At. }
 assert(InvokedControl:SourceLiveMachine.actors T invoked owner=SourceLiveMachine.Writing T field index value next).
 { unfold invoked;apply SourceLiveCommandHistory.local_same. }
 set(swapped:=SourceLiveMachine.changed T invoked field index raw).
 assert(SwappedAt:nth_error(SourceLiveMachine.refs field(SourceLiveMachine.live T swapped))index=Some raw).
 { unfold swapped;cbn[SourceLiveMachine.changed SourceLiveMachine.live];eapply updated;exact InvokedAt. }
 set(after:=SourceLiveMachine.local T swapped owner(SourceLiveMachine.Running T next)).
 exists[before;invoked;swapped;after],after,raw;split.
 - eapply SourceLiveMachine.more;[eapply SourceLiveMachine.set_call;[exact Program|exact At|exact Invoke]|].
   eapply SourceLiveMachine.more;[eapply SourceLiveMachine.tick;[rewrite InvokedControl;split;reflexivity|exact InvokedAt|exact Swap]|].
   eapply SourceLiveMachine.more;[eapply SourceLiveMachine.set_return;[exact InvokedControl|exact SwappedAt|exact Reply]|constructor].
 - split;[unfold after;apply SourceLiveCommandHistory.local_same|split;[exact SwappedAt|split;[reflexivity|split;[exact Reply|]]]].
   intros other Different;unfold after;rewrite SourceLiveCommandHistory.local_other by exact Different.
   unfold swapped;cbn[SourceLiveMachine.changed SourceLiveMachine.actors];unfold invoked;rewrite SourceLiveCommandHistory.local_other by exact Different;reflexivity.
Qed.
Theorem missing owner field index value next before:
 SourceLiveMachine.actors T before owner=SourceLiveMachine.Running T(SourceLiveCommands.Store field index value next)->
 nth_error(SourceLiveMachine.refs field(SourceLiveMachine.live T before))index=None->
 SourceLiveMachine.Trace T before[before;SourceLiveMachine.local T before owner(SourceLiveMachine.Running T next)](SourceLiveMachine.local T before owner(SourceLiveMachine.Running T next)).
Proof. intros Program Missing;eapply SourceLiveMachine.more;[eapply SourceLiveMachine.set_missing;[exact Program|exact Missing]|constructor]. Qed.
End Result.
End SourceLiveMachineStore.
