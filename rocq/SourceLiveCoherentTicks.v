(** Lift an actual single-reference tick schedule into the shared live
    machine. Coherence supplies every selected or foreign actor's pending
    control; no extra schedule-readiness assumption is used. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceLivePendingCoherence SourceLiveCoherencePreservation
 SourceLiveMachine SourceLiveMachineStore SourceTypedRefProtocol SourceTypedRefTickRuns.
Import ListNotations.
Unset Implicit Arguments.
Module SourceLiveCoherentTicks.
Section Result.
Context(T:Type).
Lemma append before first mid:SourceLiveMachine.Trace T before first mid->forall second after,
 SourceLiveMachine.Trace T mid second after->exists visits,SourceLiveMachine.Trace T before visits after.
Proof.
 intro First;induction First;intros second last Tail.
 - exists second;exact Tail.
 - destruct(IHFirst second last Tail)as[joined Run];exists(s::joined);eapply SourceLiveMachine.more;[exact H|exact Run].
Qed.
Theorem lift cell events out:SourceTypedRefTickRuns.Runs nat unit cell events out->
 forall before field index,
 SourceLivePendingCoherence.Coherent T before->
 nth_error(SourceLiveMachine.refs field(SourceLiveMachine.live T before))index=Some cell->
 exists visits after,SourceLiveMachine.Trace T before visits after /\
 SourceLivePendingCoherence.Coherent T after /\
 nth_error(SourceLiveMachine.refs field(SourceLiveMachine.live T after))index=Some out /\
 SourceLiveMachine.actors T after=SourceLiveMachine.actors T before.
Proof.
 intro Ticks;induction Ticks as[cell|cell caller event mid events out First Rest IH];intros before field index Good At.
 - exists[before],before;split;[constructor|split;[exact Good|split;[exact At|reflexivity]]].
 - set(next:=SourceLiveMachine.changed T before field index mid).
   assert(Actual:SourceLiveMachine.Step T before next).
   { eapply SourceLiveMachine.tick;[apply Good with(cell:=cell);[exact At|eapply SourceLivePendingCoherence.tick_busy;exact First]|exact At|exact First]. }
   assert(NextGood:SourceLivePendingCoherence.Coherent T next)by(eapply SourceLiveCoherencePreservation.one;[exact Actual|exact Good]).
   assert(NextAt:nth_error(SourceLiveMachine.refs field(SourceLiveMachine.live T next))index=Some mid).
   { unfold next;cbn[SourceLiveMachine.changed SourceLiveMachine.live];eapply SourceLiveMachineStore.updated;exact At. }
   destruct(IH next field index NextGood NextAt)as(visits & after & Run & Last & Lookup & Actors).
   exists(before::visits),after;split;[eapply SourceLiveMachine.more;[exact Actual|exact Run]|split;[exact Last|split;[exact Lookup|exact Actors]]].
Qed.
End Result.
End SourceLiveCoherentTicks.
Print Assumptions SourceLiveCoherentTicks.lift.
