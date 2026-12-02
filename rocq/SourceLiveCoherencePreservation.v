(** Every actual live instruction preserves the connection between pending
    reference phases and actor control, including interleaved foreign ticks. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceLivePendingCoherence SourceLiveMachine SourceLiveCommands
 SourceLiveCommandHistory SourceTypedRefProtocol SourceTypedRefThreadFrames SourceTypedRefHistory.
Unset Implicit Arguments.
Module SourceLiveCoherencePreservation.
Section Result.
Context(T:Type).
Lemma invoked s owner program field index cell out op next:
 SourceLivePendingCoherence.Coherent T s->
 SourceLiveMachine.actors T s owner=SourceLiveMachine.Running T program->
 nth_error(SourceLiveMachine.refs field(SourceLiveMachine.live T s))index=Some cell->
 SourceTypedRefHistory.invoke nat unit owner op cell=Some out->
 SourceLiveMachine.pending T next field index->
 SourceLivePendingCoherence.Coherent T(SourceLiveMachine.local T(SourceLiveMachine.changed T s field index out)owner next).
Proof.
 intros Good Running At Invoke Pending.
 change(SourceLivePendingCoherence.Coherent T(SourceLiveMachine.changed T(SourceLiveMachine.local T s owner next)field index out)).
 apply SourceLivePendingCoherence.changed_by with(owner:=owner)(old:=cell).
 - eapply SourceLivePendingCoherence.enter;[exact Good|exact Running].
 - exact At.
 - rewrite SourceLiveCommandHistory.local_same;exact Pending.
 - intros who Different;eapply SourceTypedRefThreadFrames.invoke_other;[exact Invoke|exact Different].
Qed.
Theorem one before after:SourceLiveMachine.Step T before after->
 SourceLivePendingCoherence.Coherent T before->SourceLivePendingCoherence.Coherent T after.
Proof.
 intro Step;destruct Step;intro Good.
 - eapply SourceLivePendingCoherence.enter;[exact Good|exact H].
 - eapply invoked;[exact Good|exact H|exact H0|exact H1|split;reflexivity].
 - eapply SourceLivePendingCoherence.returned;[exact Good|rewrite H;split;reflexivity|exact H0|exact H1].
 - eapply invoked;[exact Good|exact H|exact H0|exact H1|split;reflexivity].
 - eapply SourceLivePendingCoherence.returned;[exact Good|rewrite H;split;reflexivity|exact H0|exact H1].
 - eapply SourceLivePendingCoherence.enter;[exact Good|exact H].
 - eapply invoked;[exact Good|exact H|exact H0|exact H1|split;reflexivity].
 - eapply SourceLivePendingCoherence.returned;[exact Good|rewrite H;split;reflexivity|exact H0|exact H1].
 - apply SourceLivePendingCoherence.changed_by with(owner:=owner)(old:=cell);[exact Good|exact H0|exact H|].
   intros who Different;eapply SourceTypedRefThreadFrames.tick_other;[exact H1|exact Different].
Qed.
Theorem trace before visits after:SourceLiveMachine.Trace T before visits after->
 SourceLivePendingCoherence.Coherent T before->SourceLivePendingCoherence.Coherent T after.
Proof. intro Run;induction Run;intro Good;[exact Good|apply IHRun;eapply one;[exact H|exact Good]]. Qed.
End Result.
End SourceLiveCoherencePreservation.
Print Assumptions SourceLiveCoherencePreservation.trace.
