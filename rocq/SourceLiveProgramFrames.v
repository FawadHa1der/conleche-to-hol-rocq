(** Finite literal live execution retains every other actor's residual
    program. Foreign holders advance only reference ticks; their source
    return instructions remain pending for their own task to consume. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceLiveMachine SourceLiveCommands SourceLiveProgramBounds
 SourceLivePendingCoherence SourceLiveCoherencePreservation SourceLiveCoherentTicks SourceLiveCoherentCalls
 SourceLiveMachineInvariant SourceLiveReferenceWrites SourceLiveReferenceArray SourceLiveCommandHistory SourceTypedRefProtocol SourcePoolLive.
Import ListNotations.
Unset Implicit Arguments.
Module SourceLiveProgramFrames.
Section Result.
Context(T:Type).
Definition Prepared current starts(s:SourceLiveMachine.State T):=
 SourceLivePendingCoherence.Coherent T s /\
 (exists values,SourceLiveReferenceWrites.Model values(SourceLiveMachine.live T s)) /\
 length(SourceLiveReferenceWrites.current(SourceLiveMachine.live T s))=current /\
 length(SourceLiveReferenceWrites.starts(SourceLiveMachine.live T s))=starts.
Lemma prepared_trace current starts before visits after:
 SourceLiveMachine.Trace T before visits after->Prepared current starts before->Prepared current starts after.
Proof.
 intros Run(Coherent & [values Model] & Current & Start).
 destruct(SourceLiveMachineInvariant.trace T before visits after Run values Model)as(last & Last & CurSize & StartSize).
 split;[eapply SourceLiveCoherencePreservation.trace;[exact Run|exact Coherent]|split;[exists last;exact Last|split;congruence]].
Qed.
Lemma selected current starts before field index cell:Prepared current starts before->
 nth_error(SourceLiveMachine.refs field(SourceLiveMachine.live T before))index=Some cell->
 exists value,SourceTypedRefProtocol.Good value cell.
Proof.
 intros(_ & [values [Current Start]] & _)At;destruct field.
 - destruct(SourceLiveReferenceArray.selected _ _ Current index cell At)as[value[_ Good]];exists value;exact Good.
 - destruct(SourceLiveReferenceArray.selected _ _ Start index cell At)as[value[_ Good]];exists value;exact Good.
Qed.
Definition Completes owner current starts(program:SourceLiveCommands.Program T):=forall before,
 Prepared current starts before->SourceLiveMachine.actors T before owner=SourceLiveMachine.Running T program->
 exists visits after value,SourceLiveMachine.Trace T before visits after /\
 SourceLiveMachine.actors T after owner=SourceLiveMachine.Running T(SourceLiveCommands.Return value) /\
 (forall other,other<>owner->SourceLiveMachine.actors T after other=SourceLiveMachine.actors T before other).
Lemma continue owner current starts next before prefix mid:
 Prepared current starts before->SourceLiveMachine.Trace T before prefix mid->
 SourceLiveMachine.actors T mid owner=SourceLiveMachine.Running T next->
 (forall other,other<>owner->SourceLiveMachine.actors T mid other=SourceLiveMachine.actors T before other)->
 Completes owner current starts next->
 exists visits after value,SourceLiveMachine.Trace T before visits after /\
 SourceLiveMachine.actors T after owner=SourceLiveMachine.Running T(SourceLiveCommands.Return value) /\
 (forall other,other<>owner->SourceLiveMachine.actors T after other=SourceLiveMachine.actors T before other).
Proof.
 intros Good Run Control Others Tail.
 destruct(Tail mid(prepared_trace current starts before prefix mid Run Good)Control)as(visits & after & value & Rest & Returned & LastOthers).
 destruct(SourceLiveCoherentTicks.append T before prefix mid Run visits after Rest)as[all Actual];exists all,after,value;split;[exact Actual|split;[exact Returned|intros other Different;rewrite LastOthers by exact Different;apply Others;exact Different]].
Qed.
Theorem complete owner current starts program:SourceLiveProgramBounds.Bounded T current starts program->Completes owner current starts program.
Proof.
 induction program as[value|field index next IH|field index next IH|field index replacement next IH];cbn[SourceLiveProgramBounds.Bounded];intro Bound;intros before PreparedState Program.
 - exists[before],before,value;split;[constructor|split;[exact Program|intros;reflexivity]].
 - destruct(nth_error(SourceLiveMachine.refs field(SourceLiveMachine.live T before))index)as[cell|]eqn:At.
   + destruct(selected current starts before field index cell PreparedState At)as[value Good].
     destruct(SourceLiveCoherentCalls.get T owner field index next before cell value(proj1 PreparedState)Program At Good)as(visits & mid & answer & Run & Control & Coherent & Others).
     eapply continue;[exact PreparedState|exact Run|exact Control|exact Others|apply IH;apply Bound].
   + set(mid:=SourceLiveMachine.local T before owner(SourceLiveMachine.Running T(next None))).
     assert(Run:SourceLiveMachine.Trace T before[before;mid]mid)by(eapply SourceLiveMachine.more;[eapply SourceLiveMachine.get_missing;[exact Program|exact At]|constructor]).
     eapply continue;[exact PreparedState|exact Run|unfold mid;apply SourceLiveCommandHistory.local_same|intros other Different;unfold mid;apply SourceLiveCommandHistory.local_other;exact Different|apply IH;apply Bound].
 - destruct Bound as[Inside Following].
   assert(ActualInside:index<length(SourceLiveMachine.refs field(SourceLiveMachine.live T before))).
   { destruct PreparedState as(_ & _ & Current & Start);destruct field;cbn[SourceLiveMachine.refs SourceLiveProgramBounds.size]in *;rewrite Current||rewrite Start;exact Inside. }
   destruct(nth_error(SourceLiveMachine.refs field(SourceLiveMachine.live T before))index)as[cell|]eqn:At.
   + destruct(selected current starts before field index cell PreparedState At)as[value Good].
     destruct(SourceLiveCoherentCalls.load T owner field index next before cell value(proj1 PreparedState)Program At Good)as(visits & mid & answer & Run & Control & Coherent & Others).
     eapply continue;[exact PreparedState|exact Run|exact Control|exact Others|apply IH;apply Following].
   + apply nth_error_None in At;exfalso;exact(Nat.lt_irrefl index(Nat.lt_le_trans _ _ _ ActualInside At)).
 - destruct(nth_error(SourceLiveMachine.refs field(SourceLiveMachine.live T before))index)as[cell|]eqn:At.
   + destruct(selected current starts before field index cell PreparedState At)as[value Good].
     destruct(SourceLiveCoherentCalls.store T owner field index replacement next before cell value(proj1 PreparedState)Program At Good)as(visits & mid & answer & Run & Control & Coherent & Others).
     eapply continue;[exact PreparedState|exact Run|exact Control|exact Others|apply IH;exact Bound].
   + set(mid:=SourceLiveMachine.local T before owner(SourceLiveMachine.Running T next)).
     assert(Run:SourceLiveMachine.Trace T before[before;mid]mid)by(eapply SourceLiveMachine.more;[eapply SourceLiveMachine.set_missing;[exact Program|exact At]|constructor]).
     eapply continue;[exact PreparedState|exact Run|unfold mid;apply SourceLiveCommandHistory.local_same|intros other Different;unfold mid;apply SourceLiveCommandHistory.local_other;exact Different|apply IH;exact Bound].
Qed.
End Result.
End SourceLiveProgramFrames.
Print Assumptions SourceLiveProgramFrames.complete.
