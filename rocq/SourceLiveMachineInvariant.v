(** Every live-machine effect is an actual reference protocol step.
    The two array lengths are fixed throughout arbitrary interleavings,
    and their stored-or-owned values retain the reference invariant. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceLiveMachine SourceLiveCommands SourceLiveReferenceWrites SourceLiveReferenceArray
 SourceTypedRefProtocol SourceTypedRefHistory SourcePoolLive ExportRoundsSet.
Unset Implicit Arguments.
Module SourceLiveMachineInvariant.
Module M:=SourceLiveMachine.
Module W:=SourceLiveReferenceWrites.
Module A:=SourceLiveReferenceArray.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module L:=SourcePoolLive.
Inductive Effect:W.State->W.State->Prop:=
 |unchanged:forall s,Effect s s
 |changed:forall s field index cell out event,nth_error(M.refs field s)index=Some cell->
   H.Step nat unit cell event out->Effect s(M.update field index s out).
Theorem actual T before after:M.Step T before after->Effect(M.live T before)(M.live T after).
Proof.
 intro Step;destruct Step;cbn[M.local M.changed M.live];try apply unchanged.
 - eapply changed;[exact H0|eapply H.call;exact H1].
 - eapply changed;[exact H0|eapply H.call;exact H1].
 - eapply changed;[exact H0|eapply H.call;exact H1].
 - eapply changed;[exact H0|eapply H.advance;exact H1].
Qed.
Theorem lengths before after:Effect before after->
 length(W.current after)=length(W.current before) /\ length(W.starts after)=length(W.starts before).
Proof.
 intro Step;destruct Step;[split;reflexivity|].
 destruct field;cbn[M.update M.replace M.refs W.current W.starts];split;try reflexivity;apply ExportRoundsSet.size.
Qed.
Theorem valid before after:Effect before after->forall values,W.Model values before->exists next,W.Model next after.
Proof.
 intro Step;destruct Step as[s|s field index cell out event At Step];intros values Model.
 - exists values;exact Model.
 - destruct Model as[Current Start];destruct field.
   + destruct(A.selected(L.current values)(W.current s)Current index cell At)as[value[Value Good]].
     destruct(H.step_refinement nat unit value cell event out Step Good)as[next[Observed After]].
     exists(L.mkLive(ExportRoundsSet.set nat(L.current values)index next)(L.starts values));split.
     * apply A.replaced;assumption.
     * exact Start.
   + destruct(A.selected(L.starts values)(W.starts s)Start index cell At)as[value[Value Good]].
     destruct(H.step_refinement nat unit value cell event out Step Good)as[next[Observed After]].
     exists(L.mkLive(L.current values)(ExportRoundsSet.set nat(L.starts values)index next));split.
     * exact Current.
     * apply A.replaced;assumption.
Qed.
Theorem trace T before visits after:M.Trace T before visits after->forall values,
 W.Model values(M.live T before)->exists next,W.Model next(M.live T after) /\
 length(W.current(M.live T after))=length(W.current(M.live T before)) /\
 length(W.starts(M.live T after))=length(W.starts(M.live T before)).
Proof.
 intro Run;induction Run as[s|s mid visits out Step Rest IH];intros values Model.
 - exists values;split;[exact Model|split;reflexivity].
 - pose proof(actual T s mid Step)as Actual.
   destruct(valid _ _ Actual values Model)as[next Good].
   destruct(IH next Good)as[last[Last[Current Start]]].
   destruct(lengths _ _ Actual)as[First Second].
   exists last;split;[exact Last|split;congruence].
Qed.
Theorem trace_sizes T before visits after:M.Trace T before visits after->
 length(W.current(M.live T after))=length(W.current(M.live T before)) /\
 length(W.starts(M.live T after))=length(W.starts(M.live T before)).
Proof.
 intro Run;induction Run as[s|s mid visits out Step Rest IH].
 - split;reflexivity.
 - destruct(lengths _ _(actual T s mid Step))as[Current Start];destruct IH;split;congruence.
Qed.
End SourceLiveMachineInvariant.
