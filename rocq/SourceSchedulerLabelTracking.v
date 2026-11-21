(** Active call labels follow the actual take/put phases. In particular,
    every modify release has a live invocation label, even when other
    workers' get and modify calls overlap it. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefHistory SourceSchedulerLabelledRef.
Unset Implicit Arguments.
Module SourceSchedulerLabelTracking.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module L:=SourceSchedulerLabelledRef.
Definition active(phase:P.Phase nat nat):=match phase with P.WaitingModify _|P.HeldModify _ _=>true|_=>false end.
Definition present(label:option nat):=match label with Some _=>true|None=>false end.
Definition Track(ref:P.State nat nat)(labels:nat->option nat):=forall owner,active(P.threads ref owner)=present(labels owner).
Definition Valid(s:L.State):=Track(L.reference s)(L.pending s).
Lemma absent label:false=present label->label=None.
Proof. destruct label;[discriminate|reflexivity]. Qed.
Lemma exists_label label:true=present label->exists token,label=Some token.
Proof. destruct label as[token|];[intro;exists token;reflexivity|discriminate]. Qed.
Lemma updated ref labels owner phase token cell:Track ref labels->active phase=present token->
 Track(P.mkState cell(P.replace(P.threads ref)owner phase))(L.replace labels owner token).
Proof.
 intros Before Current j;cbn[P.threads];destruct(Nat.eq_dec j owner)as[->|Different].
 - rewrite P.same,L.same;exact Current.
 - rewrite P.other,L.other by exact Different;apply Before.
Qed.
Lemma unchanged ref labels owner phase cell:Track ref labels->active phase=present(labels owner)->
 Track(P.mkState cell(P.replace(P.threads ref)owner phase))labels.
Proof.
 intros Before Current j;cbn[P.threads];destruct(Nat.eq_dec j owner)as[->|Different].
 - rewrite P.same;exact Current.
 - rewrite P.other by exact Different;apply Before.
Qed.
Theorem invoked s owner token out:Valid s->L.invoke owner token s=Some out->
 Valid out /\ L.pending s owner=None.
Proof.
 intros Before Run;pose proof(Before owner)as Current.
 unfold L.invoke,H.invoke in Run;destruct(P.threads(L.reference s)owner)eqn:Phase;try discriminate;
 injection Run as Equal;subst out;split.
 - unfold Valid,L.called;cbn[L.reference L.pending];unfold P.update;apply updated;[exact Before|destruct token;reflexivity].
 - apply absent;exact Current.
 - unfold Valid,L.called;cbn[L.reference L.pending];unfold P.update;apply updated;[exact Before|destruct token;reflexivity].
 - apply absent;exact Current.
Qed.
Theorem tick ref labels owner next event:Track ref labels->P.tick owner ref=Some(next,event)->
 match event with
 |P.Modify who _ _ _=>Track next(L.replace labels who None) /\ exists token,labels who=Some token
 |_=>Track next labels end.
Proof.
 intros Before Run;pose proof(Before owner)as Current;unfold P.tick in Run.
 destruct(P.threads ref owner)as[| |f|v duplicated|f v|answer|value]eqn:Phase;try discriminate.
 - destruct(P.cell ref)as[v|];injection Run as Equal Event;subst next event;[|exact Before].
   apply unchanged;[exact Before|exact Current].
 - destruct(P.cell ref)as[v|];injection Run as Equal Event;subst next event;[|exact Before].
   apply unchanged;[exact Before|exact Current].
 - destruct duplicated;injection Run as Equal Event;subst next event;unfold P.update;
   apply unchanged;[exact Before|exact Current|exact Before|exact Current].
 - injection Run as Equal Event;subst next event;split.
   + apply updated;[exact Before|reflexivity].
   + apply exists_label;exact Current.
 - destruct(P.cell ref)as[v|];injection Run as Equal Event;subst next event;[|exact Before].
   apply unchanged;[exact Before|exact Current].
Qed.
Theorem advanced s owner out event:Valid s->L.advance owner s=Some(out,event)->Valid out.
Proof.
 intros Before Run;unfold L.advance in Run.
 destruct(P.tick owner(L.reference s))as[[raw ev]|]eqn:Tick;[|discriminate].
 pose proof(tick(L.reference s)(L.pending s)owner raw ev Before Tick)as Tracked.
 injection Run as Equal Event;subst out event;destruct ev;unfold Valid;cbn[L.unchanged L.released L.reference L.pending];exact Tracked||exact(proj1 Tracked).
Qed.
Theorem modify_label s owner raw who old answer next:Valid s->
 P.tick owner(L.reference s)=Some(raw,P.Modify who old answer next)->
 exists token,L.pending s who=Some token.
Proof. intros Before Run;exact(proj2(tick _ _ _ _ _ Before Run)). Qed.
Theorem step s event out:Valid s->L.Step s event out->Valid out.
Proof.
 intros Before Run;destruct Run as[s owner token out Call|s owner event out Tick].
 - exact(proj1(invoked _ _ _ _ Before Call)).
 - eapply advanced;eassumption.
Qed.
Theorem initialized count:Valid(L.initial count).
Proof. intro;reflexivity. Qed.
End SourceSchedulerLabelTracking.
Print Assumptions SourceSchedulerLabelTracking.modify_label.
