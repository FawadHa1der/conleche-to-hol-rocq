(** Exact finite row correspondence for the data extracted from the full
    positivity derivation. No restriction on nested field kinds is used. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity NestedRootData.
Import ListNotations.
Unset Implicit Arguments.
Module NestedDataRows.
Lemma nth_pair:forall A B (R:A->B->Prop) xs ys,Forall2 R xs ys->
  forall i y,nth_error ys i=Some y->exists x,nth_error xs i=Some x /\R x y.
Proof.
  intros A B R xs ys matching;induction matching;intros [|i] z selected;try discriminate.
  - inversion selected;subst;exists x;auto.
  - destruct(IHmatching i z selected)as[a[selectedX related]];exists a;auto.
Qed.
Lemma forward:forall A B (R:A->B->Prop) xs ys,Forall2 R xs ys->
  forall i x,nth_error xs i=Some x->exists y,nth_error ys i=Some y /\R x y.
Proof.
  intros A B R xs ys matching;induction matching;intros [|i] z selected;try discriminate.
  - inversion selected;subst;exists y;auto.
  - destruct(IHmatching i z selected)as[a[selectedX related]];exists a;auto.
Qed.
Theorem datum:forall ops env ctx holes ctors data,
  Forall2(Forall2(NestedRootData.Matches ops env ctx holes))ctors data->
  forall m d,In d(nth m data[])->exists cs j cv nf,
  nth_error ctors m=Some cs /\nth_error cs j=Some(cv,nf) /\
  NestedRootData.Matches ops env ctx holes(cv,nf)d.
Proof.
  intros ops env ctx holes ctors data matching m d inside.
  destruct(nth_error data m)as[row|]eqn:selected.
  - rewrite(nth_error_nth _ _ [] selected)in inside.
    destruct(nth_pair _ _ _ _ _ matching m row selected)as[cs[selectedX related]].
    apply In_nth_error in inside as[j jd].
    destruct(nth_pair _ _ _ _ _ related j d jd)as[[cv nf][jc rd]].
    exists cs,j,cv,nf;auto.
  - apply nth_error_None in selected;rewrite nth_overflow in inside by exact selected;contradiction.
Qed.
End NestedDataRows.
Print Assumptions NestedDataRows.datum.
