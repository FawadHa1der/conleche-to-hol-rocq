(** Proof-valued majors can be replaced by a certified inhabitant of the
    same proposition even when the full recursor result is nonpoint.
    This is the value-level bridge for singleton elimination. It does not
    claim that point-conditional normalization preserves a proof major;
    the replacement's membership must come from the actual fire checks. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory SpineModel.
Import ListNotations.
Unset Implicit Arguments.
Module PropMajor.
Section Replacement.
Context{V:Type}{ST:SetTheory V}.
Lemma slots_suffix:forall xs ys f,SpineModel.Slots f(xs++ys)->
  SpineModel.Slots(SpineModel.apps f xs)ys.
Proof.
  induction xs as[|x xs ih];intros ys f hs;[exact hs|].
  inversion hs;subst;apply ih;assumption.
Qed.
Theorem replacement:forall f xs a b A B,
  SpineModel.Slots f(xs++[a])->SpineModel.apps f(xs++[a])<>pt->
  SpineModel.apps f xs ∈ˢ piV A B->A ∈ˢ univ 0->b ∈ˢ A->
  a=b /\SpineModel.Slots f(xs++[b]) /\
  SpineModel.apps f(xs++[a])=SpineModel.apps f(xs++[b]).
Proof.
  intros f xs a b A B hs hn hf hA hb.
  pose proof(slots_suffix xs[a]f hs)as hlast.
  rewrite SpineModel.apps_append in hn.
  destruct(@SpineModel.slots_typed_cons V ST(SpineModel.apps f xs)a[] A B hlast hn hf)as[ha rest].
  assert(he:a=b).
  { rewrite(eq_pt_of_mem_univ_zero hA ha),(eq_pt_of_mem_univ_zero hA hb);reflexivity. }
  subst b;split;[reflexivity|split;[exact hs|reflexivity]].
Qed.
End Replacement.
End PropMajor.
Print Assumptions PropMajor.replacement.
