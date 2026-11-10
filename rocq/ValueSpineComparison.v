(** Weak source comparisons determine the value of a graded application
    when both results are nonpoint. Shared typed domains recover equality
    of proof arguments as well; argument nonpointness is not assumed. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory SpineModel SourceComparisonValues.
Import ListNotations.
Unset Implicit Arguments.
Module ValueSpineComparison.
Section Values.
Context{V:Type}{ST:SetTheory V}.
Lemma slot:forall f a xs,SpineModel.Slots f(a::xs)->SpineModel.apps f(a::xs)<>pt->
  exists A B,f ∈ˢ piSet A B /\a ∈ˢ A /\IsTy A /\SpineModel.Slots(app f a)xs.
Proof.
  intros f a xs hs hn;inversion hs as[|f' a' xs' p A B hf ha hp hA hxs];subst.
  destruct p.
  - exfalso;apply(@SpineModel.apps_ne_pt V ST f(a::xs)hn);exact(eq_pt_of_mem_piR_true hf).
  - exists A,B;split;[exact hf|split;[exact ha|split;[exact(hA eq_refl)|exact hxs]]].
Qed.
Theorem applications:forall xs ys,Forall2 SourceComparisonValues.WeakEq xs ys->forall f g,
  SourceComparisonValues.WeakEq f g->SpineModel.Slots f xs->SpineModel.Slots g ys->
  SourceComparisonValues.WeakEq(SpineModel.apps f xs)(SpineModel.apps g ys).
Proof.
  intros xs ys he;induction he as[|a b xs ys hab hrest ih];intros f g hfg hs ht hn hm.
  - exact(hfg hn hm).
  - assert(hsame:f=g)by(exact(hfg(@SpineModel.apps_ne_pt V ST f(a::xs)hn)(@SpineModel.apps_ne_pt V ST g(b::ys)hm)));subst g.
    destruct(slot f a xs hs hn)as[A[B[hf[ha[hA hxs]]]]].
    destruct(slot f b ys ht hm)as[A'[B'[hg[hb[hB hys]]]]].
    pose proof(piSet_dom_unique hf hg)as hdom;rewrite <-hdom in hb.
    assert(hab':a=b)by(exact(IsTy_eq_of_ne_pt hA ha hb hab));subst b.
    exact(ih(app f a)(app f a)(fun _ _=>eq_refl)hxs hys hn hm).
Qed.
End Values.
End ValueSpineComparison.
Print Assumptions ValueSpineComparison.applications.
