(** Reached-group holes are inserted before the old source frame. The
    exact finite parameter positions therefore read only old parameters,
    independently of all candidate tuple and auxiliary-hole values. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Semantics HoleMono NestedHoleRelation TelescopeMaskedBounds.
Unset Implicit Arguments.
Module NestedParameterFrame.
Section Frame.
Context{V:Type}.
Theorem cons:forall b np(xs ys:list V)(rho rho':nat->V),np<=b->length xs=length ys->
  (forall i,TelescopeMaskedBounds.ParamPos b np i->rho i=rho' i)->
  forall i,TelescopeMaskedBounds.ParamPos(b+length xs)np i->
    HoleMonotonicity.consList xs rho i=HoleMonotonicity.consList ys rho' i.
Proof.
  intros b np xs ys rho rho' parameters count agree i[inside selected].
  assert(outside:length xs<=i)by lia.
  rewrite!NestedHoleRelation.cons_after by lia;rewrite <-count;apply agree.
  unfold TelescopeMaskedBounds.ParamPos;split;lia.
Qed.
Theorem independent:forall b np(xs ys:list V)(rho:nat->V),np<=b->length xs=length ys->
  forall i,TelescopeMaskedBounds.ParamPos(b+length xs)np i->
    HoleMonotonicity.consList xs rho i=HoleMonotonicity.consList ys rho i.
Proof. intros b np xs ys rho parameters count;apply cons;[exact parameters|exact count|reflexivity]. Qed.
End Frame.
End NestedParameterFrame.
Print Assumptions NestedParameterFrame.cons.
