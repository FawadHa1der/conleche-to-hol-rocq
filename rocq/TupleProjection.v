(** Projection of a squashed index tower is valid exactly when its fields
    are propositions. Positive index universes preserve arbitrary fields.
    Payload and index universes remain independent throughout. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge TupleTower HoleMono.
Import ListNotations.
Unset Implicit Arguments.
Module TupleProjection.
Section Projection.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Local Notation "x ∈ y":=(P.mem C x y)(at level 50).
Lemma fits_prop_values:forall n(t:@TupleTowers.TeleS V n)xs,
  TupleTowers.PropS C M t->TupleTowers.FitsS C t xs->xs=repeat(P.pt C M)n.
Proof.
  intros n t;induction t;intros[|x xs]hp hx;cbn[TupleTowers.PropS TupleTowers.FitsS]in *;try contradiction;[reflexivity|].
  destruct hp as[ha hp],hx as[hx hxs].
  assert(he:x=P.pt C M)by(exact(proj1(P.mem_prop M H v)ha x hx)).
  simpl;f_equal;[exact he|exact(H0 x xs(hp x hx)hxs)].
Qed.
Theorem projList_tupW:forall w n(t:@TupleTowers.TeleS V n)xs,
  (w=0->TupleTowers.PropS C M t)->TupleTowers.FitsS C t xs->
  TupleTowers.projList C M n(TupleTowers.tupW C M w xs)=xs.
Proof.
  intros[|w]n t xs hp hx.
  - cbn[TupleTowers.tupW];rewrite(TupleTowers.projList_pt C M H),fits_prop_values with(t:=t)by auto;reflexivity.
  - cbn[TupleTowers.tupW];rewrite <-(TupleTowers.fitsS_length C n t xs hx);apply(TupleTowers.projList_mkTower C M H).
Qed.
Theorem projection_fits:forall w n(t:@TupleTowers.TeleS V n)z,
  (w=0->TupleTowers.PropS C M t)->z ∈ TupleTowers.towerSet C M w t->
  TupleTowers.FitsS C t(TupleTowers.projList C M n z) /\
  z=TupleTowers.tupW C M w(TupleTowers.projList C M n z).
Proof.
  intros w n t z hp hz;apply(TupleTowers.towerSet_members C M H)in hz as[xs[hxs ->]].
  rewrite(projList_tupW w n t xs hp hxs);auto.
Qed.
Theorem tupW_inj:forall w n(t:@TupleTowers.TeleS V n)xs ys,
  (w=0->TupleTowers.PropS C M t)->TupleTowers.FitsS C t xs->TupleTowers.FitsS C t ys->
  TupleTowers.tupW C M w xs=TupleTowers.tupW C M w ys->xs=ys.
Proof.
  intros w n t xs ys hp hx hy he;rewrite <-(projList_tupW w n t xs hp hx),<-(projList_tupW w n t ys hp hy),he;reflexivity.
Qed.
End Projection.
End TupleProjection.
Print Assumptions TupleProjection.projection_fits.
