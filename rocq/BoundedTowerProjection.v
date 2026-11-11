(** Bounded dependent index towers retain their components even at level
    zero: the universe bound forces every squashed component to be pt. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge TupleTower.
Import ListNotations.
Unset Implicit Arguments.
Module BoundedTowerProjection.
Module T:=TupleTowers.
Section Towers.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Lemma zero_components:forall n(t:@T.TeleS V n)xs,T.BoundS C M 0 t->T.FitsS C t xs->
  Forall(fun x=>x=P.pt C M)xs.
Proof.
  intros n t;induction t;intros[|x xs]bound fit;cbn[T.BoundS T.FitsS]in *;try contradiction;[constructor|].
  destruct bound as[ha hb],fit as[hx ht];constructor.
  - exact(proj1(P.mem_prop M H v)ha x hx).
  - exact(H0 x xs(hb x hx)ht).
Qed.
Lemma projection:forall w n(t:@T.TeleS V n)xs,T.BoundS C M w t->T.FitsS C t xs->forall i x,
  nth_error xs i=Some x->T.projS C M i(T.tupW C M w xs)=x.
Proof.
  intros[|w]n t xs bound fit i x hn.
  - change(T.projS C M i(P.pt C M)=x);rewrite(T.projS_pt C M H).
    symmetry;apply(proj1(Forall_forall _ _)(zero_components n t xs bound fit)x);eapply nth_error_In;exact hn.
  - exact(T.projS_mkTower C M H xs i x hn).
Qed.
Lemma projected_list:forall xs ys,
  length xs=length ys->
  (forall i x,nth_error xs i=Some x->x=T.projS C M i(T.mkTower C M ys))->xs=ys.
Proof.
  induction xs as[|x xs ih];intros[|y ys]len same;cbn[length]in len;try discriminate;[reflexivity|].
  assert(head:x=y).
  { specialize(same 0 x eq_refl);cbn[T.projS T.mkTower]in same;rewrite(P.sfst_kpair M H)in same;exact same. }
  subst y;f_equal;apply ih;[lia|].
  intros i a hn;specialize(same(S i)a hn);cbn[T.projS T.mkTower]in same;rewrite(P.ssnd_kpair M H)in same;exact same.
Qed.
Theorem equality:forall w n(t:@T.TeleS V n)xs z,
  T.BoundS C M w t->T.FitsS C t xs->P.mem C z(T.towerSet C M w t)->
  (T.tupW C M w xs=z<->forall i x,nth_error xs i=Some x->x=T.projS C M i z).
Proof.
  intros w n t xs z bound fit hz;split.
  - intros <- i x hn;symmetry;exact(projection w n t xs bound fit i x hn).
  - intro same;destruct w as[|w].
    + symmetry;exact(proj1(T.towerSet_zero_elim C M H n t z hz)).
    + destruct(T.towerSet_elim C M H(S w)n t z ltac:(discriminate)hz)as[ht represented].
      rewrite represented.
      change(T.mkTower C M xs=T.mkTower C M(T.projList C M n z));f_equal.
      apply projected_list.
      * rewrite(T.fitsS_length C n t xs fit),(T.projList_length C M n z);reflexivity.
      * intros i x hn;rewrite <-represented;exact(same i x hn).
Qed.
Lemma zero_repeat:forall n(t:@T.TeleS V n)xs,T.BoundS C M 0 t->T.FitsS C t xs->
  xs=repeat(P.pt C M)n.
Proof.
  intros n t xs bound fit;rewrite <-(T.fitsS_length C n t xs fit).
  pose proof(zero_components n t xs bound fit)as all.
  clear fit bound t n;induction all;[reflexivity|cbn[length repeat];rewrite H0;f_equal;exact IHall].
Qed.
Theorem injective:forall w n(t:@T.TeleS V n)xs ys,
  T.BoundS C M w t->T.FitsS C t xs->T.FitsS C t ys->
  T.tupW C M w xs=T.tupW C M w ys->xs=ys.
Proof.
  intros[|w]n t xs ys bound hx hy eq.
  - rewrite(zero_repeat n t xs bound hx),(zero_repeat n t ys bound hy);reflexivity.
  - exact(T.mkTower_inj C M H xs ys eq).
Qed.
End Towers.
End BoundedTowerProjection.
Print Assumptions BoundedTowerProjection.equality.
