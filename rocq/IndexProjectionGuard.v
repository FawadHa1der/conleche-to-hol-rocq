(** The source's componentwise result-index guard is exactly equality of
    its dependent index tuple, with the level-zero components justified
    by the real universe bound and typed result spine. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  HoleMono TupleTower IndexedCtor BoundedTowerProjection.
Import ListNotations.
Unset Implicit Arguments.
Module IndexProjectionGuard.
Module T:=TupleTowers.
Section Guard.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(psi:Name->nat).
Theorem equation:forall w rho ids sigma es t,
  T.BoundS C M w(T.teleOfFields C M H cval env psi rho ids)->
  HoleMonotonicity.SpineFit cval env psi rho ids(map(interp cval env psi sigma)es)->
  P.mem C t(T.towerSet C M w(T.teleOfFields C M H cval env psi rho ids))->
  (IndexedConstructors.indexValue C M H cval env psi w sigma es=t<->
    forall l,l<length ids->exists e,nth_error es l=Some e /\interp cval env psi sigma e=T.projS C M l t).
Proof.
  intros w rho ids sigma es t bound fit ht.
  assert(hfits:T.FitsS C(T.teleOfFields C M H cval env psi rho ids)(map(interp cval env psi sigma)es)).
  { apply(T.fitsS_fields C M H);exact fit. }
  assert(len:length es=length ids).
  { rewrite <-(length_map(interp cval env psi sigma)es);exact(T.fitsS_length C _ _ _ hfits). }
  split.
  - intros equation l hl.
    pose proof(proj1(BoundedTowerProjection.equality C M H w _ _ _ t bound hfits ht)equation)as equal;destruct(nth_error es l)as[e|]eqn:he.
    + exists e;split;[reflexivity|apply(equal l);rewrite nth_error_map,he;reflexivity].
    + apply nth_error_None in he;lia.
  - intro guard;apply(proj2(BoundedTowerProjection.equality C M H w _ _ _ t bound hfits ht)).
    intros l x hx;rewrite nth_error_map in hx.
    destruct(nth_error es l)as[e|]eqn:he;[|discriminate];inversion hx;subst x.
    assert(hl:l<length ids).
    { rewrite <-len;apply nth_error_Some;rewrite he;discriminate. }
    destruct(guard l hl)as[e'[he' eq]];rewrite he in he';inversion he';subst e';exact eq.
Qed.
End Guard.
End IndexProjectionGuard.
Print Assumptions IndexProjectionGuard.equation.
