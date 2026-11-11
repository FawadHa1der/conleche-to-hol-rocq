(** An index tuple in a bounded telescope extends each fitted prefix,
    including at Prop where all fitted components are the proof point. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  HoleMono TupleTower BoundedTowerProjection HoleSpineLanding.
Import ListNotations.
Unset Implicit Arguments.
Module IndexSpineExtension.
Section Extension.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Lemma prefix_bound:forall fields rho w,
  TupleTowers.BoundS C M w(TupleTowers.teleOfFields C M H cval env phi rho fields)->forall k,
  TupleTowers.BoundS C M w(TupleTowers.teleOfFields C M H cval env phi rho(firstn k fields)).
Proof.
  induction fields as[|a fields IH];intros rho w bound[|k];cbn[firstn TupleTowers.teleOfFields TupleTowers.BoundS]in *;try exact I.
  split;[exact(proj1 bound)|intros x inside;exact(IH(push x rho)w(proj2 bound x inside)k)].
Qed.
Lemma prefix_repeat:forall k n,firstn k(repeat(P.pt C M)n)=repeat(P.pt C M)(Nat.min k n).
Proof. induction k;intros[|n];cbn[firstn repeat Nat.min];try reflexivity;f_equal;apply IHk. Qed.
Theorem extends:forall fields rho w xs,
  TupleTowers.BoundS C M w(TupleTowers.teleOfFields C M H cval env phi rho fields)->
  P.mem C(TupleTowers.tupW C M w xs)(TupleTowers.towerSet C M w(TupleTowers.teleOfFields C M H cval env phi rho fields))->
  HoleSpineLanding.Extends C M H cval env phi rho fields xs.
Proof.
  intros fields rho w xs bound inside.
  destruct(proj1(TupleTowers.towerSet_members C M H w _ _ _ )inside)as[ws[fit same]].
  intros k prefix;destruct w as[|w].
  - exists ws;split;[apply(TupleTowers.fitsS_fields C M H);exact fit|].
    rewrite(BoundedTowerProjection.zero_repeat C M H _ _ ws bound fit).
    assert(zero:firstn k xs=repeat(P.pt C M)(length(firstn k fields))).
    { apply(BoundedTowerProjection.zero_repeat C M H _ (TupleTowers.teleOfFields C M H cval env phi rho(firstn k fields))).
      - exact(prefix_bound fields rho 0 bound k).
      - apply(TupleTowers.fitsS_fields C M H);exact prefix. }
    rewrite zero,prefix_repeat,length_firstn;reflexivity.
  - change(TupleTowers.mkTower C M xs=TupleTowers.mkTower C M ws)in same.
    pose proof(TupleTowers.mkTower_inj C M H xs ws same)as equal;subst ws.
    exists xs;split;[apply(TupleTowers.fitsS_fields C M H);exact fit|reflexivity].
Qed.
End Extension.
End IndexSpineExtension.
Print Assumptions IndexSpineExtension.extends.
