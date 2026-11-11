(** The actual const-push local layout moves the growth temporaries down
    one slot. This is a permutation, so its source semantics follows from
    the already proved complete packed-column body. *)
From Stdlib Require Import Arith.PeanoNat micromega.Lia.
From ConLeche Require Import AguaLMapState.
Import AguaLMapState.
Unset Implicit Arguments.
Module AguaLArenaPackedColumnRenaming.
Definition constGrowthLocal n := if Nat.eqb n 10 then 33 else
  if andb (Nat.leb 11 n) (Nat.leb n 33) then Nat.pred n else n.
Theorem const_growth_local_injective : Injective constGrowthLocal.
Proof.
  intros x y; unfold constGrowthLocal.
  destruct (Nat.eqb x 10) eqn:X,(Nat.eqb y 10) eqn:Y;
    apply Nat.eqb_eq in X || apply Nat.eqb_neq in X;
    apply Nat.eqb_eq in Y || apply Nat.eqb_neq in Y.
  all: repeat match goal with |- context[Nat.leb ?u ?v] => destruct (Nat.leb u v) eqn:? end.
  all: repeat match goal with H:Nat.leb _ _=true |- _ => apply Nat.leb_le in H
    | H:Nat.leb _ _=false |- _ => apply Nat.leb_gt in H end.
  all: cbn [andb]; lia.
Qed.
Theorem const_growth_local_inputs j : (j<7)%nat -> constGrowthLocal j=j.
Proof.
  intro Bound; unfold constGrowthLocal.
  assert (E:Nat.eqb j 10=false) by (apply Nat.eqb_neq; lia).
  assert (L:Nat.leb 11 j=false) by (apply Nat.leb_gt; lia).
  rewrite E,L; reflexivity.
Qed.
Print Assumptions const_growth_local_injective.
End AguaLArenaPackedColumnRenaming.
