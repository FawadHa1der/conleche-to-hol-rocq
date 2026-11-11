(** Actual max/imax two-child hasParam prelude: reuse the inline reader
    at its real local layouts and combine the two resulting words. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLMapSource AguaLMapState AguaLArenaLevelColumnCode.
Import X64Words X64CompilerBin AguaL AguaLMapSource AguaLMapState AguaLArenaLevelColumnCode.
Unset Implicit Arguments.
Module AguaLArenaPairColumnCode.
Definition swapLocal a b n := if Nat.eqb n a then b else if Nat.eqb n b then a else n.
Definition pairColumnLeft n := if Nat.ltb n 5 then n else Datatypes.S n.
Definition pairColumnRight n := swapLocal 6 10 (swapLocal 1 2 (pairColumnLeft n)).
Theorem swap_local_injective a b : a<>b -> Injective (swapLocal a b).
Proof.
  intros Different x y; unfold swapLocal.
  repeat match goal with |- context[Nat.eqb ?u ?v] => destruct (Nat.eqb u v) eqn:? end;
  repeat match goal with H:Nat.eqb _ _=true |- _ => apply Nat.eqb_eq in H
    | H:Nat.eqb _ _=false |- _ => apply Nat.eqb_neq in H end; congruence.
Qed.
Theorem pair_column_left_injective : Injective pairColumnLeft.
Proof.
  intros x y; unfold pairColumnLeft; destruct (Nat.ltb x 5) eqn:X,(Nat.ltb y 5) eqn:Y;
    apply Nat.ltb_lt in X || apply Nat.ltb_ge in X;
    apply Nat.ltb_lt in Y || apply Nat.ltb_ge in Y; lia.
Qed.
Theorem pair_column_right_injective : Injective pairColumnRight.
Proof.
  intros x y Equal; unfold pairColumnRight in Equal.
  apply (swap_local_injective 6 10 ltac:(discriminate)) in Equal.
  apply (swap_local_injective 1 2 ltac:(discriminate)) in Equal.
  exact (pair_column_left_injective x y Equal).
Qed.
Definition pairColumnRead table := Seq (mapS pairColumnLeft (levelColumnRead table))
  (Seq (mapS pairColumnRight (levelColumnRead table)) (Assign 6 (Binary BOr (Var 6) (Var 10)))).
Definition pairHasParam table m a b := evalBin BOr (levelHasParam table m a) (levelHasParam table m b).
Print Assumptions pair_column_right_injective.
End AguaLArenaPairColumnCode.
