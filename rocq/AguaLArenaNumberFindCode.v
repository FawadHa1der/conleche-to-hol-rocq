(** Exact numeric-name finder syntax. Its fingerprint filter is followed by
    two full-width record comparisons; the canonical locals 10/11 are the
    unchanged prefix and numeric key. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLMapSource AguaLMapState AguaLArenaFindCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLMapSource AguaLMapState AguaLArenaFindCode.
Unset Implicit Arguments.
Module AguaLArenaNumberFindCode.
Definition numberFindMatch := CAnd
  (Compare Eq (Ld64T 37 (Var 0) (Binary BMul (Binary BSub (Var 5) (Const (W 1))) (Const (W 2)))) (Var 10))
  (Compare Eq (Ld64T 37 (Var 0) (Binary BAdd (Binary BMul (Binary BSub (Var 5) (Const (W 1))) (Const (W 2))) (Const (W 1)))) (Var 11)).
Definition numberFindStep := Seq (findLoad 38)
  (Seq (Ite (findKey 38) (Ite numberFindMatch findHit Skip) Skip) findAdvance).
Definition numberFindLoop := While (Compare Ult (Var 4) (Var 2)) numberFindStep.
Definition numberFindCanonical := Seq (findHead 38)
  (Seq (Assign 7 (Var 1)) (Seq numberFindLoop (Stop (Const (W 0))))).
Definition numberFindVar (x:nat) : nat := if Nat.eqb x 0 then 0 else if Nat.ltb x 10 then (x+2)%nat
  else if Nat.eqb x 10 then 1 else if Nat.eqb x 11 then 2 else x.
Theorem number_find_var_injective : Injective numberFindVar.
Proof.
  intros x y E; unfold numberFindVar in E.
  repeat match type of E with
  | context [if Nat.eqb ?a ?b then _ else _]=>destruct (Nat.eqb a b) eqn:?; try discriminate
  | context [if Nat.ltb ?a ?b then _ else _]=>destruct (Nat.ltb a b) eqn:?; try discriminate
  end;
  repeat match goal with
  | H:Nat.eqb _ _=true |- _=>apply Nat.eqb_eq in H
  | H:Nat.eqb _ _=false |- _=>apply Nat.eqb_neq in H
  | H:Nat.ltb _ _=true |- _=>apply Nat.ltb_lt in H
  | H:Nat.ltb _ _=false |- _=>apply Nat.ltb_ge in H
  end; lia.
Qed.
Definition exactNumberFind := FunDecl 4 12 (mapS numberFindVar numberFindCanonical).
Print Assumptions number_find_var_injective.
End AguaLArenaNumberFindCode.
