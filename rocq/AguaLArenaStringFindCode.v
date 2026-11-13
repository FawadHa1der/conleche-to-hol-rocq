(** Exact string-name finder: actual fingerprint filtering followed by an
    ordinary call of nstr_match; all pool comparisons stay explicit source calls. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLMapSource AguaLMapState AguaLArenaFindCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLMapSource AguaLMapState AguaLArenaFindCode.
Unset Implicit Arguments.
Module AguaLArenaStringFindCode.
Definition stringFindCall name := Call [13%nat] name
  [Var 0;Binary BSub (Var 5) (Const (W 1));Var 10;Var 11;Var 12;Var 1].
Definition stringFindStep name := Seq (findLoad 36)
  (Seq (Ite (findKey 36) (Seq (stringFindCall name)
    (Ite (Compare Ne (Var 13) (Const (W 0))) findHit Skip)) Skip) findAdvance).
Definition stringFindLoop name := While (Compare Ult (Var 4) (Var 2)) (stringFindStep name).
Definition stringFindCanonical name := Seq (findHead 36)
  (Seq (Assign 7 (Var 1)) (Seq (stringFindLoop name) (Stop (Const (W 0))))).
Definition stringFindVar (x:nat) : nat := if Nat.eqb x 0 then 0 else
  if Nat.ltb x 7 then (x+3)%nat else if Nat.ltb x 10 then (x+4)%nat else
  if Nat.ltb x 13 then (x-9)%nat else if Nat.eqb x 13 then 10 else x.
Theorem string_find_var_injective : Injective stringFindVar.
Proof.
  intros x y E; unfold stringFindVar in E.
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
Definition exactStringFind name := FunDecl 5 14 (mapS stringFindVar (stringFindCanonical name)).
Print Assumptions string_find_var_injective.
End AguaLArenaStringFindCode.
