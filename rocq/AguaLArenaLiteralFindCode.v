(** Exact literal finder: actual fingerprint filtering followed by an
    ordinary call of ls_match; all pool comparisons stay explicit source calls. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLMapSource AguaLMapState AguaLArenaFindCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLMapSource AguaLMapState AguaLArenaFindCode.
Unset Implicit Arguments.
Module AguaLArenaLiteralFindCode.
Definition literalFindCall name := Call [12%nat] name
  [Var 0;Binary BSub (Var 5) (Const (W 1));Var 10;Var 11;Var 1].
Definition literalFindStep name := Seq (findLoad 3)
  (Seq (Ite (findKey 3) (Seq (literalFindCall name)
    (Ite (Compare Ne (Var 12) (Const (W 0))) findHit Skip)) Skip) findAdvance).
Definition literalFindLoop name := While (Compare Ult (Var 4) (Var 2)) (literalFindStep name).
Definition literalFindCanonical name := Seq (findHead 3)
  (Seq (Assign 7 (Var 1)) (Seq (literalFindLoop name) (Stop (Const (W 0))))).
Definition literalFindVar (x:nat):nat:=if Nat.eqb x 0 then 0 else
 if Nat.ltb x 7 then (x+2)%nat else if Nat.ltb x 10 then (x+3)%nat else
 if Nat.ltb x 12 then (x-9)%nat else if Nat.eqb x 12 then 9 else x.
Theorem literal_find_var_injective : Injective literalFindVar.
Proof.
  intros x y E; unfold literalFindVar in E.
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
Definition exactLiteralFind name := FunDecl 4 13 (mapS literalFindVar (literalFindCanonical name)).
Print Assumptions literal_find_var_injective.
End AguaLArenaLiteralFindCode.
