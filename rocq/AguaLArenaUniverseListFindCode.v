(** Exact universe-list finder: actual fingerprint filtering followed by an
    ordinary call of ls_match; all pool comparisons stay explicit source calls. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLMapSource AguaLMapState AguaLArenaFindCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLMapSource AguaLMapState AguaLArenaFindCode.
Unset Implicit Arguments.
Module AguaLArenaUniverseListFindCode.
Definition universeListFindCall name := Call [12%nat] name
  [Var 0;Binary BSub (Var 5) (Const (W 1));Var 10;Var 11;Var 1].
Definition universeListFindStep name := Seq (findLoad 40)
  (Seq (Ite (findKey 40) (Seq (universeListFindCall name)
    (Ite (Compare Ne (Var 12) (Const (W 0))) findHit Skip)) Skip) findAdvance).
Definition universeListFindLoop name := While (Compare Ult (Var 4) (Var 2)) (universeListFindStep name).
Definition universeListFindCanonical name := Seq (findHead 40)
  (Seq (Assign 7 (Var 1)) (Seq (universeListFindLoop name) (Stop (Const (W 0))))).
Definition universeListFindVar (x:nat):nat:=if Nat.eqb x 0 then 0 else
 if Nat.ltb x 7 then (x+2)%nat else if Nat.ltb x 10 then (x+3)%nat else
 if Nat.ltb x 12 then (x-9)%nat else if Nat.eqb x 12 then 9 else x.
Theorem universe_list_find_var_injective : Injective universeListFindVar.
Proof.
  intros x y E; unfold universeListFindVar in E.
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
Definition exactUniverseListFind name := FunDecl 4 13 (mapS universeListFindVar (universeListFindCanonical name)).
Print Assumptions universe_list_find_var_injective.
End AguaLArenaUniverseListFindCode.
