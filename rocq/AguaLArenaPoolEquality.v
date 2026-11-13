(** Defined finite equality of the actual pool words, using the original
    fixed-width cursor and tagged reads. This model assumes no slice bounds. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaPool AguaLArenaProbe.
Import X64Words AguaLArenaPool AguaLArenaProbe.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPoolEquality.
Fixpoint poolEqFuel fuel m a b i := match fuel with
| O=>true
| Datatypes.S k=>eqb (poolRead m (add a i)) (poolRead m (add b i)) && poolEqFuel k m a b (add i (W 1))
end.
Definition poolEq m a b l i := poolEqFuel (Z.to_nat (U l-U i)) m a b i.
Local Opaque U W.
Theorem pool_eq_equation m a b l i : poolEq m a b l i=
  if U i<?U l then eqb (poolRead m (add a i)) (poolRead m (add b i)) && poolEq m a b l (add i (W 1)) else true.
Proof.
  unfold poolEq; destruct (U i<?U l) eqn:Less.
  - rewrite probe_budget_next by (now apply Z.ltb_lt); reflexivity.
  - apply Z.ltb_ge in Less; replace (Z.to_nat (U l-U i)) with 0%nat by lia; reflexivity.
Qed.
Theorem pool_eq_end m a b l i : U l<=U i -> poolEq m a b l i=true.
Proof. intro H; rewrite pool_eq_equation,(proj2 (Z.ltb_ge _ _) H); reflexivity. Qed.
Theorem pool_eq_different m a b l i : U i<U l -> poolRead m (add a i)<>poolRead m (add b i) ->
  poolEq m a b l i=false.
Proof. intros Less Different; rewrite pool_eq_equation,(proj2 (Z.ltb_lt _ _) Less),(proj2 (eqb_false _ _) Different); reflexivity. Qed.
Theorem pool_eq_same m a b l i : U i<U l -> poolRead m (add a i)=poolRead m (add b i) ->
  poolEq m a b l i=poolEq m a b l (add i (W 1)).
Proof. intros Less Same; rewrite pool_eq_equation,(proj2 (Z.ltb_lt _ _) Less),Same,eqb_refl; reflexivity. Qed.
Print Assumptions pool_eq_equation.
End AguaLArenaPoolEquality.
