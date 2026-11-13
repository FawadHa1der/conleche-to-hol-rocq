(** A defined finite FNV fold over the actual tagged pool, with the same
    fixed-width cursor and hash step as lit_hash. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaLArenaPool AguaLArenaProbe AguaLArenaGrowHash.
Import X64Words X64CompilerBin AguaLArenaPool AguaLArenaProbe AguaLArenaGrowHash.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPoolHash.
Definition poolHashStep h v := mul (evalBin BXor h v) fnvPrime.
Fixpoint poolHashFuel fuel m o i h := match fuel with
| O=>h
| Datatypes.S k=>poolHashFuel k m o (add i (W 1)) (poolHashStep h (poolRead m (add o i)))
end.
Definition poolHashFrom m o l i h := poolHashFuel (Z.to_nat (U l-U i)) m o i h.
Definition poolHash m o l := poolHashFrom m o l (W 0) fnvSeed.
Local Opaque U W.
Theorem pool_hash_equation m o l i h : poolHashFrom m o l i h=
  if U i<?U l then poolHashFrom m o l (add i (W 1)) (poolHashStep h (poolRead m (add o i))) else h.
Proof.
  unfold poolHashFrom; destruct (U i<?U l) eqn:Less.
  - rewrite probe_budget_next by (now apply Z.ltb_lt); reflexivity.
  - apply Z.ltb_ge in Less; replace (Z.to_nat (U l-U i)) with 0%nat by lia; reflexivity.
Qed.
Theorem pool_hash_end m o l i h : U l<=U i -> poolHashFrom m o l i h=h.
Proof. intro H; rewrite pool_hash_equation,(proj2 (Z.ltb_ge _ _) H); reflexivity. Qed.
Theorem pool_hash_next m o l i h : U i<U l -> poolHashFrom m o l i h=
  poolHashFrom m o l (add i (W 1)) (poolHashStep h (poolRead m (add o i))).
Proof. intro H; rewrite pool_hash_equation,(proj2 (Z.ltb_lt _ _) H); reflexivity. Qed.
Print Assumptions pool_hash_equation.
End AguaLArenaPoolHash.
