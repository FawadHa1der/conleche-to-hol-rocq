(** Relating the exact finite offset writes to their nonwrapping word interval. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaGrowZeroCode AguaLArenaGrowZeroMemory.
Import ListNotations X64Words AguaL AguaLArenaGrowZeroCode AguaLArenaGrowZeroMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowZeroRange.
Local Opaque U W add.
Lemma zero_address_value x n : U x+Z.of_nat n<wordModulus ->
  U (zeroAddressWord x n)=U x+Z.of_nat n.
Proof.
  intro Room; pose proof (U_range x); unfold zeroAddressWord.
  destruct (Nat.eqb n 0) eqn:N.
  - apply Nat.eqb_eq in N; subst n; cbn; lia.
  - rewrite add_unsigned,U_W,(Z.mod_small (Z.of_nat n) wordModulus) by lia; rewrite Z.mod_small by lia; reflexivity.
Qed.
Theorem zero_hits_range x n q : U x+Z.of_nat n<=wordModulus ->
  zeroHits x (seq 0 n) q=(U x<=?U q) && (U q<?U x+Z.of_nat n).
Proof.
  intro Room; apply eq_true_iff_eq.
  unfold zeroHits; rewrite existsb_exists,andb_true_iff,Z.leb_le,Z.ltb_lt; split.
  - intros [i [Inside Equal]]; apply in_seq in Inside; apply eqb_spec in Equal.
    apply (f_equal U) in Equal; rewrite zero_address_value in Equal by lia; lia.
  - intros [Low High].
    exists (Z.to_nat (U q-U x)); assert (Index:Z.of_nat (Z.to_nat (U q-U x))=U q-U x) by (rewrite Z2Nat.id; lia).
    split; [apply in_seq; lia|].
    apply eqb_spec,U_injective; rewrite zero_address_value by lia; lia.
Qed.
Print Assumptions zero_hits_range.
End AguaLArenaGrowZeroRange.
