(** The wrapping capacity test used by the pinned cap_check.  A cons-table
    slot has at least 18 words and fewer than 2^61 words; other arrays have
    fewer than 2^62.  The proof retains the distinction between word-sized
    observed lengths and mathematical list lengths. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL.
Import X64Words AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLCapacityWords.

Definition slotCapacity w :=
  (2305843009213693934 <=? U (sub w (W 18))).
Definition SlotBounds w := 18 <= U w /\ U w < 2305843009213693952.
Definition capacityWordTest (cons : bool) w :=
  if cons then slotCapacity w else (4611686018427387904 <=? U w).

Lemma capacity_lo_unsigned : U (W 2305843009213693934)=2305843009213693934.
Proof. rewrite U_W; apply Z.mod_small; unfold wordModulus; lia. Qed.
Lemma capacity_high_unsigned : U (W 4611686018427387904)=4611686018427387904.
Proof. rewrite U_W; apply Z.mod_small; unfold wordModulus; lia. Qed.

Lemma slot_capacity_false w : slotCapacity w = false <-> SlotBounds w.
Proof.
  unfold slotCapacity,SlotBounds.
  rewrite Z.leb_gt, sub_unsigned.
  change (U (W 18)) with 18.
  pose proof (U_range w) as Range; unfold wordModulus in *.
  destruct (Z_le_dec 18 (U w)) as [Enough|Small].
  - rewrite Z.mod_small by lia; lia.
  - replace ((U w-18) mod 18446744073709551616) with
        (U w-18+18446744073709551616).
    + lia.
    + apply Z.mod_unique with (q:= -1); lia.
Qed.

Lemma capacity_word_test_false cons w : capacityWordTest cons w=false ->
  U w < 4611686018427387904 /\ (cons=true -> SlotBounds w).
Proof.
  destruct cons; unfold capacityWordTest; intro Pass.
  - apply slot_capacity_false in Pass.
    unfold SlotBounds in *; split; [lia|auto].
  - apply Z.leb_gt in Pass; split; [exact Pass|discriminate].
Qed.

Lemma observed_length a m :
  U (len64 m a) = Z.of_nat (List.length (words m a)) mod wordModulus.
Proof. apply U_W. Qed.

Lemma observed_length_fit a m :
  Z.of_nat (List.length (words m a)) < wordModulus ->
  U (len64 m a) = Z.of_nat (List.length (words m a)).
Proof. intro Fit; rewrite observed_length,Z.mod_small; lia. Qed.

Lemma observed_length_le a m :
  U (len64 m a) <= Z.of_nat (List.length (words m a)).
Proof.
  rewrite observed_length; apply Z.mod_le; [lia|unfold wordModulus; lia].
Qed.

Print Assumptions slot_capacity_false.
End AguaLCapacityWords.
