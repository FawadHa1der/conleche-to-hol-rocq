(** Relocate a row of the text image byte by byte. Its original address
    can be any representative modulo 2^64. Only the relocated image
    needs to fit inside the address space. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes X64TextImage.
Import X64Words X64 X64Memory X64SetupStoreBytes X64TextImage.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64TextRebase.

Lemma biased_offset p bias i :
  offset (W (p + bias)) i = W (U (offset (W p) i) + bias).
Proof.
  unfold offset. rewrite (U_W (p + bias)), W_add_mod, (U_W p), W_add_mod,
    U_W, W_add_mod. f_equal. lia.
Qed.

Theorem text_rebase start bias bytes p row :
  0 <= start + bias ->
  start + bias + Z.of_nat (List.length bytes) < wordModulus ->
  BytesAt (textImage start bytes) (W p) row ->
  BytesAt (textImage (start + bias) bytes) (W (p + bias)) row.
Proof.
  intros Low High Read i v At.
  destruct (image_cell _ _ _ _ (Read i v At)) as [j [Cell Address]].
  assert (Same : offset (W p) i = offset (W start) j).
  { unfold offset at 2. now rewrite (U_W start), W_add_mod, <- Address, W_U. }
  rewrite (biased_offset p bias i), Same, <- (biased_offset start bias j).
  exact (text_complete (start + bias) bytes Low High j v Cell).
Qed.

End X64TextRebase.
Print Assumptions X64TextRebase.text_rebase.
