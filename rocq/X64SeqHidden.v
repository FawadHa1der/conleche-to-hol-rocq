(** A phase-B call observes the table prefix, the caller window and the
    two driver saves. Masking the instruction image preserves these bytes
    and preserves the ownership implication between the two data states. *)
From Stdlib Require Import Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership
  X64CodeOverlay X64AbiOverlay AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiLayout AguaLAbiArraySlots AguaLAbiSequentialCall AguaLDriverSavedWords.
Import X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership
  X64CodeOverlay X64AbiOverlay AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiLayout AguaLAbiArraySlots AguaLAbiSequentialCall AguaLDriverSavedWords.
Open Scope nat_scope.
Unset Implicit Arguments.
Module X64SeqHidden.
Local Opaque Nat.pow abiSlot.

(** Even an unchecked descriptor table reserves one complete slot. The
    subtraction in nslot can remove at most one of the two initial slots. *)
Lemma table_prefix t : 2^31 <= abiNeed t.
Proof.
  assert (Slots : 1 <= nslot t).
  { unfold nslot, slotOf, nbuf. pose proof (Nat.le_min_l (nb t) 2).
    destruct (tbl t) as [[a c]|]; lia. }
  pose proof abi_table_half_slot. unfold abiNeed. nia.
Qed.

Local Opaque abiNeed.
Lemma hidden_byte image base size ip ni pp np sp d x :
  AbiImageApart image base size ip ni pp np sp ->
  (base <= x < base + size \/ sp - 24 <= x < sp + 8) ->
  dmem (hidden image d) (address x) = dmem d (address x).
Proof.
  intros Apart Zone.
  change (mask image (dmem d) (address x) = dmem d (address x)).
  unfold mask. now rewrite (Apart x (or_introl Zone)).
Qed.

Theorem seq_hidden_minimal image t base size ip ni pp np sp target d :
  AbiImageApart image base size ip ni pp np sp ->
  SeqCall t base size sp target d ->
  SeqCall t base size sp target (hidden image d).
Proof.
  intros Apart Call.
  pose proof (hidden_byte image base size ip ni pp np sp d) as Byte.
  destruct Call as [Need Fit Base Mapped Stack Return Caller Room Top].
  constructor.
  - exact Need.
  - exact Fit.
  - exact Base.
  - intros x X. unfold Owned. rewrite (Byte x Apart).
    + exact (Mapped x X).
    + left. pose proof (table_prefix t). lia.
  - exact Stack.
  - rewrite <- Return. apply load_ext. intros i I. rewrite address_offset.
    apply (Byte (sp + i) Apart). right. lia.
  - intros x X. destruct (Caller x X) as [Own Away].
    split; [|exact Away]. unfold Owned. rewrite (Byte x Apart (or_intror X)). exact Own.
  - exact Room.
  - exact Top.
Qed.

Theorem seq_hidden image t base size ip ni pp np sp target d :
  AbiImageApart image base size ip ni pp np sp ->
  SeqCall t base size sp target d -> drvNeed t <= size ->
  SeqCall t base size sp target (hidden image d).
Proof.
  intros Apart Call _. exact (seq_hidden_minimal image t base size ip ni pp np sp target d Apart Call).
Qed.

Theorem words_hidden image t base size ip ni pp np sp original target d :
  AbiImageApart image base size ip ni pp np sp -> drvNeed t <= size ->
  DriverWords t base (regs original R15) target (dmem d) ->
  DriverWords t base (regs (hidden image original) R15) target (dmem (hidden image d)).
Proof.
  intros Apart Need [Saved Target]. unfold drvNeed in Need.
  pose proof (hidden_byte image base size ip ni pp np sp d) as Byte.
  change (DriverWords t base (regs original R15) target (dmem (hidden image d))).
  split.
  - rewrite <- Saved. apply load_ext. intros i I. rewrite address_offset.
    apply (Byte (base + abiNeed t + i) Apart). left. lia.
  - rewrite <- Target. apply load_ext. intros i I. rewrite address_offset.
    apply (Byte (base + abiNeed t + 8 + i) Apart). left. lia.
Qed.

Theorem ownership_hidden image original d :
  PreservesOwnership (dmem original) (dmem d) ->
  PreservesOwnership (dmem (hidden image original)) (dmem (hidden image d)).
Proof.
  intros Preserve q.
  change (Owned (mask image (dmem original)) q -> Owned (mask image (dmem d)) q).
  unfold Owned, mask. destruct (image q) as [b|].
  - intros [v Impossible]. discriminate.
  - exact (Preserve q).
Qed.

End X64SeqHidden.
