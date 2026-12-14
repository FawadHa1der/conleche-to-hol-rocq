(** The external checker contract only observes the allocation, two
    buffers, caller window and registers. Hiding instruction bytes leaves
    those observations unchanged when the loader kept them separate. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership
  X64CheckModeFrame X64CodeOverlay AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiMemoryFrame AguaLAbiCall.
Import X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership X64CheckModeFrame
  X64CodeOverlay AguaLPhysicalLayout AguaLPhysicalMemory AguaLAbiMemoryFrame AguaLAbiCall.
Open Scope nat_scope.
Unset Implicit Arguments.
Module X64AbiOverlay.

Definition AbiAddress base size ip ni pp np sp x :=
  (base <= x < base + size \/ sp - 24 <= x < sp + 8) \/
  ip <= x < ip + ni \/ pp <= x < pp + np.

Definition AbiImageApart (image : memory) base size ip ni pp np sp :=
  forall x, AbiAddress base size ip ni pp np sp x -> image (address x) = None.

Lemma abi_image_outside image base size ip ni pp np sp q v :
  AbiImageApart image base size ip ni pp np sp ->
  image q = Some v -> CodeOutside base size sp q.
Proof.
  intros Apart Byte x Writable Equal. subst q.
  rewrite (Apart x (or_introl Writable)) in Byte. discriminate.
Qed.

Lemma abi_image_apart (image : memory) base size ip ni pp np sp :
  (forall q v, image q = Some v -> CodeOutside base size sp q) ->
  (forall i, i < ni -> image (address (ip+i)) = None) ->
  (forall i, i < np -> image (address (pp+i)) = None) ->
  AbiImageApart image base size ip ni pp np sp.
Proof.
  intros Outside Input Pins x [Writable | [InInput | InPins]].
  - destruct (image (address x)) as [v|] eqn:Byte; [|reflexivity].
    exact (False_rect _ (Outside _ v Byte x Writable eq_refl)).
  - replace x with (ip + (x - ip)) by lia. apply Input. lia.
  - replace x with (pp + (x - pp)) by lia. apply Pins. lia.
Qed.

Lemma abi_call_agree base size ip pp sp input pins target d s :
  AbiCall base size ip pp sp input pins target d ->
  regs s = regs d ->
  (forall x, AbiAddress base size ip (List.length input) pp (List.length pins) sp x ->
    dmem s (address x) = dmem d (address x)) ->
  AbiCall base size ip pp sp input pins target s.
Proof.
  intros Call Registers Memory.
  constructor.
  - rewrite Registers. exact (call_registers Call).
  - rewrite Registers. exact (call_size Call).
  - rewrite Registers. exact (call_stack Call).
  - intros i b Read. rewrite Memory; [apply (call_input Call); exact Read|].
    right. left. assert (i < List.length input).
    { apply nth_error_Some. rewrite Read. discriminate. }
    lia.
  - intros i b Read. rewrite Memory; [apply (call_pins Call); exact Read|].
    right. right. assert (i < List.length pins).
    { apply nth_error_Some. rewrite Read. discriminate. }
    lia.
  - intros x X. rewrite Memory; [apply (call_zero Call); exact X|left; left; exact X].
  - exact (call_region_fit Call).
  - exact (call_input_fit Call).
  - exact (call_pin_fit Call).
  - exact (call_input_region Call).
  - exact (call_pin_region Call).
  - exact (call_buffers Call).
  - rewrite <- (call_return Call). apply load_ext. intros i I. rewrite address_offset.
    apply Memory. left. right. lia.
  - intros x X. destruct (call_caller Call X) as [Own Apart]. split; [|exact Apart].
    unfold Owned. rewrite Memory; [exact Own|left; right; exact X].
  - exact (call_stack_room Call).
  - exact (call_stack_fit Call).
Qed.

Theorem abi_hidden image base size ip pp sp input pins target d :
  AbiCall base size ip pp sp input pins target d ->
  AbiImageApart image base size ip (List.length input) pp (List.length pins) sp ->
  AbiCall base size ip pp sp input pins target (hidden image d).
Proof.
  intros Call Apart.
  apply (abi_call_agree base size ip pp sp input pins target d (hidden image d) Call eq_refl).
  intros x X. change (mask image (dmem d) (address x) = dmem d (address x)).
  unfold mask. now rewrite (Apart x X).
Qed.

Theorem abi_overlay image base size ip pp sp input pins target d s :
  AbiCall base size ip pp sp input pins target d ->
  AbiImageApart image base size ip (List.length input) pp (List.length pins) sp ->
  DataOverlay image s d -> AbiCall base size ip pp sp input pins target s.
Proof.
  intros Call Apart [Registers [_ [_ Bytes]]].
  apply (abi_call_agree base size ip pp sp input pins target d s Call Registers).
  intros x X. specialize (Bytes (address x)). rewrite (Apart x X) in Bytes. exact Bytes.
Qed.

End X64AbiOverlay.
Print Assumptions X64AbiOverlay.abi_hidden.
Print Assumptions X64AbiOverlay.abi_overlay.
