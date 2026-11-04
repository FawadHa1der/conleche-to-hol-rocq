(** The second upstream argument placement: the entire source block is
    below the newly allocated frame. Together with the existing above-
    frame theorem, this covers both nonoverlapping table placements. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Frames AguaLLocalTarget AguaLLocalState AguaLCopyParameterStep
  AguaLStackOwnership AguaLParameterSeparation.
Import X64Words X64 X64Memory X64MemoryFrames X64Frames AguaLLocalTarget AguaLLocalState AguaLCopyParameterStep
  AguaLStackOwnership AguaLParameterSeparation.
Set Implicit Arguments.
Module AguaLParameterBelow.
Theorem parameter_below_frame d entrySP words count x j b :
  regs d RSP=sub entrySP (W (8*Z.of_nat words)) -> (8*Z.of_nat words<=U entrySP)%Z ->
  (U (regs d RSI)+8*Z.of_nat count<=U entrySP-8*Z.of_nat words)%Z ->
  (U (regs d RSI)+8*Z.of_nat count<=wordModulus)%Z ->
  (x<words)%nat -> (j<count)%nat -> (b<8)%nat ->
  ~region (addr d (localSlot x)) 8 (offset (paramAddr d j) b).
Proof.
  intros SP Frame Below Fit X J B [a [A Eq]].
  rewrite local_slot_offset,SP,offset_add in Eq.
  pose proof (f_equal U Eq) as Values.
  rewrite (@argument_byte_unsigned d count j b J B Fit),frame_byte_unsigned in Values; try lia.
Qed.
Theorem parameter_separated_frame d entrySP words count x j b :
  regs d RSP=sub entrySP (W (8*Z.of_nat words)) -> (8*Z.of_nat words<=U entrySP)%Z ->
  ((U entrySP<=U (regs d RSI))%Z \/
    (U (regs d RSI)+8*Z.of_nat count<=U entrySP-8*Z.of_nat words)%Z) ->
  (U (regs d RSI)+8*Z.of_nat count<=wordModulus)%Z ->
  (x<words)%nat -> (j<count)%nat -> (b<8)%nat ->
  ~region (addr d (localSlot x)) 8 (offset (paramAddr d j) b).
Proof.
  intros SP Frame [Above|Below] Fit X J B.
  - eapply parameter_frame_separation; eassumption.
  - eapply parameter_below_frame; eassumption.
Qed.
Print Assumptions parameter_separated_frame.
End AguaLParameterBelow.
