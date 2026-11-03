(** Preserve the finite copy invariant across flag-only instructions and
    compose their effects with the proved loop result. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Memory X64Frames X64RegFrame X64FullFrame AguaLGenObserve AguaLGenReadPrimitive
  AguaLBulkCopyStep AguaLBulkCopyMemory AguaLBulkCopyInvariant.
Import X64Words X64 X64Memory X64Frames X64RegFrame X64FullFrame AguaLGenObserve AguaLGenReadPrimitive
  AguaLBulkCopyStep AguaLBulkCopyMemory AguaLBulkCopyInvariant.
Set Implicit Arguments.
Module AguaLBulkCopyFrames.
Lemma copy_pre_noRegs delta n d t endAddr endValue : CopyLoopPre delta n d endAddr endValue ->
  RegFrame noRegs d t -> CopyLoopPre delta n t endAddr endValue.
Proof.
  intros P F; constructor.
  - exact (cl_positive P).
  - rewrite (rf_regs F RCX ltac:(unfold noRegs; tauto)); exact (cl_fit P).
  - rewrite (rf_regs F RCX ltac:(unfold noRegs; tauto)); exact (cl_end P).
  - exact (cl_free P).
  - rewrite (rf_memory F),(addr_noRegs endAddr F); exact (cl_saved P).
  - intros j J; rewrite (rf_regs F RDX ltac:(unfold noRegs; tauto)),(addr_noRegs endAddr F); apply (cl_separate P); exact J.
Qed.
Lemma copy_memory_noRegs kind delta n d t final : RegFrame noRegs d t ->
  CopyMemory kind delta n (dmem d) (regs d RCX) (regs d RDX) final ->
  CopyMemory kind delta n (dmem t) (regs t RCX) (regs t RDX) final.
Proof.
  intros F M; rewrite (rf_memory F),(rf_regs F RCX ltac:(unfold noRegs; tauto)),(rf_regs F RDX ltac:(unfold noRegs; tauto)); exact M.
Qed.
Lemma copy_result_noRegs delta n d mid t final : RegFrame noRegs d mid ->
  CopyLoopResult delta n mid final t -> CopyLoopResult delta n d final t.
Proof.
  intros F Loop; constructor.
  - rewrite <-(rf_regs F RDX ltac:(unfold noRegs; tauto)).
    eapply full_trans_same; [apply full_from_register; eapply rf_weaken with (A:=noRegs); [unfold noRegs; contradiction|exact F]|exact (copy_loop_frame Loop)].
  - exact (copy_loop_memory Loop).
  - rewrite (copy_loop_source Loop),(rf_regs F RCX ltac:(unfold noRegs; tauto)); reflexivity.
  - rewrite (copy_loop_destination Loop),(rf_regs F RDX ltac:(unfold noRegs; tauto)); reflexivity.
Qed.
Lemma copy_zero_result delta d t : RegFrame noRegs d t -> CopyLoopResult delta 0 d (dmem d) t.
Proof.
  intro F; constructor.
  - apply full_from_register; eapply rf_weaken with (A:=noRegs); [unfold noRegs; contradiction|exact F].
  - exact (rf_memory F).
  - rewrite Nat.mul_0_r,offset_zero; apply (rf_regs F); unfold noRegs; tauto.
  - rewrite Nat.mul_0_r,offset_zero; apply (rf_regs F); unfold noRegs; tauto.
Qed.
End AguaLBulkCopyFrames.
