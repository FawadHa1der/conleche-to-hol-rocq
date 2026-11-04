(** The real checked-store guard branches to ca_error before writing, with
    the entire byte memory preserved. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Frames X64RegFrame X64BranchHoare X64RegisterExit X64FrameExit
  AguaLCompileExpr AguaLGenReadPrimitive AguaLGenGuardFrames AguaLStoreSuffix.
Import X64Words X64 X64Frames X64RegFrame X64BranchHoare X64RegisterExit X64FrameExit
  AguaLCompileExpr AguaLGenReadPrimitive AguaLGenGuardFrames AguaLStoreSuffix.
Set Implicit Arguments.
Module AguaLStoreErrorFrames.
Theorem checkedStore_error_frame A k ln bs d n : load 8 (dmem d) (addr d ln)=Some n ->
  (0<=n<wordModulus)%Z -> (n<=U (regs d RAX))%Z -> FrameExits (checkedStore k ln bs) "ca_error"%string A d.
Proof.
  intros Len Fit Bound; unfold checkedStore; apply frame_exits_suffix.
  pose proof (@AguaLGenGuardFrames.checkReg_exits noRegs RAX ln d n Len Fit Bound) as Exit.
  eapply branch_weaken; [intros u Eq; exact Eq| |exact Exit].
  intros u F; constructor; [intros r _; apply (rf_regs F); unfold noRegs; tauto|intros; rewrite (rf_memory F); reflexivity|exact (rf_zmms F)].
Qed.
Print Assumptions checkedStore_error_frame.
End AguaLStoreErrorFrames.
