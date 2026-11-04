(** Stack-passed arguments occupy the caller's actual temporary region.
    Their byte coordinates are above RSP and cannot alias the CALL push. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Frames AguaLTemps AguaLCompileExpr AguaLCompileContext
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLTemporaryFit AguaLProtectedMemory.
Import X64Words X64 X64Memory X64MemoryFrames X64Frames AguaLTemps AguaLCompileExpr AguaLCompileContext
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLTemporaryFit AguaLProtectedMemory.
Set Implicit Arguments.
Module AguaLPhysicalArgumentGeometry.
Lemma temporary_byte_coordinate G c d F budget j b : LayoutOk G -> FrameBounds G d F ->
  TmpFit (localsCount c) F 0 budget -> (j<budget)%nat -> (b<8)%nat ->
  Z.to_nat (U (offset (addr d (tmp (exprContext c) j)) b))=(Z.to_nat (U (regs d RSP))+8*(localsCount c+j)+b)%nat.
Proof.
  intros L Bounds Fit J Byte; pose proof (@tmp_fit_le (localsCount c) F 0 budget Fit ltac:(lia)) as Enough.
  replace (addr d (tmp (exprContext c) j)) with (tmpAddr (regs d RSP) (localsCount c) j) by (symmetry; apply tmpAddr_slot).
  unfold tmpAddr; rewrite offset_add.
  rewrite (@frame_offset_coordinate G d F (8*(localsCount c+j)+b)) by (try assumption; lia).
  lia.
Qed.
Theorem temporary_byte_above G c d F budget j b : LayoutOk G -> FrameBounds G d F ->
  TmpFit (localsCount c) F 0 budget -> (j<budget)%nat -> (b<8)%nat ->
  (U (regs d RSP)<=U (offset (addr d (tmp (exprContext c) j)) b))%Z.
Proof.
  intros L Bounds Fit J Byte; pose proof (@temporary_byte_coordinate G c d F budget j b L Bounds Fit J Byte) as Coord.
  pose proof (U_range (regs d RSP)); pose proof (U_range (offset (addr d (tmp (exprContext c) j)) b)); lia.
Qed.
Theorem argument_block_bounds G c d F budget count : LayoutOk G -> FrameBounds G d F ->
  TmpFit (localsCount c) F 0 budget -> (0<count<=budget)%nat ->
  (U (regs d RSP)<=U (addr d (tmp (exprContext c) 0)))%Z /\
  (U (addr d (tmp (exprContext c) 0))+8*Z.of_nat count<wordModulus)%Z.
Proof.
  intros L Bounds Fit Count.
  pose proof (@temporary_byte_coordinate G c d F budget 0 0 L Bounds Fit ltac:(lia) ltac:(lia)) as Coord.
  rewrite offset_zero,Nat.add_0_r,Nat.add_0_r in Coord.
  pose proof (@tmp_fit_le (localsCount c) F 0 budget Fit ltac:(lia)) as Enough.
  pose proof (U_range (regs d RSP)); pose proof (U_range (addr d (tmp (exprContext c) 0))).
  pose proof (layout_stack_end L); unfold FrameBounds,AguaLStatementPost.AguaLStatementPost.frameTop in Bounds.
  split; lia.
Qed.
Print Assumptions argument_block_bounds.
End AguaLPhysicalArgumentGeometry.
