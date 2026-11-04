(** Optimized expression/condition register-pool effects preserve the shared
    state: allocated local registers are excluded from the pool, temporary
    stores are separated, and the cached tier register is reserved. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64 X64Memory X64MemoryFrames X64Frames X64RegFrame X64FullFrame X64Ownership AguaL AguaLOperands AguaLTemps
  AguaLCompileContext AguaLCompileExpr AguaLArithmetic AguaLTier AguaLAllocationFacts AguaLAllocationObservations
  AguaLCommandRegisters AguaLLocalTarget AguaLLocalUpdate AguaLLocalState AguaLHeapView AguaLTableState AguaLTableStateFrames
  AguaLWFLeafSafe AguaLEvaluationState AguaLStackState.
Import ListNotations X64 X64Memory X64MemoryFrames X64Frames X64RegFrame X64FullFrame X64Ownership AguaLOperands AguaLTemps
  AguaLCompileContext AguaLCompileExpr AguaLArithmetic AguaLTier AguaLAllocationFacts AguaLAllocationObservations
  AguaLCommandRegisters AguaLLocalTarget AguaLLocalUpdate AguaLLocalState AguaLHeapView AguaLTableState AguaLTableStateFrames
  AguaLWFLeafSafe AguaLEvaluationState AguaLStackState.
Set Implicit Arguments.
Module AguaLPoolStateFrame.
Lemma locals_pool_frame c l d u B : AllocationGood c -> LocalsAt c l d -> LocalsSafe c d B ->
  FullFrame (fun r=>In r (pool c)) B d u -> LocalsAt c l u.
Proof.
  intros Good Locals Safe F x X; specialize (Locals x X); unfold localValue,localRM in *.
  destruct (lookupAlloc x (allocation c)) as [r|] eqn:Alloc.
  - cbn [operandValue] in *; rewrite (full_regs F r (@allocated_pool_free c x r Good Alloc)); exact Locals.
  - cbn [operandValue] in *.
    assert (SP:regs u RSP=regs d RSP) by (apply (full_regs F); intro Q; exact (proj1 (@pool_no_reserved c RSP Q) eq_refl)).
    rewrite !local_slot_offset,SP; rewrite local_slot_offset in Locals.
    replace (load 8 (dmem u) (X64Memory.X64Memory.offset (regs d RSP) (8*x))) with
      (load 8 (dmem d) (X64Memory.X64Memory.offset (regs d RSP) (8*x))); [exact Locals|].
    symmetry; apply load_ext; intros j J; apply (full_memory F).
    rewrite <-local_slot_offset; exact (Safe x X Alloc j J).
Qed.
Theorem stack_pool_frame c t w l d u budget : StackState c t w l d budget ->
  FullFrame (fun r=>In r (pool c)) (tempRegion (regs d RSP) (localsCount c) 0 budget) d u -> Keeps d u ->
  StackState c t w l u budget.
Proof.
  intros State F Keep; pose proof (stack_evaluation State) as Eval.
  assert (StackFree : ~In RSP (pool c)) by (intro Q; exact (proj1 (@pool_no_reserved c RSP Q) eq_refl)).
  assert (TableFree : ~In R15 (pool c)) by (intro Q; exact (proj2 (proj2 (proj2 (@pool_no_reserved c R15 Q))) eq_refl)).
  pose proof (full_regs F RSP StackFree) as SP; constructor.
  - constructor.
    + eapply table_state_fullFrame; [exact (evaluation_table Eval)|exact (evaluation_separate Eval)|exact F|exact TableFree].
    + eapply locals_pool_frame; [exact (evaluation_allocation Eval)|exact (evaluation_locals Eval)| |exact F].
      apply locals_temp_safe; rewrite Nat.add_0_r; exact (evaluation_fit Eval).
    + exact (evaluation_allocation Eval).
    + intros x X; rewrite (full_regs F RSI (@pool_cached c x X)); apply (evaluation_cache Eval),X.
    + exact (evaluation_fit Eval).
    + rewrite SP; eapply reserves_keeps; [exact (evaluation_reserved Eval)|exact Keep].
    + rewrite SP; eapply table_safe_fullFrame; [exact (evaluation_separate Eval)|exact F|exact TableFree].
  - intros x X; rewrite (@localRegion_fullFrame _ _ c x d u F StackFree).
    eapply table_safe_fullFrame; [exact (stack_separate State X)|exact F|exact TableFree].
Qed.
Print Assumptions stack_pool_frame.
End AguaLPoolStateFrame.
