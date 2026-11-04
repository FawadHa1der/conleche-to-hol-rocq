(** Reassemble the shared stack state after a heap command. Updated heap
    contents come from the concrete store/copy proof; unchanged local slots,
    cached tier, reserves and physical separation follow from its frame. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import X64 X64Frames X64FullFrame X64Ownership AguaL AguaLBceFacts AguaLCompileContext AguaLArithmetic AguaLTier
  AguaLCommandRegisters AguaLLocalTarget AguaLLocalState AguaLLocalUpdate AguaLTableState AguaLTableStateFrames AguaLTableSeparationSizes
  AguaLWFLeafSafe AguaLEvaluationState AguaLStackState AguaLPoolStateFrame.
Import ListNotations X64 X64Frames X64FullFrame X64Ownership AguaLBceFacts AguaLCompileContext AguaLArithmetic AguaLTier
  AguaLCommandRegisters AguaLLocalTarget AguaLLocalState AguaLLocalUpdate AguaLTableState AguaLTableStateFrames AguaLTableSeparationSizes
  AguaLWFLeafSafe AguaLEvaluationState AguaLStackState AguaLPoolStateFrame.
Set Implicit Arguments.
Module AguaLHeapStackFrame.
Theorem stack_after_heap_frame c t w l l' d u budget B : StackState c t w l d budget -> TableState c t w l' u ->
  SameSizes l l' -> (forall x,AguaL.locals l' x=AguaL.locals l x) ->
  FullFrame (fun r=>In r (pool c)) B d u -> LocalsSafe c d B -> Keeps d u -> StackState c t w l' u budget.
Proof.
  intros State Updated Sizes LocalsEq F LocalSafe Keep; pose proof (stack_evaluation State) as Eval.
  assert (StackFree : ~In RSP (pool c)) by (intro Q; exact (proj1 (@pool_no_reserved c RSP Q) eq_refl)).
  assert (TableFree : ~In R15 (pool c)) by (intro Q; exact (proj2 (proj2 (proj2 (@pool_no_reserved c R15 Q))) eq_refl)).
  pose proof (full_regs F RSP StackFree) as SP; constructor.
  - constructor.
    + exact Updated.
    + intros x X; rewrite LocalsEq; eapply locals_pool_frame; [exact (evaluation_allocation Eval)|exact (evaluation_locals Eval)|exact LocalSafe|exact F|exact X].
    + exact (evaluation_allocation Eval).
    + intros x X; change (regs u RSI=tierBit (AguaL.locals l' x)); rewrite LocalsEq,(full_regs F RSI (@pool_cached c x X)); apply (evaluation_cache Eval),X.
    + exact (evaluation_fit Eval).
    + rewrite SP; eapply reserves_keeps; [exact (evaluation_reserved Eval)|exact Keep].
    + rewrite SP; eapply table_safe_sizes; [exact Sizes|eapply table_safe_fullFrame; [exact (evaluation_separate Eval)|exact F|exact TableFree]].
  - intros x X; rewrite (@localRegion_fullFrame _ _ c x d u F StackFree).
    eapply table_safe_sizes; [exact Sizes|eapply table_safe_fullFrame; [exact (stack_separate State X)|exact F|exact TableFree]].
Qed.
Print Assumptions stack_after_heap_frame.
End AguaLHeapStackFrame.
