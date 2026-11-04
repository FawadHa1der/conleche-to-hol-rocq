(** Successful expression execution preserves the shared state invariant.
    Ownership preservation comes from actual instruction semantics, not from
    assuming the invariant at the expression's continuation. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64Ownership AguaL AguaLCompilerLeaf AguaLOperands
  AguaLTemps AguaLCompileExpr AguaLCompileContext AguaLArithmetic AguaLTier AguaLHeapView AguaLExprContract
  AguaLAllocationFacts AguaLLocalTarget AguaLLocalState AguaLTableState AguaLWFLeafSafe AguaLEvaluationState.
Import ListNotations X64Words X64 X64Hoare X64Frames X64Ownership AguaLCompilerLeaf AguaLOperands
  AguaLTemps AguaLCompileExpr AguaLCompileContext AguaLArithmetic AguaLTier AguaLHeapView AguaLExprContract
  AguaLAllocationFacts AguaLLocalTarget AguaLLocalState AguaLTableState AguaLWFLeafSafe AguaLEvaluationState.
Set Implicit Arguments.
Module AguaLEvaluationFrame.
Lemma locals_frame c l d u A : AllocationGood c -> LocalsAt c l d -> LocalsSafe c d A ->
  Frame A d u -> LocalsAt c l u.
Proof.
  intros Good Locals Safe F x Bound; specialize (Locals x Bound).
  unfold localValue,localRM in *; destruct (lookupAlloc x (allocation c)) as [r|] eqn:Alloc.
  - cbn [operandValue] in *; rewrite (frame_regs F (proj1 (@allocation_reserved c Good x r Alloc))); exact Locals.
  - cbn [operandValue] in *.
    assert (Addr:addr u (localSlot x)=addr d (localSlot x)) by (rewrite !local_slot_offset,(frame_rsp F); reflexivity).
    rewrite Addr,(@frame_load A d u (addr d (localSlot x)) 8 F (Safe x Bound Alloc)); exact Locals.
Qed.
Lemma table_safe_frame c t w l d u A B : TableSafe c t w l d A -> Frame B d u -> TableSafe c t w l u A.
Proof.
  intros Safe F; constructor.
  - intros a Dom; eapply byteSafe_frame; [exact F|exact (safe_table_bytes Safe a Dom)].
  - intros a Dom; eapply wordSafe_frame; [exact F|exact (safe_table_words Safe a Dom)].
  - intros g Bound; rewrite (descriptor_frame _ F); exact (safe_table_globals Safe Bound).
  - rewrite (descriptor_frame _ F); exact (safe_table_rom Safe).
Qed.
Theorem evaluation_frame c t w l d u budget : EvaluationState c t w l d budget ->
  Frame (tempRegion (regs d RSP) (localsCount c) 0 budget) d u -> Keeps d u ->
  EvaluationState c t w l u budget.
Proof.
  intros State F Keep; constructor.
  - eapply table_state_frame; [exact (evaluation_table State)|exact (evaluation_separate State)|exact F].
  - eapply locals_frame; [exact (evaluation_allocation State)|exact (evaluation_locals State)| |exact F].
    apply locals_temp_safe; rewrite Nat.add_0_r; exact (evaluation_fit State).
  - exact (evaluation_allocation State).
  - eapply cachedTier_frame; [exact (evaluation_cache State)|exact F].
  - exact (evaluation_fit State).
  - rewrite (frame_rsp F); eapply reserves_keeps; [exact (evaluation_reserved State)|exact Keep].
  - rewrite (frame_rsp F); eapply table_safe_frame; [exact (evaluation_separate State)|exact F].
Qed.
Theorem evaluation_expression_frame c t w l d u budget e k : EvaluationState c t w l d budget ->
  (k+tempsE e<=budget)%nat -> Frame (footprint (exprContext c) d e k) d u -> Keeps d u ->
  EvaluationState c t w l u budget.
Proof.
  intros State Bound F Keep; eapply evaluation_frame; [exact State| |exact Keep].
  eapply frame_weaken; [|exact F]; unfold footprint; apply temp_mono; lia.
Qed.
Print Assumptions evaluation_expression_frame.
End AguaLEvaluationFrame.
