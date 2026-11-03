(** Strong cached assignment result retaining the actual masked RSI value. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64 X64Hoare X64Ownership X64Frames X64RegFrame X64FullFrame X64ExitHoare
  AguaL AguaLCompileExpr AguaLTier AguaLExprContract AguaLExprCorrect AguaLExprErrors AguaLGenContract AguaLGenTierLength
  AguaLCompileContext AguaLLocalTarget AguaLLocalUpdate AguaLPlainSet AguaLGenSet AguaLCachedSet.
Import ListNotations X64 X64Hoare X64Ownership X64Frames X64RegFrame X64FullFrame X64ExitHoare
  AguaLCompileExpr AguaLTier AguaLExprContract AguaLExprCorrect AguaLExprErrors AguaLGenTierLength
  AguaLCompileContext AguaLLocalTarget AguaLLocalUpdate AguaLPlainSet AguaLGenSet AguaLCachedSet.
Set Implicit Arguments.
Module AguaLCachedSetMask.
Theorem cachedSet_mask_correct c w l d x e v budget : AguaL.evalE e l=AguaL.Ok v ->
  Pre (exprContext c) w l d e 0 budget -> localOwned c x d -> ~localRegisters c x RSI ->
  Triple (cachedSet c x e) (fun t=>t=d)
    (fun t=>LocalUpdateResult cacheRegisters (footprint (exprContext c) d e 0) c x d v t /\ regs t RSI=tierBit v).
Proof.
  intros Eval P Owned Target; unfold cachedSet; eapply AguaLGenContract.AguaLGenContract.triple_bind;
    [eapply triple_keeps with (P:=fun t=>t=d); [reflexivity|exact (@compileE_correct (exprContext c) w l e 0 budget d v Eval P)]|].
  intros mid [V Keep]; eapply AguaLGenContract.AguaLGenContract.triple_bind; [exact (@tregSet_correct mid)|].
  intros cached Cache; assert (F : FullFrame cacheRegisters (footprint (exprContext c) d e 0) d cached).
  { eapply full_trans_same.
    - apply full_from_memory; intros; [left; assumption|exact (value_frame V)].
    - apply full_from_register; eapply rf_weaken; [intros r R; right; exact R|exact (rv_frame Cache)]. }
  eapply triple_weaken; [intros t Eq; exact Eq| |eapply storeRax_correct].
  - intros out Store; split.
    + eapply local_after_fullFrame; [exact F|unfold cacheRegisters,regUnion,scratch,oneReg; intuition discriminate|exact Store].
    + rewrite (full_regs (local_store_frame Store) RSI Target),(rv_value Cache),(value_rax V); reflexivity.
  - rewrite (rf_regs (rv_frame Cache) RAX ltac:(unfold oneReg; discriminate)); exact (value_rax V).
  - eapply localOwned_regFrame; [exact (rv_frame Cache)|unfold oneReg; discriminate|].
    eapply localOwned_keeps_frame; [exact (value_frame V)|exact Keep|exact Owned].
Qed.
Print Assumptions cachedSet_mask_correct.
End AguaLCachedSetMask.
