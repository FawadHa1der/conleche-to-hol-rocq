(** Exact cached-tier assignment prefix: preserve the full value in RAX,
    refresh the masked RSI cache, then write the selected local destination. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64 X64Hoare X64Ownership X64Frames X64RegFrame X64FullFrame X64ExitHoare
  AguaL AguaLCompileExpr AguaLTier AguaLExprContract AguaLExprCorrect AguaLExprErrors AguaLGenContract AguaLGenTierLength
  AguaLCompileContext AguaLLocalTarget AguaLLocalUpdate AguaLPlainSet AguaLGenSet.
Import ListNotations X64 X64Hoare X64Ownership X64Frames X64RegFrame X64FullFrame X64ExitHoare
  AguaLCompileExpr AguaLTier AguaLExprContract AguaLExprCorrect AguaLExprErrors AguaLGenTierLength
  AguaLCompileContext AguaLLocalTarget AguaLLocalUpdate AguaLPlainSet AguaLGenSet.
Set Implicit Arguments.
Module AguaLCachedSet.
Definition cacheRegisters := regUnion scratch (oneReg RSI).
Definition cachedSet c x e := compileE (exprContext c) e 0++tregSet++[storeRax c x].
Theorem tregSet_correct d : Triple tregSet (fun t=>t=d) (fun t=>RegValue (oneReg RSI) d t RSI (tierBit (regs d RAX))).
Proof.
  change (Triple ([movRR RSI RAX]++tierDesc RSI) (fun t=>t=d) (fun t=>RegValue (oneReg RSI) d t RSI (tierBit (regs d RAX)))).
  eapply AguaLGenContract.AguaLGenContract.triple_bind with (Q:=fun t=>t=setReg d RSI (regs d RAX)).
  - eapply triple_weaken with (P:=fun t=>setReg t RSI (regs t RAX)=setReg d RSI (regs d RAX)) (Q:=fun t=>t=setReg d RSI (regs d RAX));
      [intros t Eq; subst t; reflexivity|intros t Eq; exact Eq|exact (@triple_movRR RSI RAX (fun t=>t=setReg d RSI (regs d RAX)))].
  - intros mid Eq; subst mid; eapply triple_weaken; [intros t Eq; exact Eq| |apply tier_mask_correct].
    intros t V; constructor.
    + eapply AguaLGenContract.AguaLGenContract.frame_continue; [apply rf_reg|exact (rv_frame V)|auto].
    + rewrite (rv_value V); cbn [regs setReg]; rewrite putReg_same; reflexivity.
Qed.
Theorem cachedSet_correct c w l d x e v budget : AguaL.evalE e l=AguaL.Ok v ->
  Pre (exprContext c) w l d e 0 budget -> localOwned c x d ->
  Triple (cachedSet c x e) (fun t=>t=d)
    (fun t=>LocalUpdateResult cacheRegisters (footprint (exprContext c) d e 0) c x d v t).
Proof.
  intros Eval P Owned; unfold cachedSet; eapply AguaLGenContract.AguaLGenContract.triple_bind;
    [eapply triple_keeps with (P:=fun t=>t=d); [reflexivity|exact (@compileE_correct (exprContext c) w l e 0 budget d v Eval P)]|].
  intros mid [V Keep]; eapply AguaLGenContract.AguaLGenContract.triple_bind; [exact (@tregSet_correct mid)|].
  intros cached Cache; assert (F : FullFrame cacheRegisters (footprint (exprContext c) d e 0) d cached).
  { eapply full_trans_same.
    - apply full_from_memory; intros; [left; assumption|exact (value_frame V)].
    - apply full_from_register; eapply rf_weaken; [intros r R; right; exact R|exact (rv_frame Cache)]. }
  eapply triple_weaken; [intros t Eq; exact Eq| |eapply storeRax_correct].
  - intros out Store; eapply local_after_fullFrame; [exact F|unfold cacheRegisters,regUnion,scratch,oneReg; intuition discriminate|exact Store].
  - rewrite (rf_regs (rv_frame Cache) RAX ltac:(unfold oneReg; discriminate)); exact (value_rax V).
  - eapply localOwned_regFrame; [exact (rv_frame Cache)|unfold oneReg; discriminate|].
    eapply localOwned_keeps_frame; [exact (value_frame V)|exact Keep|exact Owned].
Qed.
Theorem cachedSet_error c w l d x e err budget : AguaL.evalE e l=AguaL.Error err ->
  Pre (exprContext c) w l d e 0 budget -> Exits (cachedSet c x e) "ca_error"%string (fun t=>t=d).
Proof. intros Eval P; unfold cachedSet; apply exits_suffix; eapply compileE_error_correct; [exact Eval|exact P]. Qed.
Print Assumptions cachedSet_correct.
End AguaLCachedSet.
