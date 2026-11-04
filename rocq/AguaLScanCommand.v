(** Complete Scan8 command including its final local assignment, optional
    cache refresh, all unchanged source locals, and the resulting cache. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64RegFrame X64FullFrame AguaL AguaLArrayMemory AguaLTier
  AguaLCompileExpr AguaLExprContract AguaLHeapView AguaLRomRead AguaLGenContract AguaLCompileContext AguaLCompileStmt
  AguaLAllocationFacts AguaLLocalTarget AguaLLocalUpdate AguaLGenSet AguaLAssignmentCommand AguaLAssignmentState AguaLLocalState
  AguaLBulkByteSetup AguaLBulkCopyStep AguaLCopyWordPointers AguaLScanCode AguaLScanFinish.
Import ListNotations X64Words X64 X64Hoare X64Frames X64RegFrame X64FullFrame AguaLArrayMemory AguaLTier
  AguaLCompileExpr AguaLExprContract AguaLHeapView AguaLRomRead AguaLGenContract AguaLCompileContext AguaLCompileStmt
  AguaLAllocationFacts AguaLLocalTarget AguaLLocalUpdate AguaLGenSet AguaLAssignmentCommand AguaLAssignmentState AguaLLocalState
  AguaLBulkByteSetup AguaLBulkCopyStep AguaLCopyWordPointers AguaLScanCode AguaLScanFinish.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLScanCommand.
Definition scanValue l s classes index endValue := W (AguaL.scanN (AguaL.src8 (AguaL.heap l) s) classes (U index) (U endValue)).
Lemma assignment_after_scan c x d mid t v : RegFrame copyStepRegs d mid ->
  AssignmentResult c x (AguaL.Const (W 0)) mid v t -> AssignmentResult c x (AguaL.Const (W 0)) d v t.
Proof.
  intros Frame Update; constructor; [|exact (local_update_value Update)].
  assert (Prefix : FullFrame copyStepRegs (fun _=>False) d mid) by (apply full_from_register,Frame).
  assert (SP : regs mid RSP=regs d RSP) by
    (apply (rf_regs Frame); unfold copyStepRegs,copyPointerRegs,regUnion,oneReg; intuition discriminate).
  pose proof (local_update_frame Update) as Suffix.
  rewrite (@localRegion_fullFrame copyStepRegs (fun _=>False) c x d mid Prefix
    ltac:(unfold copyStepRegs,copyPointerRegs,regUnion,oneReg; intuition discriminate)) in Suffix.
  unfold footprint in Suffix|-*; rewrite SP in Suffix.
  pose proof (full_trans Prefix Suffix) as Whole.
  eapply full_weaken with (A:=regUnion copyStepRegs (regUnion (assignmentRegisters c x) (localRegisters c x)))
    (B:=union (fun _=>False) (union (footprint (exprContext c) d (AguaL.Const (W 0)) 0) (localRegion c x d)));
    [|intros q [No|Q]; [contradiction|exact Q]|exact Whole].
  intros r [Scratch|[Assignment|Local]]; [left; right; left; apply copy_step_scratch,Scratch|left; exact Assignment|right; exact Local].
Qed.
Theorem compile_scan_correct c path w l x s i e classes d index endValue : AllocationGood c ->
  ByteSetupInputs c w l d s i e index endValue -> U index<=U endValue -> U endValue<=sourceLength l s ->
  List.length classes=256%nat -> BytesAt (dmem d) classes (descriptor d (romOffset (exprContext c) classes)) ->
  localOwned c x d -> Triple (compileS c path (AguaL.Scan8 x s i e classes)) (fun t=>t=d)
    (fun t=>AssignmentResult c x (AguaL.Const (W 0)) d (scanValue l s classes index endValue) t /\
      (cachedVariable c x=true -> regs t RSI=tierBit (scanValue l s classes index endValue))).
Proof.
  intros Good Input Order Bound Size Classes Owned.
  change (Triple (AguaLCompileBlocks.AguaLCompileBlocks.scan8Code c path s i e classes++scanFinish c x) (fun t=>t=d)
    (fun t=>AssignmentResult c x (AguaL.Const (W 0)) d (scanValue l s classes index endValue) t /\
      (cachedVariable c x=true -> regs t RSI=tierBit (scanValue l s classes index endValue)))).
  eapply triple_bind; [exact (@scan8Code_correct c path w l s i e classes d index endValue Good Input Order Bound Size Classes)|].
  intros mid Scan; eapply triple_weaken; [intros t Eq; exact Eq| |apply (@scanFinish_correct c x mid (scanValue l s classes index endValue));
    [exact Good| |exact (rv_value Scan)]].
  - intros t [Update Mask]; split; [eapply assignment_after_scan; [exact (rv_frame Scan)|exact Update]|exact Mask].
  - eapply localOwned_regFrame; [exact (rv_frame Scan)|unfold copyStepRegs,copyPointerRegs,regUnion,oneReg; intuition discriminate|exact Owned].
Qed.
Theorem compile_scan_state c path w l x s i e classes d index endValue : AllocationGood c ->
  ByteSetupInputs c w l d s i e index endValue -> U index<=U endValue -> U endValue<=sourceLength l s ->
  List.length classes=256%nat -> BytesAt (dmem d) classes (descriptor d (romOffset (exprContext c) classes)) ->
  localOwned c x d -> LocalsAt c l d -> CachedTier (exprContext c) l d -> (x<localsCount c)%nat ->
  8*Z.of_nat (localsCount c)<=wordModulus ->
  Triple (compileS c path (AguaL.Scan8 x s i e classes)) (fun t=>t=d)
    (fun t=>AssignmentResult c x (AguaL.Const (W 0)) d (scanValue l s classes index endValue) t /\
      LocalsAt c (AguaL.setLoc l x (scanValue l s classes index endValue)) t /\
      CachedTier (exprContext c) (AguaL.setLoc l x (scanValue l s classes index endValue)) t).
Proof.
  intros Good Input Order Bound Size Classes Owned Locals Cache X Fit.
  eapply triple_weaken; [intros t Eq; exact Eq| |exact (@compile_scan_correct c path w l x s i e classes d index endValue Good Input Order Bound Size Classes Owned)].
  intros t [Update Mask]; split; [exact Update|split].
  - eapply locals_after_assignment; [exact Good|exact Locals|exact X| |exact Update].
    change (8*Z.of_nat (localsCount c+0)<=wordModulus); rewrite Nat.add_0_r; exact Fit.
  - destruct (cachedVariable c x) eqn:Cached.
    + eapply assignment_cached_cache; [exact Cached|apply Mask; reflexivity].
    + eapply assignment_uncached_cache; [exact Good|exact Cached|exact Cache|exact Update].
Qed.
Print Assumptions compile_scan_state.
End AguaLScanCommand.
