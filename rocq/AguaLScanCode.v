(** Full actual Scan8 expression code, from range setup to the selected
    scanN index in RAX, with exact success and ca_error behavior. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64RegFrame X64ExitHoare AguaL AguaLArrayMemory
  AguaLCompileExpr AguaLHeapView AguaLRomRead AguaLGenObserve AguaLGenContract AguaLCompileContext AguaLAllocationFacts
  AguaLCompileBlocks AguaLBulkOperands AguaLBulkDescriptor AguaLCopyWordPointers AguaLBulkCopyStep AguaLBulkByteSetup
  AguaLScanAdvance AguaLScanIteration AguaLScanInvariant AguaLScanGuard AguaLScanRange AguaLScanSetup AguaLScanSetupErrors.
Import ListNotations X64Words X64 X64Hoare X64Frames X64RegFrame X64ExitHoare AguaLArrayMemory AguaLCompileExpr
  AguaLHeapView AguaLRomRead AguaLGenObserve AguaLGenContract AguaLCompileContext AguaLAllocationFacts AguaLCompileBlocks
  AguaLBulkOperands AguaLBulkDescriptor AguaLCopyWordPointers AguaLBulkCopyStep AguaLBulkByteSetup
  AguaLScanAdvance AguaLScanIteration AguaLScanInvariant AguaLScanGuard AguaLScanRange AguaLScanSetup AguaLScanSetupErrors.
Open Scope Z_scope.
Open Scope list_scope.
Set Implicit Arguments.
Module AguaLScanCode.
Lemma scan8_factor c path s i e classes : scan8Code c path s i e classes=scanSetup c s i e++
  guardedScan (label c path "L"%string) (label c path "X"%string) (romOffset (exprContext c) classes) (opnd c e).
Proof. unfold scan8Code,scanSetup,scanUpperCheck,guardedScan,scanGuard,scanIteration; reflexivity. Qed.
Theorem scan8Code_correct c path w l s i e classes d index endValue : AllocationGood c ->
  ByteSetupInputs c w l d s i e index endValue -> U index<=U endValue -> U endValue<=sourceLength l s ->
  List.length classes=256%nat -> BytesAt (dmem d) classes (descriptor d (romOffset (exprContext c) classes)) ->
  Triple (scan8Code c path s i e classes) (fun t=>t=d)
    (fun t=>RegValue copyStepRegs d t RAX (W (AguaL.scanN (AguaL.src8 (AguaL.heap l) s) classes (U index) (U endValue)))).
Proof.
  intros Good Input Order Bound Size Classes; rewrite scan8_factor.
  eapply triple_bind; [exact (@scanSetup_correct c w l s i e d index endValue Good Input Order Bound)|].
  intros ready Setup; pose proof (scan_setup_frame Setup) as Frame.
  assert (Pre : ScanLoopPre (AguaL.src8 (AguaL.heap l) s) classes (romOffset (exprContext c) classes) (opnd c e)
      ready endValue (Z.to_nat (U endValue-U index))).
  { constructor.
    - rewrite (rf_memory Frame),(scan_setup_source Setup); exact (proj2 (@source_parts (exprContext c) w l d s (bsi_array Input))).
    - rewrite (rf_memory Frame),(@descriptor_regFrame copyStepRegs d ready (romOffset (exprContext c) classes) Frame
        ltac:(unfold copyStepRegs,copyPointerRegs,regUnion,oneReg; intuition discriminate)); exact Classes.
    - exact Size.
    - apply block_operand_value; [exact (bsi_count_wf Input)|].
      eapply block_ready_frame; [exact Good|exact (bsi_count_wf Input)|exact copy_step_scratch|exact Frame|exact (bsi_count Input)].
    - eapply operandFree_mono with (B:=scratch); [exact scan_regs_scratch|apply block_operand_scratch_free,Good].
    - rewrite (scan_setup_index Setup),Z2Nat.id by lia; lia.
    - exact Bound. }
  eapply triple_weaken; [intros t Eq; exact Eq| |exact (@guardedScan_correct (AguaL.src8 (AguaL.heap l) s) classes
    (romOffset (exprContext c) classes) (opnd c e) ready endValue (Z.to_nat (U endValue-U index))
    (label c path "L"%string) (label c path "X"%string) Pre)].
  intros t Scan; constructor.
  - eapply frame_continue; [exact Frame|exact (rv_frame Scan)|intros r [A|B]; [left|right; right]; assumption].
  - rewrite (rv_value Scan),(scan_setup_index Setup); reflexivity.
Qed.
Theorem scan8Code_error c path w l s i e classes d index endValue : AllocationGood c ->
  ByteSetupInputs c w l d s i e index endValue -> (sourceLength l s<U endValue \/ U endValue<U index) ->
  Exits (scan8Code c path s i e classes) "ca_error"%string (fun t=>t=d).
Proof. intros Good Input Bad; rewrite scan8_factor; apply exits_suffix; exact (@scanSetup_error c w l s i e d index endValue Good Input Bad). Qed.
Print Assumptions scan8Code_correct.
Print Assumptions scan8Code_error.
End AguaLScanCode.
