(** Exact Scan8 prefix: load source length, check end then start, and load
    the array or ROM base while retaining the checked index in RAX. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64RegFrame AguaL AguaLOperands AguaLCompileExpr
  AguaLHeapView AguaLRomRead AguaLGenObserve AguaLGenContract AguaLCompileContext AguaLAllocationFacts AguaLCompileBlocks
  AguaLBulkOperands AguaLBulkDescriptor AguaLCopyWordPointers AguaLBulkCopyStep AguaLBulkByteSource AguaLBulkByteSetup
  AguaLScanAdvance AguaLScanRange.
Import ListNotations X64Words X64 X64Hoare X64Frames X64RegFrame AguaLOperands AguaLCompileExpr AguaLHeapView AguaLRomRead
  AguaLGenObserve AguaLGenContract AguaLCompileContext AguaLAllocationFacts AguaLCompileBlocks AguaLBulkOperands AguaLBulkDescriptor
  AguaLCopyWordPointers AguaLBulkCopyStep AguaLBulkByteSource AguaLBulkByteSetup AguaLScanAdvance AguaLScanRange.
Open Scope Z_scope.
Open Scope list_scope.
Set Implicit Arguments.
Module AguaLScanSetup.
Definition scanSetup c s i e := [srcLen (exprContext c) RDX s]++scanUpperCheck (opnd c e) (RM (Reg RDX))++
  scanUpperCheck (opnd c i) (opnd c e)++[srcBase (exprContext c) s].
Record ScanSetupResult d source index t : Prop := {
  scan_setup_frame : RegFrame copyStepRegs d t;
  scan_setup_source : regs t RCX=source;
  scan_setup_index : regs t RAX=index
}.
Lemma scan_regs_scratch r : scanRegs r->scratch r.
Proof. intros [A|B]; unfold oneReg in *; subst r; unfold scratch; auto. Qed.
Theorem scanSetup_correct c w l s i e d index endValue : AllocationGood c ->
  ByteSetupInputs c w l d s i e index endValue -> U index<=U endValue -> U endValue<=sourceLength l s ->
  Triple (scanSetup c s i e) (fun t=>t=d) (fun t=>ScanSetupResult d (sourceBaseWord (exprContext c) w d s) index t).
Proof.
  intros Good Input Order Bound; unfold scanSetup; eapply triple_bind;
    [exact (@source_length_value (exprContext c) w l d s RDX (bsi_array Input))|].
  intros loaded Load.
  assert (LI : ByteSetupInputs c w l loaded s i e index endValue).
  { eapply byte_inputs_frame with (A:=oneReg RDX); [exact Good|intros r Eq; right; right; exact Eq|exact (rv_frame Load)|exact Input]. }
  eapply triple_bind; [apply (@scanUpperCheck_correct (opnd c e) (RM (Reg RDX)) loaded endValue (W (sourceLength l s)))|].
  - apply block_operand_value; [exact (bsi_count_wf LI)|exact (bsi_count LI)].
  - cbn [operandValue]; rewrite (rv_value Load); reflexivity.
  - change (~oneReg RAX RDX); unfold oneReg; discriminate.
  - rewrite (@source_length_unsigned (exprContext c) w l d s (bsi_array Input)); exact Bound.
  - intros ending End.
    assert (Ended : RegFrame scanRegs d ending).
    { eapply rf_weaken with (A:=regUnion (oneReg RDX) (oneReg RAX));
        [intros r [A|B]; [right|left]; assumption|exact (rf_trans (rv_frame Load) (rv_frame End))]. }
    assert (EI : ByteSetupInputs c w l ending s i e index endValue).
    { eapply byte_inputs_frame with (A:=scanRegs); [exact Good|exact scan_regs_scratch|exact Ended|exact Input]. }
    eapply triple_bind; [apply (@scanUpperCheck_correct (opnd c i) (opnd c e) ending index endValue)|].
    + apply block_operand_value; [exact (bsi_index_wf EI)|exact (bsi_index EI)].
    + apply block_operand_value; [exact (bsi_count_wf EI)|exact (bsi_count EI)].
    + apply block_operand_rax_free,Good.
    + exact Order.
    + intros started Start.
      assert (Started : RegFrame scanRegs d started) by
        (eapply frame_continue; [exact Ended|exact (rv_frame Start)|intros r A; left; exact A]).
      assert (SI : ByteSetupInputs c w l started s i e index endValue).
      { eapply byte_inputs_frame with (A:=scanRegs); [exact Good|exact scan_regs_scratch|exact Started|exact Input]. }
      eapply triple_weaken; [intros t Eq; exact Eq| |exact (@source_base_value (exprContext c) w l started s (bsi_array SI))].
      intros t Base; constructor.
      * eapply rf_weaken with (A:=regUnion scanRegs (oneReg RCX));
          [intros r [[A|B]|C]; [left|right; right|right; left]; assumption|exact (rf_trans Started (rv_frame Base))].
      * rewrite (rv_value Base),(@source_base_regFrame (exprContext c) w d started s scanRegs Started ltac:(unfold scanRegs,regUnion,oneReg; intuition discriminate)); reflexivity.
      * rewrite (rf_regs (rv_frame Base) RAX ltac:(unfold oneReg; discriminate)); exact (rv_value Start).
Qed.
Print Assumptions scanSetup_correct.
End AguaLScanSetup.
