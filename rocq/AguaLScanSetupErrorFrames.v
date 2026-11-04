(** Exact Scan8 setup errors: end beyond the byte source or start beyond
    end. Both paths reach the emitted ca_error target. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64RegFrame X64RegisterExit AguaLOperands AguaLCompileExpr
  AguaLHeapView AguaLRomRead AguaLCompileContext AguaLAllocationFacts AguaLCompileBlocks AguaLBulkOperands
  AguaLBulkByteSource AguaLBulkByteSetup AguaLScanAdvance AguaLScanRange AguaLScanRangeFrames AguaLScanSetup.
Import ListNotations X64Words X64 X64Hoare X64Frames X64RegFrame X64RegisterExit AguaLOperands AguaLCompileExpr
  AguaLHeapView AguaLRomRead AguaLCompileContext AguaLAllocationFacts AguaLCompileBlocks AguaLBulkOperands
  AguaLBulkByteSource AguaLBulkByteSetup AguaLScanAdvance AguaLScanRange AguaLScanRangeFrames AguaLScanSetup.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLScanSetupErrorFrames.
Theorem scanSetup_error_frame c w l s i e d index endValue : AllocationGood c ->
  ByteSetupInputs c w l d s i e index endValue -> (sourceLength l s<U endValue \/ U endValue<U index) ->
  RegExits (scanSetup c s i e) "ca_error"%string scanRegs d.
Proof.
  intros Good Input Bad; unfold scanSetup; eapply reg_exits_prefix;
    [exact (@source_length_value (exprContext c) w l d s RDX (bsi_array Input))|].
  intros loaded Load; split; [eapply rf_weaken; [intros r Eq; right; exact Eq|exact (rv_frame Load)]|].
  assert (LI : ByteSetupInputs c w l loaded s i e index endValue).
  { eapply byte_inputs_frame with (A:=oneReg RDX); [exact Good|intros r Eq; right; right; exact Eq|exact (rv_frame Load)|exact Input]. }
  destruct (Z_le_gt_dec (U endValue) (sourceLength l s)) as [Bound|Fails].
  - eapply reg_exits_prefix; [apply (@scanUpperCheck_correct (opnd c e) (RM (Reg RDX)) loaded endValue (W (sourceLength l s)))|].
    + apply block_operand_value; [exact (bsi_count_wf LI)|exact (bsi_count LI)].
    + cbn [operandValue]; rewrite (rv_value Load); reflexivity.
    + change (~oneReg RAX RDX); unfold oneReg; discriminate.
    + rewrite (@source_length_unsigned (exprContext c) w l d s (bsi_array Input)); exact Bound.
    + intros ending End; split; [eapply rf_weaken; [intros r Eq; left; exact Eq|exact (rv_frame End)]|]. apply reg_exits_suffix.
      assert (Ended : RegFrame scanRegs d ending).
      { eapply rf_weaken with (A:=regUnion (oneReg RDX) (oneReg RAX));
          [intros r [A|B]; [right|left]; assumption|exact (rf_trans (rv_frame Load) (rv_frame End))]. }
      assert (EI : ByteSetupInputs c w l ending s i e index endValue).
      { eapply byte_inputs_frame with (A:=scanRegs); [exact Good|exact scan_regs_scratch|exact Ended|exact Input]. }
      eapply reg_exits_weaken with (A:=oneReg RAX); [intros r Eq; left; exact Eq|].
      apply (@scanUpperCheck_error_frame (opnd c i) (opnd c e) ending index endValue).
      * apply block_operand_value; [exact (bsi_index_wf EI)|exact (bsi_index EI)].
      * apply block_operand_value; [exact (bsi_count_wf EI)|exact (bsi_count EI)].
      * apply block_operand_rax_free,Good.
      * lia.
  - apply reg_exits_suffix; eapply reg_exits_weaken with (A:=oneReg RAX); [intros r Eq; left; exact Eq|].
      apply (@scanUpperCheck_error_frame (opnd c e) (RM (Reg RDX)) loaded endValue (W (sourceLength l s))).
    + apply block_operand_value; [exact (bsi_count_wf LI)|exact (bsi_count LI)].
    + cbn [operandValue]; rewrite (rv_value Load); reflexivity.
    + change (~oneReg RAX RDX); unfold oneReg; discriminate.
    + rewrite (@source_length_unsigned (exprContext c) w l d s (bsi_array Input)); lia.
Qed.
Print Assumptions scanSetup_error_frame.
End AguaLScanSetupErrorFrames.
