(** Actual tiered bulk-descriptor prefix: operand move, low-bit mask,
    shift by three, and table-base addition. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Hoare X64RegFrame AguaL AguaLCompileExpr AguaLOperands AguaLLeafObservation
  AguaLGenContract AguaLGenTierLength AguaLTier AguaLCompileContext AguaLCompileBlocks AguaLBulkOperands AguaLScaledPointer AguaLLoadResultStep.
Import ListNotations X64Words X64 X64Hoare X64RegFrame AguaLCompileExpr AguaLOperands AguaLLeafObservation AguaLGenContract
  AguaLGenTierLength AguaLTier AguaLCompileContext AguaLCompileBlocks AguaLBulkOperands AguaLScaledPointer AguaLLoadResultStep.
Set Implicit Arguments.
Module AguaLBulkTier.
Definition tierDescriptor d v := W (U (regs d R15)+8*U (tierBit v)).
Theorem tierBlk_correct r d : r<>R15 -> Triple (tierBlk r) (fun t=>t=d)
  (fun t=>RegValue (oneReg r) d t r (tierDescriptor d (regs d r))).
Proof.
  intro Reserved; change (Triple (tierDesc r++scaleAdd r R15) (fun t=>t=d)
    (fun t=>RegValue (oneReg r) d t r (tierDescriptor d (regs d r)))).
  eapply triple_bind; [apply tier_mask_correct|]. intros mid Mask.
  eapply triple_weaken; [intros t E; exact E| |apply scaleAdd_correct; exact Reserved].
  intros t Scaled; constructor.
  - eapply frame_continue; [exact (rv_frame Mask)|exact (rv_frame Scaled)|auto].
  - rewrite (rv_value Scaled),(rv_value Mask),(rf_regs (rv_frame Mask) R15 ltac:(unfold oneReg; congruence)),scaled_pointer_value; reflexivity.
Qed.
Theorem warrDesc_tier_correct c r a e d v : r<>R15 -> isBlockOperand e=true ->
  Ready (leafContext (exprContext c)) e d v ->
  Triple (fst (warrDesc c r (AguaL.Tier a e))) (fun t=>t=d)
    (fun t=>RegValue (oneReg r) d t r (tierDescriptor d v)).
Proof.
  intros Reserved WF Value; cbn [warrDesc fst].
  eapply triple_bind; [eapply move_operand_reg with (v:=v); apply block_operand_value; assumption|].
  intros mid Move; eapply triple_weaken; [intros t E; exact E| |apply tierBlk_correct; exact Reserved].
  intros t Tier; constructor.
  - eapply frame_continue; [exact (rv_frame Move)|exact (rv_frame Tier)|auto].
  - rewrite (rv_value Tier),(rv_value Move); unfold tierDescriptor.
    rewrite (rf_regs (rv_frame Move) R15 ltac:(unfold oneReg; congruence)); reflexivity.
Qed.
Print Assumptions warrDesc_tier_correct.
End AguaLBulkTier.
