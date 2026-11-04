(** Actual scan index increment, end comparison, and backward branch. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Hoare X64RegFrame X64BranchHoare X64CompilerBin
  AguaLOperands AguaLCompileExpr AguaLGenObserve AguaLGenContract AguaLGenPrimitive AguaLGenReadPrimitive AguaLGenCompare.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Hoare X64RegFrame X64BranchHoare X64CompilerBin
  AguaLOperands AguaLCompileExpr AguaLGenObserve AguaLGenContract AguaLGenPrimitive AguaLGenReadPrimitive AguaLGenCompare.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLScanAdvance.
Definition scanRegs := regUnion (oneReg RAX) (oneReg RDX).
Definition scanAdvance endOp begin := [Instruction (Bin Add (Reg RAX) (Imm 1));Instruction (Cmp (Reg RAX) endOp);jcc CB begin].
Theorem scanAdvance_correct endOp begin d endValue : operandValue d endOp=Some endValue -> OperandFree (oneReg RAX) endOp ->
  BranchTriple (scanAdvance endOp begin) begin (Z.ltb (U (add (regs d RAX) (W 1))) (U endValue)) (fun t=>t=d)
    (fun t=>RegValue (oneReg RAX) d t RAX (add (regs d RAX) (W 1))).
Proof.
  intros End Free; change (BranchTriple ([Instruction (Bin Add (Reg RAX) (Imm 1))]++[Instruction (Cmp (Reg RAX) endOp);jcc CB begin])
    begin (Z.ltb (U (add (regs d RAX) (W 1))) (U endValue)) (fun t=>t=d) (fun t=>RegValue (oneReg RAX) d t RAX (add (regs d RAX) (W 1)))).
  eapply triple_branch_bind; [apply (@aluOp_correct BAdd RAX (Imm 1) _ d (W 1)); reflexivity|].
  intros mid Advanced; eapply branch_weaken; [intros t Eq; exact Eq| |
    apply (@prefix_flags_branch [Instruction (Cmp (Reg RAX) endOp)] CB begin _ (fun t=>t=mid) (fun t=>RegFrame noRegs mid t))].
  - intros t Flags; constructor.
    + eapply frame_continue; [exact (rv_frame Advanced)|exact Flags|unfold noRegs; contradiction].
    + rewrite (rf_regs Flags RAX ltac:(unfold noRegs; tauto)); exact (rv_value Advanced).
  - eapply cmp_flags_correct with (A:=noRegs) (va:=regs mid RAX) (vb:=endValue); [reflexivity| |].
    + rewrite (operand_regFrame endOp (rv_frame Advanced) Free); exact End.
    + rewrite cmp_unsigned_below,(rv_value Advanced); reflexivity.
Qed.
Print Assumptions scanAdvance_correct.
End AguaLScanAdvance.
