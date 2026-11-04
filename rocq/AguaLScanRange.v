(** Exact scan upper-bound checks, including the concrete ca_error path. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64 X64Parse X64Hoare X64RegFrame X64ExitHoare AguaL
  AguaLOperands AguaLCompileExpr AguaLCompilerCmp AguaLCompilerBool AguaLCompilerCompare AguaLGenObserve AguaLGenContract
  AguaLGenReadPrimitive AguaLGenGuardErrors AguaLLoadResultStep.
Import ListNotations X64Words X64 X64Parse X64Hoare X64RegFrame X64ExitHoare AguaLOperands AguaLCompileExpr
  AguaLCompilerCmp AguaLCompilerBool AguaLCompilerCompare AguaLGenObserve AguaLGenContract AguaLGenReadPrimitive AguaLGenGuardErrors AguaLLoadResultStep.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLScanRange.
Definition scanUpperCheck value limit := [Instruction (Mov64 (Reg RAX) value);Instruction (Cmp (Reg RAX) limit);jcc CA "ca_error"%string].
Lemma compare_above a b : test CA (subFlags a b (sub a b))=negb (U a<=?U b).
Proof.
  change (test (negCC (cmpCC AguaL.Ule)) (subFlags a b (sub a b))=negb (U a<=?U b)).
  rewrite test_negCC,cmpCC_correct; reflexivity.
Qed.
Theorem scanUpperCheck_correct value limit d v bound : operandValue d value=Some v -> operandValue d limit=Some bound ->
  OperandFree (oneReg RAX) limit -> U v<=U bound ->
  Triple (scanUpperCheck value limit) (fun t=>t=d) (fun t=>RegValue (oneReg RAX) d t RAX v).
Proof.
  intros Value Limit Free Bound; change (Triple ([Instruction (Mov64 (Reg RAX) value)]++[Instruction (Cmp (Reg RAX) limit);jcc CA "ca_error"%string])
    (fun t=>t=d) (fun t=>RegValue (oneReg RAX) d t RAX v)).
  eapply triple_bind; [apply move_operand_reg,Value|].
  intros mid Move; eapply triple_weaken; [intros t Eq; exact Eq| |eapply guard_false_correct with (va:=regs mid RAX) (vb:=bound);
    [reflexivity|rewrite (operand_regFrame limit (rv_frame Move) Free); exact Limit|]].
  - intros t Guard; constructor.
    + eapply frame_continue; [exact (rv_frame Move)|exact Guard|unfold noRegs; contradiction].
    + rewrite (rf_regs Guard RAX ltac:(unfold noRegs; tauto)); exact (rv_value Move).
  - rewrite compare_above,(rv_value Move); apply negb_false_iff,Z.leb_le,Bound.
Qed.
Theorem scanUpperCheck_error value limit d v bound : operandValue d value=Some v -> operandValue d limit=Some bound ->
  OperandFree (oneReg RAX) limit -> U bound<U v ->
  Exits (scanUpperCheck value limit) "ca_error"%string (fun t=>t=d).
Proof.
  intros Value Limit Free Bound; change (Exits ([Instruction (Mov64 (Reg RAX) value)]++[Instruction (Cmp (Reg RAX) limit);jcc CA "ca_error"%string])
    "ca_error"%string (fun t=>t=d)).
  eapply exits_prefix; [apply move_operand_reg,Value|].
  intros mid Move; eapply guard_true_exits with (va:=regs mid RAX) (vb:=bound);
    [reflexivity|rewrite (operand_regFrame limit (rv_frame Move) Free); exact Limit|].
  rewrite compare_above,(rv_value Move); apply negb_true_iff,Z.leb_gt,Bound.
Qed.
Print Assumptions scanUpperCheck_correct.
Print Assumptions scanUpperCheck_error.
End AguaLScanRange.
