(** Exact scan range failures retain their actual register frame. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64 X64Parse X64Hoare X64RegFrame X64RegisterExit AguaL
  AguaLOperands AguaLCompileExpr AguaLCompilerCmp AguaLCompilerBool AguaLCompilerCompare AguaLGenObserve AguaLGenContract
  AguaLGenReadPrimitive AguaLGenGuardFrames AguaLLoadResultStep.
Import ListNotations X64Words X64 X64Parse X64Hoare X64RegFrame X64RegisterExit AguaLOperands AguaLCompileExpr
  AguaLCompilerCmp AguaLCompilerBool AguaLCompilerCompare AguaLGenObserve AguaLGenContract AguaLGenReadPrimitive AguaLGenGuardFrames AguaLLoadResultStep.
Open Scope Z_scope.
Set Implicit Arguments.
From ConLeche Require Import AguaLScanRange.
Import AguaLScanRange.
Module AguaLScanRangeFrames.
Theorem scanUpperCheck_error_frame value limit d v bound : operandValue d value=Some v -> operandValue d limit=Some bound ->
  OperandFree (oneReg RAX) limit -> U bound<U v ->
  RegExits (scanUpperCheck value limit) "ca_error"%string (oneReg RAX) d.
Proof.
  intros Value Limit Free Bound; change (RegExits ([Instruction (Mov64 (Reg RAX) value)]++[Instruction (Cmp (Reg RAX) limit);jcc CA "ca_error"%string])
    "ca_error"%string (oneReg RAX) d).
  eapply reg_exits_prefix; [apply move_operand_reg,Value|].
  intros mid Move; split; [exact (rv_frame Move)|]. eapply guard_true_exits with (va:=regs mid RAX) (vb:=bound);
    [reflexivity|rewrite (operand_regFrame limit (rv_frame Move) Free); exact Limit|].
  rewrite compare_above,(rv_value Move); apply negb_true_iff,Z.leb_gt,Bound.
Qed.
Print Assumptions scanUpperCheck_error_frame.
End AguaLScanRangeFrames.
