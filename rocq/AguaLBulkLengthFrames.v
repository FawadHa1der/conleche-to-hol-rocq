(** Both actual bulk length failures preserve byte memory and frame RAX. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Hoare X64RegFrame X64RegisterExit X64CompilerBin
  AguaLOperands AguaLCompileExpr AguaLGenObserve AguaLGenContract AguaLGenPrimitive AguaLGenReadPrimitive AguaLGenGuardFrames AguaLCompileBlocks.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Hoare X64RegFrame X64RegisterExit X64CompilerBin
  AguaLOperands AguaLCompileExpr AguaLGenObserve AguaLGenContract AguaLGenPrimitive AguaLGenReadPrimitive AguaLGenGuardFrames AguaLCompileBlocks.
Open Scope Z_scope.
Set Implicit Arguments.
From ConLeche Require Import AguaLBulkLength.
Import AguaLBulkLength.
Module AguaLBulkLengthFrames.
Theorem lenChk_error_frame c i n d index count : operandValue d (opnd c i)=Some index -> operandValue d (opnd c n)=Some count ->
  OperandFree (oneReg RAX) (opnd c i) -> U (regs d RAX)<U index+U count ->
  RegExits (lenChk c i n) "ca_error"%string (oneReg RAX) d.
Proof.
  intros Index Count Free Bound; destruct (Z_lt_ge_dec (U (regs d RAX)) (U count)) as [TooMany|Fits].
  - change (RegExits ([Instruction (Cmp (Reg RAX) (opnd c n));jcc CB "ca_error"%string]++
      [Instruction (Bin Sub (Reg RAX) (opnd c n));Instruction (Cmp (Reg RAX) (opnd c i));jcc CB "ca_error"%string])
      "ca_error"%string (oneReg RAX) d).
    apply reg_exits_suffix; eapply guard_true_exits with (va:=regs d RAX) (vb:=count); [reflexivity|exact Count|].
    rewrite cmp_unsigned_below; apply Z.ltb_lt; exact TooMany.
  - change (RegExits (lengthRemaining (opnd c n)++[Instruction (Cmp (Reg RAX) (opnd c i));jcc CB "ca_error"%string])
      "ca_error"%string (oneReg RAX) d).
    eapply reg_exits_prefix; [apply (@lengthRemaining_correct (opnd c n) d count); [exact Count|lia]|].
    intros mid Remaining; split; [exact (rv_frame Remaining)|]. eapply guard_true_exits with (va:=regs mid RAX) (vb:=index);
      [reflexivity|rewrite (operand_regFrame _ (rv_frame Remaining) Free); exact Index|].
    rewrite cmp_unsigned_below,(rv_value Remaining),remaining_unsigned by lia; apply Z.ltb_lt; lia.
Qed.
Print Assumptions lenChk_error_frame.
End AguaLBulkLengthFrames.
