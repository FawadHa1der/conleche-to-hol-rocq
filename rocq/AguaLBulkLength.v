(** Actual bulk-operation length check, including both error branches.
    The two unsigned comparisons are equivalent to index+count<=length
    without overflowing the machine subtraction. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Hoare X64RegFrame X64ExitHoare X64CompilerBin
  AguaLOperands AguaLCompileExpr AguaLGenObserve AguaLGenContract AguaLGenPrimitive AguaLGenReadPrimitive AguaLGenGuardErrors AguaLCompileBlocks.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Hoare X64RegFrame X64ExitHoare X64CompilerBin
  AguaLOperands AguaLCompileExpr AguaLGenObserve AguaLGenContract AguaLGenPrimitive AguaLGenReadPrimitive AguaLGenGuardErrors AguaLCompileBlocks.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLBulkLength.
Definition lengthRemaining count := [Instruction (Cmp (Reg RAX) count);jcc CB "ca_error"%string;Instruction (Bin Sub (Reg RAX) count)].
Lemma operand_free_none o : OperandFree noRegs o.
Proof. destruct o as [[r|a]|z]; cbn [OperandFree]; unfold noRegs; try tauto; apply addressFree_none. Qed.
Theorem lengthRemaining_correct count d n : operandValue d count=Some n -> U n<=U (regs d RAX) ->
  Triple (lengthRemaining count) (fun t=>t=d) (fun t=>RegValue (oneReg RAX) d t RAX (sub (regs d RAX) n)).
Proof.
  intros Count Bound; change (Triple ([Instruction (Cmp (Reg RAX) count);jcc CB "ca_error"%string]++[Instruction (Bin Sub (Reg RAX) count)])
    (fun t=>t=d) (fun t=>RegValue (oneReg RAX) d t RAX (sub (regs d RAX) n))).
  eapply triple_bind; [eapply guard_false_correct with (va:=regs d RAX) (vb:=n); [reflexivity|exact Count|
    rewrite cmp_unsigned_below; apply Z.ltb_ge; exact Bound]|].
  intros mid Guard; eapply triple_weaken; [intros t E; exact E| |apply (@aluOp_correct BSub RAX count _ mid n);
    [reflexivity|rewrite (operand_regFrame count Guard (operand_free_none count)); exact Count]].
  intros t Sub; constructor.
  - eapply frame_continue; [eapply rf_weaken with (A:=noRegs); [unfold noRegs; contradiction|exact Guard]|exact (rv_frame Sub)|auto].
  - rewrite (rv_value Sub),(rf_regs Guard RAX ltac:(unfold noRegs; tauto)); reflexivity.
Qed.
Lemma remaining_unsigned length count : U count<=U length -> U (sub length count)=U length-U count.
Proof. intro H; rewrite sub_unsigned; apply Z.mod_small; pose proof (U_range length); pose proof (U_range count); lia. Qed.
Theorem lenChk_correct c i n d index count : operandValue d (opnd c i)=Some index -> operandValue d (opnd c n)=Some count ->
  OperandFree (oneReg RAX) (opnd c i) -> U index+U count<=U (regs d RAX) ->
  Triple (lenChk c i n) (fun t=>t=d) (fun t=>RegValue (oneReg RAX) d t RAX (sub (regs d RAX) count)).
Proof.
  intros Index Count Free Bound; assert (CountBound: U count<=U (regs d RAX)) by (pose proof (U_range index); lia).
  change (Triple (lengthRemaining (opnd c n)++[Instruction (Cmp (Reg RAX) (opnd c i));jcc CB "ca_error"%string])
    (fun t=>t=d) (fun t=>RegValue (oneReg RAX) d t RAX (sub (regs d RAX) count))).
  eapply triple_bind; [apply (@lengthRemaining_correct (opnd c n) d count); assumption|].
  intros mid Remaining; eapply triple_weaken; [intros t E; exact E| |eapply guard_false_correct with (va:=regs mid RAX) (vb:=index);
    [reflexivity|rewrite (operand_regFrame _ (rv_frame Remaining) Free); exact Index|]].
  - intros t Guard; constructor.
    + eapply frame_continue; [exact (rv_frame Remaining)|exact Guard|unfold noRegs; contradiction].
    + rewrite (rf_regs Guard RAX ltac:(unfold noRegs; tauto)); exact (rv_value Remaining).
  - rewrite cmp_unsigned_below,(rv_value Remaining),remaining_unsigned by exact CountBound; apply Z.ltb_ge; lia.
Qed.
Theorem lenChk_error c i n d index count : operandValue d (opnd c i)=Some index -> operandValue d (opnd c n)=Some count ->
  OperandFree (oneReg RAX) (opnd c i) -> U (regs d RAX)<U index+U count ->
  Exits (lenChk c i n) "ca_error"%string (fun t=>t=d).
Proof.
  intros Index Count Free Bound; destruct (Z_lt_ge_dec (U (regs d RAX)) (U count)) as [TooMany|Fits].
  - change (Exits ([Instruction (Cmp (Reg RAX) (opnd c n));jcc CB "ca_error"%string]++
      [Instruction (Bin Sub (Reg RAX) (opnd c n));Instruction (Cmp (Reg RAX) (opnd c i));jcc CB "ca_error"%string])
      "ca_error"%string (fun t=>t=d)).
    apply exits_suffix; eapply guard_true_exits with (va:=regs d RAX) (vb:=count); [reflexivity|exact Count|].
    rewrite cmp_unsigned_below; apply Z.ltb_lt; exact TooMany.
  - change (Exits (lengthRemaining (opnd c n)++[Instruction (Cmp (Reg RAX) (opnd c i));jcc CB "ca_error"%string])
      "ca_error"%string (fun t=>t=d)).
    eapply exits_prefix; [apply (@lengthRemaining_correct (opnd c n) d count); [exact Count|lia]|].
    intros mid Remaining; eapply guard_true_exits with (va:=regs mid RAX) (vb:=index);
      [reflexivity|rewrite (operand_regFrame _ (rv_frame Remaining) Free); exact Index|].
    rewrite cmp_unsigned_below,(rv_value Remaining),remaining_unsigned by lia; apply Z.ltb_lt; lia.
Qed.
Print Assumptions lenChk_correct.
Print Assumptions lenChk_error.
End AguaLBulkLength.
