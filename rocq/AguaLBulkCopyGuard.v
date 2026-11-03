(** Actual zero-count guard plus the full concrete copy loop. The guard
    skips every data read/store when the remaining count is zero. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Hoare X64RegFrame X64BranchHoare X64ShortCircuit
  AguaLOperands AguaLCompileExpr AguaLGenReadPrimitive AguaLGenCompare AguaLBulkCopyBranch AguaLBulkCopyMemory
  AguaLBulkCopyInvariant AguaLBulkCopyLoop AguaLBulkCopyFrames.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Hoare X64RegFrame X64BranchHoare X64ShortCircuit
  AguaLOperands AguaLCompileExpr AguaLGenReadPrimitive AguaLGenCompare AguaLBulkCopyBranch AguaLBulkCopyMemory
  AguaLBulkCopyInvariant AguaLBulkCopyLoop AguaLBulkCopyFrames.
Set Implicit Arguments.
Module AguaLBulkCopyGuard.
Definition copyGuard endAddr finish := [Instruction (Cmp (Reg RCX) (RM (Mem endAddr)));jcc CAE finish].
Definition guardedCopy kind delta begin finish endAddr := copyGuard endAddr finish++
  copyLoop kind (Z.of_nat delta) begin endAddr++[Label finish].
Lemma copy_guard_take delta n d endAddr endValue : CopyLoopPre delta n d endAddr endValue ->
  negb (Z.ltb (U (regs d RCX)) (U endValue))=Nat.eqb n 0.
Proof.
  intro P; rewrite (cl_end P),offset_unsigned by exact (cl_fit P).
  destruct n as [|n]; cbn [Nat.eqb].
  - rewrite Nat.mul_0_r; cbn [Z.of_nat]; rewrite Z.add_0_r,Z.ltb_irrefl; reflexivity.
  - apply negb_false_iff,Z.ltb_lt; pose proof (cl_positive P); rewrite Nat2Z.inj_mul,Nat2Z.inj_succ; nia.
Qed.
Theorem copyGuard_correct delta n d endAddr endValue finish : CopyLoopPre delta n d endAddr endValue ->
  BranchTriple (copyGuard endAddr finish) finish (Nat.eqb n 0) (fun t=>t=d) (fun t=>RegFrame noRegs d t).
Proof.
  intro P; unfold copyGuard; apply (@prefix_flags_branch [Instruction (Cmp (Reg RCX) (RM (Mem endAddr)))] CAE finish _ _ _).
  eapply cmp_flags_correct with (A:=noRegs) (va:=regs d RCX) (vb:=endValue).
  - reflexivity.
  - cbn [operandValue]; rewrite (cl_saved P); cbn [option_map]; rewrite W_U; reflexivity.
  - rewrite cmp_unsigned_above_equal; exact (copy_guard_take P).
Qed.
Theorem guardedCopy_correct kind delta n begin finish endAddr d endValue final :
  CopyMemory kind delta n (dmem d) (regs d RCX) (regs d RDX) final -> CopyLoopPre delta n d endAddr endValue ->
  Triple (guardedCopy kind delta begin finish endAddr) (fun t=>t=d) (fun t=>CopyLoopResult delta n d final t).
Proof.
  intros Memory P; unfold guardedCopy; destruct n as [|n].
  - pose proof (@copy_zero_memory kind delta _ _ _ _ Memory) as Final; subst final.
    change (BranchTriple (copyGuard endAddr finish++copyLoop kind (Z.of_nat delta) begin endAddr++[Label finish]) finish
      (andb (negb true) false) (fun t=>t=d) (fun t=>CopyLoopResult delta 0 d (dmem d) t)).
    eapply branch_skip; [exact (@copyGuard_correct delta 0 d endAddr endValue finish P)|].
    intros mid Guard; apply copy_zero_result; exact Guard.
  - change (BranchTriple (copyGuard endAddr finish++copyLoop kind (Z.of_nat delta) begin endAddr++[Label finish]) finish
      (andb (negb false) false) (fun t=>t=d) (fun t=>CopyLoopResult delta (Datatypes.S n) d final t)).
    eapply branch_skip; [exact (@copyGuard_correct delta (Datatypes.S n) d endAddr endValue finish P)|].
    intros mid Guard; eapply triple_weaken; [intros t E; exact E| |apply copyLoop_nonempty with (endValue:=endValue)].
    + intros t Loop; eapply copy_result_noRegs; [exact Guard|exact Loop].
    + eapply copy_memory_noRegs; [exact Guard|exact Memory].
    + eapply copy_pre_noRegs; [exact P|exact Guard].
Qed.
Print Assumptions guardedCopy_correct.
End AguaLBulkCopyGuard.
