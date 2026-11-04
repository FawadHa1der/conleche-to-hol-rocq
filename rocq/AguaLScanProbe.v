(** Actual scan class test and early-exit branch after the two concrete
    byte loads. The result preserves the current source index in RAX. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Hoare X64RegFrame X64BranchHoare
  AguaL AguaLArrayMemory AguaLHeapView AguaLOperands AguaLCompileExpr AguaLGenReadPrimitive AguaLGenCompare
  AguaLCopyByteArrays AguaLScanRead.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Hoare X64RegFrame X64BranchHoare
  AguaLArrayMemory AguaLHeapView AguaLOperands AguaLCompileExpr AguaLGenReadPrimitive AguaLGenCompare AguaLCopyByteArrays AguaLScanRead.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLScanProbe.
Definition scanProbe off finish := scanRead off++[Instruction (Cmp (Reg RDX) (Imm 0));jcc CNE finish].
Theorem scanProbe_correct off finish d bs classes b : BytesAt (dmem d) bs (regs d RCX) ->
  BytesAt (dmem d) classes (descriptor d off) -> List.length classes=256%nat ->
  AguaL.getZ bs (U (regs d RAX))=Some b ->
  BranchTriple (scanProbe off finish) finish (negb (Z.eqb (UB (AguaL.getD (B 0) classes (UB b))) 0)) (fun t=>t=d)
    (fun t=>RegValue (oneReg RDX) d t RDX (W (UB (AguaL.getD (B 0) classes (UB b))))).
Proof.
  intros Bytes Classes Size Read; unfold scanProbe; eapply triple_branch_bind;
    [exact (@scanRead_arrays off d bs classes b Bytes Classes Size Read)|].
  intros mid Probe; eapply branch_weaken; [intros t Eq; exact Eq| |
    apply (@prefix_flags_branch [Instruction (Cmp (Reg RDX) (Imm 0))] CNE finish _ (fun t=>t=mid) (fun t=>RegFrame noRegs mid t))].
  - intros t Flags; constructor.
    + eapply AguaLGenContract.AguaLGenContract.frame_continue; [exact (rv_frame Probe)|exact Flags|unfold noRegs; contradiction].
    + rewrite (rf_regs Flags RDX ltac:(unfold noRegs; tauto)); exact (rv_value Probe).
  - eapply cmp_flags_correct with (A:=noRegs) (va:=regs mid RDX) (vb:=W 0); [reflexivity|reflexivity|].
    rewrite cmp_not_equal,(rv_value Probe); unfold eqb; rewrite byte_word_value; reflexivity.
Qed.
Print Assumptions scanProbe_correct.
End AguaLScanProbe.
