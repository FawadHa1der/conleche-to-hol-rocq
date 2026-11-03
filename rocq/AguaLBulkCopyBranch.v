(** One complete emitted copy-loop iteration, including the real compare
    and backward branch. The saved end pointer survives the concrete store
    by an explicit byte-separation proof. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64MemoryFrames X64Hoare X64Frames X64RegFrame X64FullFrame
  X64BranchHoare AguaLCompilerLeaf AguaLOperands AguaLCompileExpr AguaLCompilerRead AguaLHeapView AguaLGenObserve AguaLGenReadPrimitive
  AguaLGenCompare AguaLCompileBlocks AguaLBulkCopyStep.
Import ListNotations X64Words X64 X64Parse X64Proofs X64MemoryFrames X64Hoare X64Frames X64RegFrame X64FullFrame X64BranchHoare
  AguaLCompilerLeaf AguaLOperands AguaLCompileExpr AguaLCompilerRead AguaLHeapView AguaLGenObserve AguaLGenReadPrimitive AguaLGenCompare AguaLCompileBlocks AguaLBulkCopyStep.
Set Implicit Arguments.
Module AguaLBulkCopyBranch.
Definition copyLoop kind step begin endAddr := [Label begin]++copyStep kind step++
  [Instruction (Cmp (Reg RCX) (RM (Mem endAddr)));jcc CB begin].
Lemma copy64_loop_layout begin endAddr : copy64Loop begin endAddr=copyLoop Read64 8 begin endAddr.
Proof. reflexivity. Qed.
Lemma copy8w_loop_layout begin endAddr : copy8wLoop begin endAddr=copyLoop Read8 1 begin endAddr.
Proof. reflexivity. Qed.
Lemma addr_fullFrame A B d t a : FullFrame A B d t -> AddressFree A a -> addr t a=addr d a.
Proof.
  intros F [Base Index]; unfold addr; rewrite (full_regs F _ Base).
  destruct (index a) as [[r scale]|]; [rewrite (full_regs F _ Index)|]; reflexivity.
Qed.
Lemma copy_end_preserved step d v t endAddr endValue : CopyStepResult step d v t ->
  AddressFree copyStepRegs endAddr -> wordSafe (region (addr d (slot RDX 0)) 8) (addr d endAddr) ->
  load 8 (dmem d) (addr d endAddr)=Some (U endValue) -> load 8 (dmem t) (addr t endAddr)=Some (U endValue).
Proof.
  intros Step Free Separate End; rewrite (addr_fullFrame (copy_step_frame Step) Free).
  replace (load 8 (dmem t) (addr d endAddr)) with (load 8 (dmem d) (addr d endAddr)); [exact End|].
  symmetry; apply load_ext; intros b B; apply (full_memory (copy_step_frame Step)),Separate,B.
Qed.
Lemma copy_step_after_flags step d mid t v : CopyStepResult step d v mid -> RegFrame noRegs mid t -> CopyStepResult step d v t.
Proof.
  intros Step Flags; constructor.
  - eapply full_trans_same; [exact (copy_step_frame Step)|apply full_from_register; eapply rf_weaken with (A:=noRegs);
      [unfold noRegs; contradiction|exact Flags]].
  - rewrite (rf_memory Flags); exact (copy_step_memory Step).
  - rewrite (rf_regs Flags RCX ltac:(unfold noRegs; tauto)); exact (copy_step_source Step).
  - rewrite (rf_regs Flags RDX ltac:(unfold noRegs; tauto)); exact (copy_step_destination Step).
  - rewrite (rf_regs Flags RAX ltac:(unfold noRegs; tauto)); exact (copy_step_value Step).
Qed.
Theorem copyLoop_iteration kind step begin endAddr d v endValue :
  load (AguaLCompilerRead.AguaLCompilerRead.readWidth kind) (dmem d) (addr d (slot RCX 0))=Some (U v) ->
  (exists old,load 8 (dmem d) (addr d (slot RDX 0))=Some old) ->
  AddressFree copyStepRegs endAddr -> wordSafe (region (addr d (slot RDX 0)) 8) (addr d endAddr) ->
  load 8 (dmem d) (addr d endAddr)=Some (U endValue) ->
  BranchTriple (copyLoop kind step begin endAddr) begin (Z.ltb (U (add (regs d RCX) (W step))) (U endValue))
    (fun t=>t=d) (fun t=>CopyStepResult step d v t).
Proof.
  intros Read Owned Free Separate End; unfold copyLoop; eapply triple_branch; [apply label_triple|].
  eapply triple_branch_bind; [apply (@copyStep_correct kind step d v); assumption|].
  intros mid Step; eapply branch_weaken; [intros t E; exact E| |apply (@prefix_flags_branch [Instruction (Cmp (Reg RCX) (RM (Mem endAddr)))] CB begin _ (fun t=>t=mid) (fun t=>RegFrame noRegs mid t))].
  - intros t Flags; eapply copy_step_after_flags; [exact Step|exact Flags].
  - eapply cmp_flags_correct with (A:=noRegs) (va:=regs mid RCX) (vb:=endValue).
    + reflexivity.
    + cbn [operandValue]; rewrite (@copy_end_preserved step d v mid endAddr endValue Step Free Separate End).
      cbn [option_map]; rewrite W_U; reflexivity.
    + rewrite cmp_unsigned_below,(copy_step_source Step); reflexivity.
Qed.
Print Assumptions copyLoop_iteration.
End AguaLBulkCopyBranch.
