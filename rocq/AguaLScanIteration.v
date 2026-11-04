(** One complete concrete scan iteration, including early exit, index
    increment, backward branch, and its local finish label. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64 X64Parse X64Hoare X64RegFrame X64BranchHoare X64ShortCircuit
  AguaL AguaLArrayMemory AguaLHeapView AguaLOperands AguaLGenObserve AguaLCompileBlocks
  AguaLScanRead AguaLScanProbe AguaLScanAdvance.
Import ListNotations X64Words X64 X64Parse X64Hoare X64RegFrame X64BranchHoare X64ShortCircuit
  AguaLArrayMemory AguaLHeapView AguaLOperands AguaLGenObserve AguaLCompileBlocks AguaLScanRead AguaLScanProbe AguaLScanAdvance.
Set Implicit Arguments.
Module AguaLScanIteration.
Definition classZero classes b := Z.eqb (UB (AguaL.getD (B 0) classes (UB b))) 0.
Definition scanIteration begin finish off endOp := scanLoop begin finish off endOp++[Label finish].
Lemma scan_iteration_factor begin finish off endOp : scanIteration begin finish off endOp=
  [Label begin]++scanProbe off finish++scanAdvance endOp begin++[Label finish].
Proof. reflexivity. Qed.
Record ScanIterationResult classes b d t : Prop := {
  scan_iteration_frame : RegFrame scanRegs d t;
  scan_iteration_index : regs t RAX=if classZero classes b then add (regs d RAX) (W 1) else regs d RAX
}.
Theorem scanIteration_correct begin finish off endOp d bs classes b endValue : BytesAt (dmem d) bs (regs d RCX) ->
  BytesAt (dmem d) classes (descriptor d off) -> List.length classes=256%nat ->
  AguaL.getZ bs (U (regs d RAX))=Some b -> operandValue d endOp=Some endValue -> OperandFree scanRegs endOp ->
  BranchTriple (scanIteration begin finish off endOp) begin
    (andb (classZero classes b) (Z.ltb (U (add (regs d RAX) (W 1))) (U endValue)))
    (fun t=>t=d) (fun t=>ScanIterationResult classes b d t).
Proof.
  intros Bytes Classes Size Read End Free; rewrite scan_iteration_factor; eapply triple_branch; [apply label_triple|].
  replace (andb (classZero classes b) (Z.ltb (U (add (regs d RAX) (W 1))) (U endValue))) with
    (andb (negb (negb (classZero classes b))) (Z.ltb (U (add (regs d RAX) (W 1))) (U endValue))) by (rewrite negb_involutive; reflexivity).
  eapply branch_skip; [exact (@scanProbe_correct off finish d bs classes b Bytes Classes Size Read)|].
  intros mid Probe; assert (Index : regs mid RAX=regs d RAX) by
    (apply (rf_regs (rv_frame Probe)); unfold oneReg; discriminate).
  destruct (classZero classes b) eqn:Zero; cbn [negb].
  - assert (EndMid : operandValue mid endOp=Some endValue).
    { rewrite (operand_regFrame endOp (rv_frame Probe)); [exact End|].
      eapply operandFree_mono with (B:=scanRegs); [intros r R; right; exact R|exact Free]. }
    assert (FreeAX : OperandFree (oneReg RAX) endOp) by
      (eapply operandFree_mono with (B:=scanRegs); [intros r R; left; exact R|exact Free]).
    pose proof (@scanAdvance_correct endOp begin mid endValue EndMid FreeAX) as Advance; rewrite Index in Advance.
    eapply branch_weaken; [intros t Eq; exact Eq| |exact Advance].
    intros t Step; constructor.
    + eapply rf_weaken with (A:=regUnion (oneReg RDX) (oneReg RAX));
        [intros r [R|R]; [right|left]; exact R|exact (rf_trans (rv_frame Probe) (rv_frame Step))].
    + rewrite Zero; exact (rv_value Step).
  - constructor.
    + eapply rf_weaken with (A:=oneReg RDX); [intros r R; right; exact R|exact (rv_frame Probe)].
    + rewrite Zero; exact Index.
Qed.
Print Assumptions scanIteration_correct.
End AguaLScanIteration.
