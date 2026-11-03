(** Actual bulk wordPtr sequence: descriptor load, operand move, scale,
    base addition, and final pointer register move. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Hoare X64Frames X64RegFrame AguaL AguaLCompilerLeaf AguaLOperands AguaLLeafObservation
  AguaLCompileExpr AguaLGenObserve AguaLGenContract AguaLCompileContext AguaLAllocationFacts AguaLCompileBlocks
  AguaLBulkOperands AguaLScaledPointer AguaLLoadResultStep.
Import ListNotations X64Words X64 X64Parse X64Hoare X64Frames X64RegFrame AguaLCompilerLeaf AguaLOperands AguaLLeafObservation
  AguaLCompileExpr AguaLGenObserve AguaLGenContract AguaLCompileContext AguaLAllocationFacts AguaLCompileBlocks
  AguaLBulkOperands AguaLScaledPointer AguaLLoadResultStep.
Set Implicit Arguments.
Module AguaLWordPointer.
Definition pointerRegs r := regUnion (oneReg RAX) (oneReg r).
Record PointerResult r d value t : Prop := {
  pointer_frame : RegFrame (pointerRegs r) d t;
  pointer_register : regs t r=value;
  pointer_rax : regs t RAX=value
}.
Definition finishPointer r := scaleAdd RAX r++[movRR r RAX].
Theorem finishPointer_correct r d : r<>RAX -> Triple (finishPointer r) (fun t=>t=d)
  (fun t=>PointerResult r d (add (scaled8 (regs d RAX)) (regs d r)) t).
Proof.
  intro Different; unfold finishPointer; eapply triple_bind; [apply scaleAdd_correct; congruence|].
  intros mid Scaled; eapply triple_weaken; [intros t E; exact E| |eapply move_operand_reg with (v:=regs mid RAX); reflexivity].
  intros t Moved; constructor.
  - exact (rf_trans (rv_frame Scaled) (rv_frame Moved)).
  - rewrite (rv_value Moved); exact (rv_value Scaled).
  - rewrite (rf_regs (rv_frame Moved) RAX ltac:(unfold oneReg; congruence)); exact (rv_value Scaled).
Qed.
Theorem wordPtr_correct c r desc a i d index baseValue : AllocationGood c -> scratch r -> r<>RAX ->
  isBlockOperand i=true -> Ready (leafContext (exprContext c)) i d index ->
  load 8 (dmem d) (addr d (slot desc (tWordBase (tab c) (AguaL.tier0 a))))=Some (U baseValue) ->
  Triple (wordPtr c r desc a i) (fun t=>t=d)
    (fun t=>PointerResult r d (W (U baseValue+8*U index)) t).
Proof.
  intros Good Scratch Different WF Index Base.
  change (Triple ([movRM r (slot desc (tWordBase (tab c) (AguaL.tier0 a)))]++
    [Instruction (Mov64 (Reg RAX) (opnd c i))]++finishPointer r) (fun t=>t=d)
    (fun t=>PointerResult r d (W (U baseValue+8*U index)) t)).
  eapply triple_bind; [eapply move_operand_reg with (v:=baseValue); cbn [operandValue]; rewrite Base; cbn [option_map]; rewrite W_U; reflexivity|].
  intros loaded Load; eapply triple_bind; [eapply move_operand_reg with (v:=index)|].
  - rewrite (operand_regFrame (opnd c i) (rv_frame Load)); [apply block_operand_value; assumption|].
    eapply operandFree_mono with (B:=scratch); [intros q Eq; unfold oneReg in Eq; subst; exact Scratch|apply block_operand_scratch_free,Good].
  - intros indexed Indexed; eapply triple_weaken; [intros t E; exact E| |apply finishPointer_correct; exact Different].
    intros t Pointer; constructor.
    + eapply rf_weaken with (A:=regUnion (oneReg r) (regUnion (oneReg RAX) (pointerRegs r))).
      * intros q [R|[R|R]]; [right; exact R|left; exact R|exact R].
      * eapply rf_trans; [exact (rv_frame Load)|eapply rf_trans; [exact (rv_frame Indexed)|exact (pointer_frame Pointer)]].
    + rewrite (pointer_register Pointer),(rv_value Indexed),
        (rf_regs (rv_frame Indexed) r ltac:(unfold oneReg; exact Different)),(rv_value Load),scaled_pointer_value; reflexivity.
    + rewrite (pointer_rax Pointer),(rv_value Indexed),
        (rf_regs (rv_frame Indexed) r ltac:(unfold oneReg; exact Different)),(rv_value Load),scaled_pointer_value; reflexivity.
Qed.
Print Assumptions wordPtr_correct.
End AguaLWordPointer.
