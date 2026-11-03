(** Actual copy-end computation and saved stack word. The source pointer
    remains in RCX; the emitted scale is eight for words and one for bytes. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Hoare X64Frames X64RegFrame X64FullFrame X64CompilerBin
  AguaLCompilerLeaf AguaLOperands AguaLCompileExpr AguaLGenObserve AguaLGenContract AguaLGenPrimitive AguaLGenReadPrimitive
  AguaLCompileContext AguaLCompileBlocks AguaLWordStorePrimitive AguaLScaledPointer AguaLLoadResultStep.
Import ListNotations X64Words X64 X64Parse X64Hoare X64Frames X64RegFrame X64FullFrame X64CompilerBin
  AguaLCompilerLeaf AguaLOperands AguaLCompileExpr AguaLGenObserve AguaLGenContract AguaLGenPrimitive AguaLGenReadPrimitive
  AguaLCompileContext AguaLCompileBlocks AguaLWordStorePrimitive AguaLScaledPointer AguaLLoadResultStep.
Open Scope Z_scope.
Open Scope list_scope.
Set Implicit Arguments.
Module AguaLCopyEnd.
Definition copyScale (wide:bool) : nat := if wide then 8%nat else 1%nat.
Definition copyEndValue wide source count := W (U source+Z.of_nat (copyScale wide)*U count).
Definition computeCopyEnd (wide:bool) o := [Instruction (Mov64 (Reg RAX) o)]++
  (if wide then scaleAdd RAX RCX else [Instruction (Bin Add (Reg RAX) (RM (Reg RCX))) ]).
Definition saveCopyEnd wide c n := computeCopyEnd wide (opnd c n)++[movMR (tmp (exprContext c) 0) RAX].
Theorem computeCopyEnd_correct wide o d count : operandValue d o=Some count ->
  Triple (computeCopyEnd wide o) (fun t=>t=d) (fun t=>RegValue (oneReg RAX) d t RAX (copyEndValue wide (regs d RCX) count)).
Proof.
  intro Count; unfold computeCopyEnd; eapply triple_bind; [eapply move_operand_reg; exact Count|].
  intros mid Move; destruct wide.
  - eapply triple_weaken; [intros t Eq; exact Eq| |apply scaleAdd_correct; discriminate].
    intros t Add; constructor.
    + eapply frame_continue; [exact (rv_frame Move)|exact (rv_frame Add)|auto].
    + rewrite (rv_value Add),(rv_value Move),(rf_regs (rv_frame Move) RCX ltac:(unfold oneReg; discriminate)),scaled_pointer_value; reflexivity.
  - eapply triple_weaken; [intros t Eq; exact Eq| |apply (@aluOp_correct BAdd RAX (RM (Reg RCX)) _ mid (regs mid RCX)); reflexivity].
    intros t Add; constructor.
    + eapply frame_continue; [exact (rv_frame Move)|exact (rv_frame Add)|auto].
    + rewrite (rv_value Add),(rv_value Move),(rf_regs (rv_frame Move) RCX ltac:(unfold oneReg; discriminate)).
      unfold add,copyEndValue; change (W (U count+U (regs d RCX))=W (U (regs d RCX)+1*U count)).
      rewrite Z.mul_1_l,Z.add_comm; reflexivity.
Qed.
Theorem saveCopyEnd_correct wide c n d count : operandValue d (opnd c n)=Some count ->
  (exists old,load 8 (dmem d) (addr d (tmp (exprContext c) 0))=Some old) ->
  Triple (saveCopyEnd wide c n) (fun t=>t=d)
    (fun t=>WordStoreResult (oneReg RAX) d (addr d (tmp (exprContext c) 0)) (copyEndValue wide (regs d RCX) count) t).
Proof.
  intros Count Owned; unfold saveCopyEnd; eapply triple_bind; [apply (@computeCopyEnd_correct wide (opnd c n) d count Count)|].
  intros mid End; eapply triple_weaken; [intros t Eq; exact Eq| |eapply direct_word_store with
    (value:=copyEndValue wide (regs d RCX) count) (target:=addr d (tmp (exprContext c) 0));
    [|cbn [operandValue]; rewrite (rv_value End); reflexivity|rewrite (rf_memory (rv_frame End)); exact Owned]].
  - intros t Store; eapply word_store_weaken with (A:=regUnion (oneReg RAX) (fun _=>False));
      [intros r [A|No]; [exact A|contradiction]|eapply word_store_after_frame; [exact (rv_frame End)|exact Store]].
  - eapply addr_regFrame; [exact (rv_frame End)|change (~oneReg RAX RSP /\ True); split; [unfold oneReg; discriminate|exact I]].
Qed.
Print Assumptions saveCopyEnd_correct.
End AguaLCopyEnd.
