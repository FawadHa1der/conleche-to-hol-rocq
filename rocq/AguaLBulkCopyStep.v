(** Actual load/store/advance part of both bulk copy loops. Source loads
    and destination stores use concrete byte memory, including overlapping
    arrays; later iterations will therefore read the updated memory. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Hoare X64Frames X64RegFrame X64FullFrame X64CompilerBin
  AguaLCompilerLeaf AguaLOperands AguaLCompileExpr AguaLCompilerRead AguaLGenObserve AguaLGenContract AguaLGenPrimitive
  AguaLGenReadPrimitive AguaLWordStorePrimitive AguaLCompileBlocks.
Import ListNotations X64Words X64 X64Parse X64Hoare X64Frames X64RegFrame X64FullFrame X64CompilerBin
  AguaLCompilerLeaf AguaLOperands AguaLCompileExpr AguaLCompilerRead AguaLGenObserve AguaLGenContract AguaLGenPrimitive
  AguaLGenReadPrimitive AguaLWordStorePrimitive AguaLCompileBlocks.
Set Implicit Arguments.
Module AguaLBulkCopyStep.
Definition copyMove kind := [readAny kind RAX (slot RCX 0);movMR (slot RDX 0) RAX].
Definition copyAdvance step := [Instruction (Bin Add (Reg RCX) (Imm step));Instruction (Bin Add (Reg RDX) (Imm 8))].
Definition copyStep kind step := copyMove kind++copyAdvance step.
Definition copyPointerRegs := regUnion (oneReg RCX) (oneReg RDX).
Definition copyStepRegs := regUnion (oneReg RAX) copyPointerRegs.
Theorem copyMove_correct kind d v : load (readWidth kind) (dmem d) (addr d (slot RCX 0))=Some (U v) ->
  (exists old,load 8 (dmem d) (addr d (slot RDX 0))=Some old) ->
  Triple (copyMove kind) (fun t=>t=d)
    (fun t=>WordStoreResult (oneReg RAX) d (addr d (slot RDX 0)) v t /\ regs t RAX=v).
Proof.
  intros Read Owned; change (Triple ([readAny kind RAX (slot RCX 0)]++[movMR (slot RDX 0) RAX])
    (fun t=>t=d) (fun t=>WordStoreResult (oneReg RAX) d (addr d (slot RDX 0)) v t /\ regs t RAX=v)).
  eapply triple_bind; [apply readAny_correct; exact Read|]. intros mid V.
  eapply triple_weaken; [intros t E; exact E| |eapply direct_word_store with (value:=v) (target:=addr d (slot RDX 0));
    [|cbn [operandValue]; rewrite (rv_value V); reflexivity|rewrite (rf_memory (rv_frame V)); exact Owned]].
  - intros t Store; split.
    + eapply word_store_weaken with (A:=regUnion (oneReg RAX) (fun _=>False));
        [intros r [R|No]; [exact R|contradiction]|eapply word_store_after_frame; [exact (rv_frame V)|exact Store]].
    + rewrite (full_regs (word_store_frame Store) RAX ltac:(tauto)); exact (rv_value V).
  - eapply addr_regFrame; [exact (rv_frame V)|split; [unfold oneReg; discriminate|exact I]].
Qed.
Record Advanced step d t : Prop := {
  advance_frame : RegFrame copyPointerRegs d t;
  advance_source : regs t RCX=add (regs d RCX) (W step);
  advance_destination : regs t RDX=add (regs d RDX) (W 8)
}.
Theorem copyAdvance_correct step d : Triple (copyAdvance step) (fun t=>t=d) (fun t=>Advanced step d t).
Proof.
  unfold copyAdvance; change (Triple ([Instruction (Bin Add (Reg RCX) (Imm step))]++[Instruction (Bin Add (Reg RDX) (Imm 8))])
    (fun t=>t=d) (fun t=>Advanced step d t)).
  eapply triple_bind; [apply (@aluOp_correct BAdd RCX (Imm step) _ d (W step)); reflexivity|].
  intros mid Source; eapply triple_weaken; [intros t E; exact E| |apply (@aluOp_correct BAdd RDX (Imm 8) _ mid (W 8)); reflexivity].
  intros t Destination; constructor.
  - exact (rf_trans (rv_frame Source) (rv_frame Destination)).
  - rewrite (rf_regs (rv_frame Destination) RCX ltac:(unfold oneReg; discriminate)); exact (rv_value Source).
  - rewrite (rv_value Destination),(rf_regs (rv_frame Source) RDX ltac:(unfold oneReg; discriminate)); reflexivity.
Qed.
Record CopyStepResult step d v t : Prop := {
  copy_step_frame : FullFrame copyStepRegs (region (addr d (slot RDX 0)) 8) d t;
  copy_step_memory : dmem t=store 8 (dmem d) (addr d (slot RDX 0)) (U v);
  copy_step_source : regs t RCX=add (regs d RCX) (W step);
  copy_step_destination : regs t RDX=add (regs d RDX) (W 8);
  copy_step_value : regs t RAX=v
}.
Theorem copyStep_correct kind step d v : load (readWidth kind) (dmem d) (addr d (slot RCX 0))=Some (U v) ->
  (exists old,load 8 (dmem d) (addr d (slot RDX 0))=Some old) ->
  Triple (copyStep kind step) (fun t=>t=d) (fun t=>CopyStepResult step d v t).
Proof.
  intros Read Owned; unfold copyStep; eapply triple_bind; [apply (@copyMove_correct kind d v); assumption|].
  intros mid [Store Value]; eapply triple_weaken; [intros t E; exact E| |apply copyAdvance_correct].
  intros t Advanced; constructor.
  - eapply full_weaken; [intros r R; exact R| |eapply full_trans; [exact (word_store_frame Store)|apply full_from_register with (B:=fun _=>False); exact (advance_frame Advanced)]].
    intros q [Q|No]; [exact Q|contradiction].
  - rewrite (rf_memory (advance_frame Advanced)); exact (word_store_memory Store).
  - rewrite (advance_source Advanced),(full_regs (word_store_frame Store) RCX ltac:(unfold oneReg; discriminate)); reflexivity.
  - rewrite (advance_destination Advanced),(full_regs (word_store_frame Store) RDX ltac:(unfold oneReg; discriminate)); reflexivity.
  - rewrite (rf_regs (advance_frame Advanced) RAX ltac:(unfold copyPointerRegs,regUnion,oneReg; intuition discriminate)); exact Value.
Qed.
Print Assumptions copyStep_correct.
End AguaLBulkCopyStep.
