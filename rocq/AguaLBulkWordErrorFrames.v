(** Both bounds failures in the exact plain/tiered bulk word setup reach
    the emitted ca_error branch, before pointer construction or stores. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64RegFrame X64RegisterExit AguaL AguaLCompilerLeaf
  AguaLOperands AguaLLeafObservation AguaLCompileExpr AguaLHeapView AguaLTier AguaLGenObserve AguaLGenContract
  AguaLCompileContext AguaLAllocationFacts AguaLCompileBlocks AguaLBulkOperands AguaLBulkDescriptor AguaLBulkLength AguaLBulkLengthFrames
  AguaLWordPointer AguaLBulkWordSetup AguaLLoadResultStep.
Import ListNotations X64Words X64 X64Hoare X64Frames X64RegFrame X64RegisterExit AguaLCompilerLeaf
  AguaLOperands AguaLLeafObservation AguaLCompileExpr AguaLHeapView AguaLTier AguaLGenObserve AguaLGenContract
  AguaLCompileContext AguaLAllocationFacts AguaLCompileBlocks AguaLBulkOperands AguaLBulkDescriptor AguaLBulkLength AguaLBulkLengthFrames
  AguaLWordPointer AguaLBulkWordSetup AguaLLoadResultStep.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLBulkWordErrorFrames.
Theorem wordSetup_error_frame c w l r a i n d selected index count : AllocationGood c -> scratch r ->
  WarrInput c a d selected -> WarrLayout c a ->
  WordFacts (exprContext c) w l d selected ->
  isBlockOperand i=true -> Ready (leafContext (exprContext c)) i d index ->
  isBlockOperand n=true -> Ready (leafContext (exprContext c)) n d count ->
  Z.of_nat (List.length (AguaL.words (AguaL.heap l) selected))<U index+U count ->
  RegExits (wordSetup c r a i n) "ca_error"%string (pointerRegs r) d.
Proof.
  intros Good Scratch Input Layout Facts IWF Index NWF Count Bound.
  assert (Reserved : r<>R15) by (intro Eq; subst r; unfold scratch in Scratch; intuition discriminate).
  unfold wordSetup; eapply reg_exits_prefix; [exact (@warrDesc_correct c r a d selected Reserved Input)|].
  intros desc [Desc Address]; split; [eapply rf_weaken; [intros q Q; right; exact Q|exact Desc]|]. eapply reg_exits_prefix; [eapply move_operand_reg with (v:=AguaL.len64 (AguaL.heap l) selected)|].
  - change (option_map W (load 8 (dmem desc) (addr desc (slot (snd (warrDesc c r a))
      (wordsLength (exprContext c) (AguaL.tier0 (warrArray a))))))=Some (AguaL.len64 (AguaL.heap l) selected)).
    rewrite (rf_memory Desc),(Address (wordsLength (exprContext c)) (@warr_length_adjacent c a Layout)),
      (wordLengthReads Facts); cbn [option_map]; reflexivity.
  - intros loaded Load; split; [eapply rf_weaken; [intros q Q; left; exact Q|exact (rv_frame Load)]|]. apply reg_exits_suffix.
    assert (Loaded : RegFrame (pointerRegs r) d loaded).
    { eapply rf_weaken with (A:=regUnion (oneReg r) (oneReg RAX));
        [intros q [A|A]; [right|left]; exact A|exact (rf_trans Desc (rv_frame Load))]. }
    eapply reg_exits_weaken with (A:=oneReg RAX); [intros q Q; left; exact Q|].
    apply (@lenChk_error_frame c i n loaded index count).
    + apply block_operand_value; [exact IWF|].
      eapply block_ready_frame; [exact Good|exact IWF|apply pointer_regs_scratch,Scratch|exact Loaded|exact Index].
    + apply block_operand_value; [exact NWF|].
      eapply block_ready_frame; [exact Good|exact NWF|apply pointer_regs_scratch,Scratch|exact Loaded|exact Count].
    + apply block_operand_rax_free,Good.
    + rewrite (rv_value Load),(array_length_unsigned Facts); exact Bound.
Qed.
Print Assumptions wordSetup_error_frame.
End AguaLBulkWordErrorFrames.
