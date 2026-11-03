(** Exact bulk word-array setup: select the descriptor, read its length,
    execute both bounds checks, and compute the concrete element pointer. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64RegFrame AguaL AguaLCompilerLeaf
  AguaLOperands AguaLLeafObservation AguaLCompileExpr AguaLHeapView AguaLTier AguaLGenObserve AguaLGenContract
  AguaLCompileContext AguaLAllocationFacts AguaLCompileBlocks AguaLBulkOperands AguaLBulkDescriptor AguaLBulkLength
  AguaLWordArrays AguaLWordPointer AguaLLoadResultStep.
Import ListNotations X64Words X64 X64Hoare X64Frames X64RegFrame AguaLCompilerLeaf
  AguaLOperands AguaLLeafObservation AguaLCompileExpr AguaLHeapView AguaLTier AguaLGenObserve AguaLGenContract
  AguaLCompileContext AguaLAllocationFacts AguaLCompileBlocks AguaLBulkOperands AguaLBulkDescriptor AguaLBulkLength
  AguaLWordArrays AguaLWordPointer AguaLLoadResultStep.
Open Scope Z_scope.
Open Scope list_scope.
Set Implicit Arguments.
Module AguaLBulkWordSetup.
Definition wordSetup c r a i n := fst (warrDesc c r a)++
  [movRM RAX (slot (snd (warrDesc c r a)) (tWordLength (tab c) (AguaL.tier0 (warrArray a))))]++
  lenChk c i n++wordPtr c r (snd (warrDesc c r a)) (warrArray a) i.
Lemma pointer_regs_scratch r : scratch r -> forall q,pointerRegs r q->scratch q.
Proof. intros R q [A|B]; unfold oneReg in *; subst; [left; reflexivity|exact R]. Qed.
Lemma warr_desc_free_rax c r a off : r<>RAX ->
  AddressFree (oneReg RAX) (slot (snd (warrDesc c r a)) off).
Proof.
  intro R; destruct a.
  - change (~oneReg RAX R15 /\ True); split; [unfold oneReg; discriminate|exact I].
  - change (~oneReg RAX r /\ True); split; [exact R|exact I].
Qed.
Lemma array_length_unsigned ctx w l d a : WordFacts ctx w l d a ->
  U (AguaL.len64 (AguaL.heap l) a)=Z.of_nat (List.length (AguaL.words (AguaL.heap l) a)).
Proof.
  intro Facts; unfold AguaL.len64; rewrite U_W; apply Z.mod_small.
  pose proof (wordLengthFits Facts); unfold wordModulus in *; lia.
Qed.
Theorem wordSetup_correct c w l r a i n d selected index count : AllocationGood c -> scratch r -> r<>RAX ->
  WarrInput c a d selected -> TierLayout (exprContext c) (warrArray a) ->
  WordFacts (exprContext c) w l d selected ->
  isBlockOperand i=true -> Ready (leafContext (exprContext c)) i d index ->
  isBlockOperand n=true -> Ready (leafContext (exprContext c)) n d count ->
  U index+U count<=Z.of_nat (List.length (AguaL.words (AguaL.heap l) selected)) ->
  Triple (wordSetup c r a i n) (fun t=>t=d) (fun t=>PointerResult r d (wordPointer (wordBase w selected) index) t).
Proof.
  intros Good Scratch Different Input Layout Facts IWF Index NWF Count Bound.
  assert (Reserved : r<>R15) by (intro Eq; subst r; unfold scratch in Scratch; intuition discriminate).
  unfold wordSetup; eapply triple_bind; [exact (@warrDesc_correct c r a d selected Reserved Input)|].
  intros desc [Desc Address]; eapply triple_bind; [eapply move_operand_reg with (v:=AguaL.len64 (AguaL.heap l) selected)|].
  - change (option_map W (load 8 (dmem desc) (addr desc (slot (snd (warrDesc c r a))
      (wordsLength (exprContext c) (AguaL.tier0 (warrArray a))))))=Some (AguaL.len64 (AguaL.heap l) selected)).
    rewrite (rf_memory Desc),(Address (wordsLength (exprContext c)) (tierLengthAdjacent Layout)),
      (wordLengthReads Facts); cbn [option_map]; reflexivity.
  - intros loaded Load.
    assert (Loaded : RegFrame (pointerRegs r) d loaded).
    { eapply rf_weaken with (A:=regUnion (oneReg r) (oneReg RAX));
        [intros q [A|A]; [right|left]; exact A|exact (rf_trans Desc (rv_frame Load))]. }
    assert (LI : Ready (leafContext (exprContext c)) i loaded index).
    { eapply block_ready_frame; [exact Good|exact IWF|apply pointer_regs_scratch,Scratch|exact Loaded|exact Index]. }
    assert (LN : Ready (leafContext (exprContext c)) n loaded count).
    { eapply block_ready_frame; [exact Good|exact NWF|apply pointer_regs_scratch,Scratch|exact Loaded|exact Count]. }
    eapply triple_bind; [apply (@lenChk_correct c i n loaded index count)|].
    + apply block_operand_value; assumption.
    + apply block_operand_value; assumption.
    + apply block_operand_rax_free,Good.
    + rewrite (rv_value Load),(array_length_unsigned Facts); exact Bound.
    + intros checked Check.
      assert (Checked : RegFrame (pointerRegs r) d checked).
      { eapply frame_continue; [exact Loaded|exact (rv_frame Check)|intros q A; left; exact A]. }
      eapply triple_weaken; [intros t Eq; exact Eq| |apply (@wordPtr_correct c r (snd (warrDesc c r a)) (warrArray a) i checked index (wordBase w selected))].
      * intros t Pointer; constructor.
        -- eapply frame_continue; [exact Checked|exact (pointer_frame Pointer)|auto].
        -- exact (pointer_register Pointer).
        -- exact (pointer_rax Pointer).
      * exact Good.
      * exact Scratch.
      * exact Different.
      * exact IWF.
      * eapply block_ready_frame; [exact Good|exact IWF|apply pointer_regs_scratch,Scratch|exact Checked|exact Index].
      * change (load 8 (dmem checked) (addr checked (slot (snd (warrDesc c r a))
          (wordsBase (exprContext c) (AguaL.tier0 (warrArray a)))))=Some (U (wordBase w selected))).
        rewrite (rf_memory Checked),
          (@addr_regFrame (oneReg RAX) loaded checked _ (rv_frame Check) (warr_desc_free_rax c a _ Different)),
          (@addr_regFrame (oneReg RAX) desc loaded _ (rv_frame Load) (warr_desc_free_rax c a _ Different)),
          (Address (wordsBase (exprContext c)) (tierBaseAdjacent Layout)); exact (wordBaseReads Facts).
Qed.
Print Assumptions wordSetup_correct.
End AguaLBulkWordSetup.
