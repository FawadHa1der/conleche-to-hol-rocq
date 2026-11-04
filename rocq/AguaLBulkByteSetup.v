(** Complete byte-source prefix of copy8w: length load, both range checks,
    array/ROM base selection, index addition, and RCX pointer result. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64RegFrame AguaL AguaLCompilerLeaf AguaLOperands
  AguaLLeafObservation AguaLCompileExpr AguaLHeapView AguaLRomRead AguaLGenObserve AguaLGenContract
  AguaLCompileContext AguaLAllocationFacts AguaLCompileBlocks AguaLBulkOperands AguaLBulkDescriptor AguaLBulkLength
  AguaLWordPointer AguaLBulkWordSetup AguaLCopyByteArrays AguaLCopyEnd AguaLBulkByteSource AguaLLoadResultStep.
Import ListNotations X64Words X64 X64Hoare X64Frames X64RegFrame AguaLCompilerLeaf AguaLOperands
  AguaLLeafObservation AguaLCompileExpr AguaLHeapView AguaLRomRead AguaLGenObserve AguaLGenContract
  AguaLCompileContext AguaLAllocationFacts AguaLCompileBlocks AguaLBulkOperands AguaLBulkDescriptor AguaLBulkLength
  AguaLWordPointer AguaLBulkWordSetup AguaLCopyByteArrays AguaLCopyEnd AguaLBulkByteSource AguaLLoadResultStep.
Open Scope Z_scope.
Open Scope list_scope.
Set Implicit Arguments.
Module AguaLBulkByteSetup.
Record ByteSetupInputs c w l d s i n index count : Prop := {
  bsi_array : SourceFacts (exprContext c) w l d s;
  bsi_index_wf : isBlockOperand i=true;
  bsi_index : Ready (leafContext (exprContext c)) i d index;
  bsi_count_wf : isBlockOperand n=true;
  bsi_count : Ready (leafContext (exprContext c)) n d count
}.
Definition byteSetup c s i n := [srcLen (exprContext c) RAX s]++lenChk c i n++
  [srcBase (exprContext c) s]++computeCopyEnd false (opnd c i)++[movRR RCX RAX].
Lemma byte_inputs_frame c w l d t s i n index count A : AllocationGood c ->
  (forall r,A r->scratch r) -> RegFrame A d t -> ByteSetupInputs c w l d s i n index count ->
  ByteSetupInputs c w l t s i n index count.
Proof.
  intros Good Sub Frame P; constructor.
  - eapply sourceFacts_regFrame; [exact Frame| |exact (bsi_array P)].
    intro In; specialize (Sub _ In); unfold scratch in Sub; intuition discriminate.
  - exact (bsi_index_wf P).
  - eapply block_ready_frame; [exact Good|exact (bsi_index_wf P)|exact Sub|exact Frame|exact (bsi_index P)].
  - exact (bsi_count_wf P).
  - eapply block_ready_frame; [exact Good|exact (bsi_count_wf P)|exact Sub|exact Frame|exact (bsi_count P)].
Qed.
Lemma byte_end_value source index : copyEndValue false source index=bytePointer source index.
Proof. unfold copyEndValue,bytePointer; change (W (U source+1*U index)=W (U source+U index)); rewrite Z.mul_1_l; reflexivity. Qed.
Theorem byteSetup_correct c w l s i n d index count : AllocationGood c ->
  ByteSetupInputs c w l d s i n index count -> U index+U count<=sourceLength l s ->
  Triple (byteSetup c s i n) (fun t=>t=d)
    (fun t=>PointerResult RCX d (bytePointer (sourceBaseWord (exprContext c) w d s) index) t).
Proof.
  intros Good Input Bound; unfold byteSetup; eapply triple_bind;
    [exact (@source_length_value (exprContext c) w l d s RAX (bsi_array Input))|].
  intros loaded Load.
  assert (LI : ByteSetupInputs c w l loaded s i n index count).
  { eapply byte_inputs_frame with (A:=oneReg RAX); [exact Good|intros r Eq; left; exact Eq|exact (rv_frame Load)|exact Input]. }
  eapply triple_bind; [apply (@lenChk_correct c i n loaded index count)|].
  - apply block_operand_value; [exact (bsi_index_wf LI)|exact (bsi_index LI)].
  - apply block_operand_value; [exact (bsi_count_wf LI)|exact (bsi_count LI)].
  - apply block_operand_rax_free,Good.
  - rewrite (rv_value Load),(@source_length_unsigned (exprContext c) w l d s (bsi_array Input)); exact Bound.
  - intros checked Check.
    assert (Checked : RegFrame (oneReg RAX) d checked) by (eapply frame_continue; [exact (rv_frame Load)|exact (rv_frame Check)|auto]).
    assert (CI : ByteSetupInputs c w l checked s i n index count).
    { eapply byte_inputs_frame with (A:=oneReg RAX); [exact Good|intros r Eq; left; exact Eq|exact Checked|exact Input]. }
    eapply triple_bind; [exact (@source_base_value (exprContext c) w l checked s (bsi_array CI))|].
    intros based Base.
    assert (Based : RegFrame (pointerRegs RCX) d based) by exact (rf_trans Checked (rv_frame Base)).
    eapply triple_bind; [apply (@computeCopyEnd_correct false (opnd c i) based index)|].
    + apply block_operand_value; [exact (bsi_index_wf Input)|].
      eapply block_ready_frame with (A:=pointerRegs RCX); [exact Good|exact (bsi_index_wf Input)|apply pointer_regs_scratch; unfold scratch; auto|exact Based|exact (bsi_index Input)].
    + intros added Added.
      assert (Root : RegFrame (pointerRegs RCX) d added) by
        (eapply frame_continue; [exact Based|exact (rv_frame Added)|intros r Eq; left; exact Eq]).
      assert (Value : regs added RAX=bytePointer (sourceBaseWord (exprContext c) w d s) index).
      { rewrite (rv_value Added),byte_end_value,(rv_value Base),(@source_base_regFrame (exprContext c) w d checked s (oneReg RAX) Checked ltac:(unfold oneReg; discriminate)); reflexivity. }
      eapply triple_weaken; [intros t Eq; exact Eq| |eapply move_operand_reg with (v:=regs added RAX); reflexivity].
      intros t Move; constructor.
      * eapply frame_continue; [exact Root|exact (rv_frame Move)|intros r Eq; right; exact Eq].
      * rewrite (rv_value Move); exact Value.
      * rewrite (rf_regs (rv_frame Move) RAX ltac:(unfold oneReg; discriminate)); exact Value.
Qed.
Print Assumptions byteSetup_correct.
End AguaLBulkByteSetup.
