(** Sequential source/destination setup in copy64, retaining the first
    computed pointer across the second descriptor and bounds sequence. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64RegFrame AguaL AguaLCompilerLeaf
  AguaLOperands AguaLLeafObservation AguaLCompileExpr AguaLHeapView AguaLTier AguaLGenObserve AguaLGenContract
  AguaLCompileContext AguaLAllocationFacts AguaLCompileBlocks AguaLBulkOperands AguaLBulkDescriptor
  AguaLWordArrays AguaLWordPointer AguaLBulkWordSetup AguaLBulkCopyStep.
Import ListNotations X64Words X64 X64Hoare X64Frames X64RegFrame AguaLCompilerLeaf
  AguaLOperands AguaLLeafObservation AguaLCompileExpr AguaLHeapView AguaLTier AguaLGenObserve AguaLGenContract
  AguaLCompileContext AguaLAllocationFacts AguaLCompileBlocks AguaLBulkOperands AguaLBulkDescriptor
  AguaLWordArrays AguaLWordPointer AguaLBulkWordSetup AguaLBulkCopyStep.
Set Implicit Arguments.
Module AguaLCopyWordPointers.
Record WordSetupPre c w l d a i n selected index count : Prop := {
  wsp_warr : WarrInput c a d selected;
  wsp_layout : TierLayout (exprContext c) (warrArray a);
  wsp_array : WordFacts (exprContext c) w l d selected;
  wsp_index_wf : isBlockOperand i=true;
  wsp_index : Ready (leafContext (exprContext c)) i d index;
  wsp_count_wf : isBlockOperand n=true;
  wsp_count : Ready (leafContext (exprContext c)) n d count;
  wsp_bound : (U index+U count<=Z.of_nat (List.length (AguaL.words (AguaL.heap l) selected)))%Z
}.
Lemma word_setup_pre_frame c w l d t a i n selected index count A : AllocationGood c ->
  (forall r,A r->scratch r) -> RegFrame A d t -> WordSetupPre c w l d a i n selected index count ->
  WordSetupPre c w l t a i n selected index count.
Proof.
  intros Good Sub Frame P; constructor.
  - eapply warr_input_frame; [exact Good|exact Sub|exact Frame|exact (wsp_warr P)].
  - exact (wsp_layout P).
  - eapply wordFacts_regFrame; [exact Frame| |exact (wsp_array P)].
    intro In; specialize (Sub _ In); unfold scratch in Sub; intuition discriminate.
  - exact (wsp_index_wf P).
  - eapply block_ready_frame; [exact Good|exact (wsp_index_wf P)|exact Sub|exact Frame|exact (wsp_index P)].
  - exact (wsp_count_wf P).
  - eapply block_ready_frame; [exact Good|exact (wsp_count_wf P)|exact Sub|exact Frame|exact (wsp_count P)].
  - exact (wsp_bound P).
Qed.
Theorem word_setup_pre_correct c w l r a i n d selected index count : AllocationGood c -> scratch r -> r<>RAX ->
  WordSetupPre c w l d a i n selected index count ->
  Triple (wordSetup c r a i n) (fun t=>t=d) (fun t=>PointerResult r d (wordPointer (wordBase w selected) index) t).
Proof. intros Good Scratch Different P; destruct P; eapply wordSetup_correct; eauto. Qed.
Definition copyWordPointers c da di sa si n := wordSetup c RCX sa si n++wordSetup c RDX da di n.
Record CopyPointersResult d source destination t : Prop := {
  copy_pointers_frame : RegFrame copyStepRegs d t;
  copy_pointers_source : regs t RCX=source;
  copy_pointers_destination : regs t RDX=destination
}.
Lemma copy_step_scratch r : copyStepRegs r->scratch r.
Proof. intros [A|[B|C]]; unfold oneReg in *; subst r; unfold scratch; auto. Qed.
Theorem copyWordPointers_correct c w l da di sa si n d ad ai asrc aj count : AllocationGood c ->
  WordSetupPre c w l d sa si n asrc aj count -> WordSetupPre c w l d da di n ad ai count ->
  Triple (copyWordPointers c da di sa si n) (fun t=>t=d)
    (fun t=>CopyPointersResult d (wordPointer (wordBase w asrc) aj) (wordPointer (wordBase w ad) ai) t).
Proof.
  intros Good Source Dest; unfold copyWordPointers; eapply triple_bind;
    [apply (@word_setup_pre_correct c w l RCX sa si n d asrc aj count); [exact Good|unfold scratch; auto|discriminate|exact Source]|].
  intros mid SourceResult; eapply triple_weaken; [intros t Eq; exact Eq| |apply (@word_setup_pre_correct c w l RDX da di n mid ad ai count);
    [exact Good|unfold scratch; auto|discriminate|]].
  - intros t DestResult; constructor.
    + eapply rf_weaken with (A:=regUnion (pointerRegs RCX) (pointerRegs RDX));
        [intros r [[A|B]|[A|B]]; [left|right; left|left|right; right]; assumption|].
      exact (rf_trans (pointer_frame SourceResult) (pointer_frame DestResult)).
    + rewrite (rf_regs (pointer_frame DestResult) RCX ltac:(unfold pointerRegs,regUnion,oneReg; intuition discriminate));
        exact (pointer_register SourceResult).
    + exact (pointer_register DestResult).
  - eapply word_setup_pre_frame with (A:=pointerRegs RCX); [exact Good|apply pointer_regs_scratch; unfold scratch; auto|exact (pointer_frame SourceResult)|exact Dest].
Qed.
Print Assumptions copyWordPointers_correct.
End AguaLCopyWordPointers.
