(** Full actual copy64 instruction sequence, from descriptor setup through
    bounds checks, saved endpoint, guarded loop, and source array update. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Memory X64Hoare X64Frames X64RegFrame X64FullFrame
  AguaL AguaLCompilerLeaf AguaLCompilerRead AguaLCompileExpr AguaLHeapView AguaLGenObserve AguaLGenContract
  AguaLCompileContext AguaLAllocationFacts AguaLCompileBlocks AguaLBulkOperands AguaLBulkDescriptor
  AguaLWordArrays AguaLWordPointer AguaLBulkWordSetup AguaLWordStorePrimitive AguaLScaledPointer
  AguaLCopyWordPointers AguaLBulkCopyStep AguaLBulkCopyBranch AguaLBulkCopyMemory AguaLBulkCopyGuard AguaLCopyLoopRefinement
  AguaLCopyEnd AguaLCopySavedInvariant.
Import ListNotations X64Words X64 X64Parse X64Memory X64Hoare X64Frames X64RegFrame X64FullFrame
  AguaLCompilerLeaf AguaLCompilerRead AguaLCompileExpr AguaLHeapView AguaLGenObserve AguaLGenContract
  AguaLCompileContext AguaLAllocationFacts AguaLCompileBlocks AguaLBulkOperands AguaLBulkDescriptor
  AguaLWordArrays AguaLWordPointer AguaLBulkWordSetup AguaLWordStorePrimitive AguaLScaledPointer
  AguaLCopyWordPointers AguaLBulkCopyStep AguaLBulkCopyBranch AguaLBulkCopyMemory AguaLBulkCopyGuard AguaLCopyLoopRefinement
  AguaLCopyEnd AguaLCopySavedInvariant.
Open Scope Z_scope.
Open Scope list_scope.
Set Implicit Arguments.
Module AguaLCopy64Command.
Lemma copy64_factor c path da di sa si n : copy64Code c path da di sa si n=
  copyWordPointers c da di sa si n++saveCopyEnd true c n++
  guardedCopy Read64 8 (label c path "L"%string) (label c path "X"%string) (tmp (exprContext c) 0).
Proof.
  unfold copy64Code,copyWordPointers,wordSetup,saveCopyEnd,computeCopyEnd,scaleAdd,guardedCopy,copyGuard,
    copyLoop,copyStep,copyMove,copyAdvance,copy64Loop.
  repeat rewrite <-app_assoc; reflexivity.
Qed.
Record Copy64Result c w l d ad ai asrc aj count t : Prop := {
  copy64_arrays : WordArraysAt (wordBase w) (AguaL.copy64 (AguaL.heap l) ad ai asrc aj (Z.to_nat (U count))) (dmem t);
  copy64_frame : FullFrame copyStepRegs
    (union (region (addr d (tmp (exprContext c) 0)) 8) (region (wordPointer (wordBase w ad) ai) (8*Z.to_nat (U count)))) d t
}.
Theorem copy64Code_correct c path w l da di sa si n d ad ai asrc aj count : AllocationGood c ->
  WordSetupPre c w l d sa si n asrc aj count -> WordSetupPre c w l d da di n ad ai count ->
  WordArraysAt (wordBase w) (AguaL.heap l) (dmem d) -> WordArraysFit (AguaL.heap l) ->
  WordArraysSeparated (wordBase w) (AguaL.heap l) ->
  WordArraysAway (wordBase w) (AguaL.heap l) (addr d (tmp (exprContext c) 0)) ->
  (exists old,load 8 (dmem d) (addr d (tmp (exprContext c) 0))=Some old) ->
  U (wordPointer (wordBase w asrc) aj)+8*U count<wordModulus ->
  Triple (copy64Code c path da di sa si n) (fun t=>t=d) (fun t=>Copy64Result c w l d ad ai asrc aj count t).
Proof.
  intros Good Source Dest Arrays Fit Sep Away Owned EndFit; rewrite copy64_factor.
  eapply triple_bind; [exact (@copyWordPointers_correct c w l da di sa si n d ad ai asrc aj count Good Source Dest)|].
  intros pointers Pointers.
  assert (Temp : addr pointers (tmp (exprContext c) 0)=addr d (tmp (exprContext c) 0)).
  { apply addr_regFrame with (A:=copyStepRegs); [exact (copy_pointers_frame Pointers)|apply temp_copy_free]. }
  eapply triple_bind; [apply (@saveCopyEnd_correct true c n pointers count)|].
  - apply block_operand_value; [exact (wsp_count_wf Source)|].
    eapply block_ready_frame; [exact Good|exact (wsp_count_wf Source)|exact copy_step_scratch|exact (copy_pointers_frame Pointers)|exact (wsp_count Source)].
  - rewrite (rf_memory (copy_pointers_frame Pointers)),Temp; exact Owned.
  - intros saved Store.
    assert (ArraysP : WordArraysAt (wordBase w) (AguaL.heap l) (dmem pointers)).
    { rewrite (rf_memory (copy_pointers_frame Pointers)); exact Arrays. }
    assert (AwayP : WordArraysAway (wordBase w) (AguaL.heap l) (addr pointers (tmp (exprContext c) 0))) by (rewrite Temp; exact Away).
    assert (CX : regs saved RCX=wordPointer (wordBase w asrc) aj).
    { rewrite (full_regs (word_store_frame Store) RCX ltac:(unfold oneReg; discriminate)); exact (copy_pointers_source Pointers). }
    assert (DX : regs saved RDX=wordPointer (wordBase w ad) ai).
    { rewrite (full_regs (word_store_frame Store) RDX ltac:(unfold oneReg; discriminate)); exact (copy_pointers_destination Pointers). }
    eapply triple_weaken; [intros t Eq; exact Eq| |apply (@guardedCopy64_refines (wordBase w) (AguaL.heap l) ad ai asrc aj
      (Z.to_nat (U count)) saved (label c path "L"%string) (label c path "X"%string) (tmp (exprContext c) 0)
      (copyEndValue true (regs pointers RCX) count))].
    + intros t [Loop Result]; constructor; [exact Result|].
      pose proof (@word_store_after_frame copyStepRegs (oneReg RAX) d pointers saved _ _ (copy_pointers_frame Pointers) Store) as Prefix.
      pose proof (word_store_frame Prefix) as PrefixFrame.
      pose proof (full_trans PrefixFrame (copy_loop_frame Loop)) as Whole.
      rewrite Temp,DX in Whole.
      eapply full_weaken; [|intros q Q; exact Q|exact Whole].
      intros r [[R|R]|R]; [exact R|left; exact R|exact R].
    + eapply arrays_saved_word; [exact ArraysP|exact AwayP|exact Store].
    + exact Fit.
    + exact Sep.
    + rewrite Z2Nat.id by apply (proj1 (U_range count)); exact (wsp_bound Dest).
    + rewrite Z2Nat.id by apply (proj1 (U_range count)); exact (wsp_bound Source).
    + exact CX.
    + exact DX.
    + apply (@saved_copy_invariant true c (wordBase w) (AguaL.heap l) ad ai pointers saved count);
        [exact (copy_pointers_destination Pointers)|exact (wsp_bound Dest)|exact AwayP| |exact Store].
      change (U (regs pointers RCX)+8*U count<wordModulus); rewrite (copy_pointers_source Pointers); exact EndFit.
Qed.
Print Assumptions copy64Code_correct.
End AguaLCopy64Command.
