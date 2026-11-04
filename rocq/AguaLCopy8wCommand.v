(** Complete actual copy8w code, including array/ROM source setup and
    preservation of the fixed source byte sequence during endpoint saving
    and all widening stores. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Memory X64Hoare X64Frames X64RegFrame X64FullFrame
  AguaL AguaLArrayMemory AguaLCompilerLeaf AguaLCompilerRead AguaLCompileExpr AguaLHeapView AguaLRomRead AguaLGenObserve AguaLGenContract
  AguaLCompileContext AguaLAllocationFacts AguaLCompileBlocks AguaLBulkOperands AguaLBulkDescriptor
  AguaLWordArrays AguaLWordPointer AguaLBulkWordSetup AguaLWordStorePrimitive AguaLScaledPointer
  AguaLCopyWordPointers AguaLCopyMixedPointers AguaLBulkByteSetup AguaLCopyByteArrays
  AguaLBulkCopyStep AguaLBulkCopyBranch AguaLBulkCopyMemory AguaLBulkCopyGuard AguaLCopyLoopRefinement AguaLCopyEnd AguaLCopySavedInvariant.
Import ListNotations X64Words X64 X64Parse X64Memory X64Hoare X64Frames X64RegFrame X64FullFrame
  AguaLArrayMemory AguaLCompilerLeaf AguaLCompilerRead AguaLCompileExpr AguaLHeapView AguaLRomRead AguaLGenObserve AguaLGenContract
  AguaLCompileContext AguaLAllocationFacts AguaLCompileBlocks AguaLBulkOperands AguaLBulkDescriptor
  AguaLWordArrays AguaLWordPointer AguaLBulkWordSetup AguaLWordStorePrimitive AguaLScaledPointer
  AguaLCopyWordPointers AguaLCopyMixedPointers AguaLBulkByteSetup AguaLCopyByteArrays
  AguaLBulkCopyStep AguaLBulkCopyBranch AguaLBulkCopyMemory AguaLBulkCopyGuard AguaLCopyLoopRefinement AguaLCopyEnd AguaLCopySavedInvariant.
Open Scope Z_scope.
Open Scope list_scope.
Set Implicit Arguments.
Module AguaLCopy8wCommand.
Lemma copy8w_factor c path da di s si n : copy8wCode c path da di s si n=
  copyMixedPointers c da di s si n++saveCopyEnd false c n++
  guardedCopy Read8 1 (label c path "L"%string) (label c path "X"%string) (tmp (exprContext c) 0).
Proof.
  unfold copy8wCode,copyMixedPointers,byteSetup,wordSetup,saveCopyEnd,computeCopyEnd,guardedCopy,copyGuard,
    copyLoop,copyStep,copyMove,copyAdvance,copy8wLoop.
  repeat rewrite <-app_assoc; reflexivity.
Qed.
Lemma bytes_saved_word bs bp d t A reserved v : BytesAt (dmem d) bs bp -> bytesSafe (region reserved 8) bs bp ->
  WordStoreResult A d reserved v t -> BytesAt (dmem t) bs bp.
Proof.
  intros Bytes Safe Store j b E; rewrite (full_memory (word_store_frame Store)); [apply Bytes,E|].
  apply Safe; apply nth_error_Some; rewrite E; discriminate.
Qed.
Record Copy8wResult c w l d s ad ai aj count t : Prop := {
  copy8w_arrays : WordArraysAt (wordBase w) (AguaL.copy8w (AguaL.heap l) ad ai (AguaL.src8 (AguaL.heap l) s) aj (Z.to_nat (U count))) (dmem t);
  copy8w_bytes : BytesAt (dmem t) (AguaL.src8 (AguaL.heap l) s) (sourceBaseWord (exprContext c) w d s);
  copy8w_frame : FullFrame copyStepRegs
    (union (region (addr d (tmp (exprContext c) 0)) 8) (region (wordPointer (wordBase w ad) ai) (8*Z.to_nat (U count)))) d t
}.
Theorem copy8wCode_correct c path w l da di s si n d ad ai aj count : AllocationGood c ->
  ByteSetupInputs c w l d s si n aj count -> U aj+U count<=sourceLength l s ->
  WordSetupPre c w l d da di n ad ai count ->
  WordArraysAt (wordBase w) (AguaL.heap l) (dmem d) -> WordArraysFit (AguaL.heap l) ->
  WordArraysSeparated (wordBase w) (AguaL.heap l) ->
  WordArraysAway (wordBase w) (AguaL.heap l) (addr d (tmp (exprContext c) 0)) ->
  bytesSafe (region (addr d (tmp (exprContext c) 0)) 8) (AguaL.src8 (AguaL.heap l) s) (sourceBaseWord (exprContext c) w d s) ->
  BytesWordsSeparated (wordBase w) (AguaL.heap l) (AguaL.src8 (AguaL.heap l) s) (sourceBaseWord (exprContext c) w d s) ->
  (exists old,load 8 (dmem d) (addr d (tmp (exprContext c) 0))=Some old) ->
  U (bytePointer (sourceBaseWord (exprContext c) w d s) aj)+U count<wordModulus ->
  Triple (copy8wCode c path da di s si n) (fun t=>t=d) (fun t=>Copy8wResult c w l d s ad ai aj count t).
Proof.
  intros Good Source Bound Dest Arrays Fit Sep Away Safe Apart Owned EndFit; rewrite copy8w_factor.
  destruct (@source_parts (exprContext c) w l d s (bsi_array Source)) as [BytesFit Bytes].
  eapply triple_bind; [exact (@copyMixedPointers_correct c w l da di s si n d ad ai aj count Good Source Bound Dest)|].
  intros pointers Pointers.
  assert (Temp : addr pointers (tmp (exprContext c) 0)=addr d (tmp (exprContext c) 0)).
  { apply addr_regFrame with (A:=copyStepRegs); [exact (copy_pointers_frame Pointers)|apply temp_copy_free]. }
  eapply triple_bind; [apply (@saveCopyEnd_correct false c n pointers count)|].
  - apply block_operand_value; [exact (bsi_count_wf Source)|].
    eapply block_ready_frame; [exact Good|exact (bsi_count_wf Source)|exact copy_step_scratch|exact (copy_pointers_frame Pointers)|exact (bsi_count Source)].
  - rewrite (rf_memory (copy_pointers_frame Pointers)),Temp; exact Owned.
  - intros saved Store.
    assert (ArraysP : WordArraysAt (wordBase w) (AguaL.heap l) (dmem pointers)).
    { rewrite (rf_memory (copy_pointers_frame Pointers)); exact Arrays. }
    assert (AwayP : WordArraysAway (wordBase w) (AguaL.heap l) (addr pointers (tmp (exprContext c) 0))) by (rewrite Temp; exact Away).
    assert (BytesP : BytesAt (dmem pointers) (AguaL.src8 (AguaL.heap l) s) (sourceBaseWord (exprContext c) w d s)).
    { rewrite (rf_memory (copy_pointers_frame Pointers)); exact Bytes. }
    assert (BytesS : BytesAt (dmem saved) (AguaL.src8 (AguaL.heap l) s) (sourceBaseWord (exprContext c) w d s)).
    { eapply bytes_saved_word with (reserved:=addr pointers (tmp (exprContext c) 0)); [exact BytesP|rewrite Temp; exact Safe|exact Store]. }
    assert (CX : regs saved RCX=bytePointer (sourceBaseWord (exprContext c) w d s) aj).
    { rewrite (full_regs (word_store_frame Store) RCX ltac:(unfold oneReg; discriminate)); exact (copy_pointers_source Pointers). }
    assert (DX : regs saved RDX=wordPointer (wordBase w ad) ai).
    { rewrite (full_regs (word_store_frame Store) RDX ltac:(unfold oneReg; discriminate)); exact (copy_pointers_destination Pointers). }
    eapply triple_weaken; [intros t Eq; exact Eq| |apply (@guardedCopy8w_refines (wordBase w) (AguaL.heap l) ad ai
      (AguaL.src8 (AguaL.heap l) s) (sourceBaseWord (exprContext c) w d s) aj (Z.to_nat (U count)) saved
      (label c path "L"%string) (label c path "X"%string) (tmp (exprContext c) 0) (copyEndValue false (regs pointers RCX) count))].
    + intros t [Loop [Result Data]]; constructor; [exact Result|exact Data|].
      pose proof (@word_store_after_frame copyStepRegs (oneReg RAX) d pointers saved _ _ (copy_pointers_frame Pointers) Store) as Prefix.
      pose proof (full_trans (word_store_frame Prefix) (copy_loop_frame Loop)) as Whole; rewrite Temp,DX in Whole.
      eapply full_weaken; [|intros q Q; exact Q|exact Whole]; intros r [[R|R]|R]; [exact R|left; exact R|exact R].
    + eapply arrays_saved_word; [exact ArraysP|exact AwayP|exact Store].
    + exact Fit.
    + exact Sep.
    + exact BytesS.
    + exact Apart.
    + exact BytesFit.
    + rewrite Z2Nat.id by apply (proj1 (U_range count)); exact (wsp_bound Dest).
    + rewrite Z2Nat.id by apply (proj1 (U_range count)); exact Bound.
    + exact CX.
    + exact DX.
    + apply (@saved_copy_invariant false c (wordBase w) (AguaL.heap l) ad ai pointers saved count);
        [exact (copy_pointers_destination Pointers)|exact (wsp_bound Dest)|exact AwayP| |exact Store].
      change (U (regs pointers RCX)+1*U count<wordModulus); rewrite (copy_pointers_source Pointers),Z.mul_1_l; exact EndFit.
Qed.
Print Assumptions copy8wCode_correct.
End AguaLCopy8wCommand.
