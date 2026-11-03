(** Saving the loop endpoint preserves separated source arrays and
    establishes every invariant used by the actual guarded copy body. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Frames X64RegFrame X64FullFrame
  AguaL AguaLArrayMemory AguaLHeapView AguaLCompilerLeaf AguaLCompileExpr AguaLGenObserve AguaLCompileContext
  AguaLWordStorePrimitive AguaLWordArrays AguaLBulkCopyStep AguaLBulkCopyBranch AguaLBulkCopyMemory AguaLBulkCopyInvariant AguaLCopyEnd.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64Frames X64RegFrame X64FullFrame AguaLArrayMemory AguaLHeapView
  AguaLCompilerLeaf AguaLCompileExpr AguaLGenObserve AguaLCompileContext AguaLWordStorePrimitive AguaLWordArrays
  AguaLBulkCopyStep AguaLBulkCopyBranch AguaLBulkCopyMemory AguaLBulkCopyInvariant AguaLCopyEnd.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLCopySavedInvariant.
Definition WordArraysAway bases h reserved := forall a i,(i<List.length (AguaL.words h a))%nat ->
  DisjointWords reserved (offset (bases a) (8*i)).
Lemma arrays_saved_word bases h d t A reserved v : WordArraysAt bases h (dmem d) -> WordArraysAway bases h reserved ->
  WordStoreResult A d reserved v t -> WordArraysAt bases h (dmem t).
Proof.
  intros Arrays Away Store a i w E; rewrite (word_store_memory Store),store_preserves_disjoint_word; [apply Arrays,E|].
  apply Away; apply nth_error_Some; rewrite E; discriminate.
Qed.
Lemma temp_copy_free c : AddressFree copyStepRegs (tmp (exprContext c) 0).
Proof. change (~copyStepRegs RSP /\ True); split; [unfold copyStepRegs,copyPointerRegs,regUnion,oneReg; intuition discriminate|exact I]. Qed.
Lemma temp_rax_free c : AddressFree (oneReg RAX) (tmp (exprContext c) 0).
Proof. change (~oneReg RAX RSP /\ True); split; [unfold oneReg; discriminate|exact I]. Qed.
Lemma saved_end_address c d t v : WordStoreResult (oneReg RAX) d (addr d (tmp (exprContext c) 0)) v t ->
  addr t (tmp (exprContext c) 0)=addr d (tmp (exprContext c) 0).
Proof. intro Store; eapply addr_fullFrame; [exact (word_store_frame Store)|apply temp_rax_free]. Qed.
Lemma copy_end_offset wide source count : copyEndValue wide source count=
  offset source (copyScale wide*Z.to_nat (U count)).
Proof. unfold copyEndValue,offset; rewrite Nat2Z.inj_mul,Z2Nat.id by apply (proj1 (U_range count)); reflexivity. Qed.
Lemma destination_word_offset bp index j : offset (wordPointer bp index) (8*j)=offset bp (8*(Z.to_nat (U index)+j)).
Proof. rewrite wordPointer_offset,offset_add; f_equal; lia. Qed.
Theorem saved_copy_invariant wide c bases h da index d t count :
  regs d RDX=wordPointer (bases da) index ->
  U index+U count<=Z.of_nat (List.length (AguaL.words h da)) ->
  WordArraysAway bases h (addr d (tmp (exprContext c) 0)) ->
  U (regs d RCX)+Z.of_nat (copyScale wide)*U count<wordModulus ->
  WordStoreResult (oneReg RAX) d (addr d (tmp (exprContext c) 0)) (copyEndValue wide (regs d RCX) count) t ->
  CopyLoopPre (copyScale wide) (Z.to_nat (U count)) t (tmp (exprContext c) 0) (copyEndValue wide (regs d RCX) count).
Proof.
  intros DX Bound Away Fit Store.
  assert (CX : regs t RCX=regs d RCX) by (apply (full_regs (word_store_frame Store)); unfold oneReg; discriminate).
  assert (DX' : regs t RDX=regs d RDX) by (apply (full_regs (word_store_frame Store)); unfold oneReg; discriminate).
  constructor.
  - destruct wide; cbn [copyScale]; lia.
  - rewrite CX,Nat2Z.inj_mul,Z2Nat.id by apply (proj1 (U_range count)); exact Fit.
  - rewrite CX; apply copy_end_offset.
  - apply temp_copy_free.
  - rewrite (saved_end_address Store),(word_store_memory Store); apply load_store_word.
  - intros j J; rewrite (saved_end_address Store),DX',DX,destination_word_offset.
    pose proof (Away da (Z.to_nat (U index)+j)%nat ltac:(pose proof (U_range index); pose proof (U_range count); lia)) as Sep.
    intros k K [i [I Eq]]; exact (Sep k i K I Eq).
Qed.
Print Assumptions saved_copy_invariant.
End AguaLCopySavedInvariant.
