(** Protected caller memory contains the concrete RET word at frameTop.
    Preservation follows byte-by-byte from the actual layout and SPost. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalFrame AguaLProtectedMemory AguaLStatementPost.
Import X64Words X64 X64Memory X64MemoryFrames AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalFrame AguaLProtectedMemory AguaLStatementPost.
Set Implicit Arguments.
Module AguaLPhysicalReturnAddress.
Lemma frame_return_stack G d F b : FrameBounds G d F -> (b<8)%nat -> InStack G (frameTop d F+b).
Proof. unfold FrameBounds,frameTop,InStack; lia. Qed.
Lemma frame_return_bound G d F b : LayoutOk G -> FrameBounds G d F -> (b<=8)%nat ->
  (Z.of_nat (frameTop d F+b)<wordModulus)%Z.
Proof. intros L B Byte; pose proof (layout_stack_end L); unfold FrameBounds in B; lia. Qed.
Theorem protected_return_word G d u F : LayoutOk G -> FrameBounds G d F -> SPost G F d u ->
  load 8 (dmem u) (address (frameTop d F))=load 8 (dmem d) (address (frameTop d F)).
Proof.
  intros L B Post; apply load_ext; intros b Byte; rewrite address_offset.
  pose proof (@frame_return_stack G d F b B Byte) as Stack.
  apply (pres_same (sp_memory Post)).
  - eapply frame_return_bound; [exact L|exact B|lia].
  - intros [_ Above]; lia.
  - exact (@layout_stack_array G L _ Stack).
  - intros Result; exact (@layout_table_stack G L _ (result_in_table Result) Stack).
  - intros Global; exact (@layout_table_stack G L _ (global_in_table Global) Stack).
Qed.
Print Assumptions protected_return_word.
End AguaLPhysicalReturnAddress.
