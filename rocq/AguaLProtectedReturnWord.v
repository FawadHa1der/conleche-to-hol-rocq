(** The return-address word is preserved by the physical Pres predicate,
    including callee TPost paths whose stack pointer has already returned. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalFrame AguaLProtectedMemory AguaLStatementPost AguaLPhysicalReturnAddress.
Import X64Words X64 X64Memory X64MemoryFrames AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalFrame AguaLProtectedMemory AguaLStatementPost AguaLPhysicalReturnAddress.
Set Implicit Arguments.
Module AguaLProtectedReturnWord.
Theorem protected_return_pres G d u F : LayoutOk G -> FrameBounds G d F -> Pres G (frameTop d F) (dmem d) (dmem u) ->
  load 8 (dmem u) (address (frameTop d F))=load 8 (dmem d) (address (frameTop d F)).
Proof.
  intros L B Post; apply load_ext; intros b Byte; rewrite address_offset.
  pose proof (@frame_return_stack G d F b B Byte) as Stack; apply (pres_same Post).
  - eapply frame_return_bound; [exact L|exact B|lia].
  - intros [_ Above]; lia.
  - exact (@layout_stack_array G L _ Stack).
  - intros Result; exact (@layout_table_stack G L _ (result_in_table Result) Stack).
  - intros Global; exact (@layout_table_stack G L _ (global_in_table Global) Stack).
Qed.
Print Assumptions protected_return_pres.
End AguaLProtectedReturnWord.
