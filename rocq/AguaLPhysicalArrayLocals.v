(** Every bounded physical array write is outside the actual unallocated
    stack slots, without requiring allocated locals to occupy frame space. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Frames X64FullFrame AguaL AguaLCompileContext AguaLTier
  AguaLLocalTarget AguaLLocalState AguaLAllocationFacts AguaLCommandRegisters AguaLWFLeafSafe AguaLPoolStateFrame
  AguaLTable AguaLPhysicalLayout AguaLPhysicalFrame AguaLTemporaryFit AguaLPhysicalFrameFit AguaLPhysicalArrayRegions.
Import ListNotations X64Words X64 X64Memory X64Frames X64FullFrame AguaLCompileContext AguaLTier
  AguaLLocalTarget AguaLLocalState AguaLAllocationFacts AguaLCommandRegisters AguaLWFLeafSafe AguaLPoolStateFrame
  AguaLTable AguaLPhysicalLayout AguaLPhysicalFrame AguaLTemporaryFit AguaLPhysicalFrameFit AguaLPhysicalArrayRegions.
Set Implicit Arguments.
Module AguaLPhysicalArrayLocals.
Theorem physical_array_locals_safe G c d F p A : LayoutOk G -> FrameBounds G d F -> SlotFit c F ->
  (p<nb (layoutTable G)+nw (layoutTable G))%nat -> ArrayAddresses G p A -> LocalsSafe c d A.
Proof.
  intros L Bounds Slots P Arr x X Alloc i I Aq; apply (@layout_stack_array G L (Z.to_nat (U (offset (addr d (localSlot x)) i)))).
  - eapply fit_local_stack; [exact L|exact Bounds|exact Slots|exact X|].
    unfold localRegion; rewrite Alloc; exists i; auto.
  - exists p; split; [exact P|apply Arr,Aq].
Qed.
Theorem physical_array_local_frame G c l d u F p A : LayoutOk G -> FrameBounds G d F -> SlotFit c F ->
  (p<nb (layoutTable G)+nw (layoutTable G))%nat -> ArrayAddresses G p A ->
  AllocationGood c -> LocalsAt c l d -> CachedTier (exprContext c) l d ->
  FullFrame (fun r=>In r (pool c)) A d u -> LocalsAt c l u /\ CachedTier (exprContext c) l u.
Proof.
  intros L Bounds Slots P Arr Good Loc Cache Fm; split.
  - eapply locals_pool_frame; [exact Good|exact Loc|eapply physical_array_locals_safe; eauto|exact Fm].
  - intros x X; rewrite (full_regs Fm RSI (@pool_cached c x X)); exact (Cache x X).
Qed.
Print Assumptions physical_array_locals_safe.
Print Assumptions physical_array_local_frame.
End AguaLPhysicalArrayLocals.
