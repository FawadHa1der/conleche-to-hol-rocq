(** A global store is separated from every actual unallocated local slot.
    Allocated locals and the cached tier are protected by the actual pool. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Frames X64FullFrame AguaL AguaLCompileContext AguaLTier
  AguaLLocalTarget AguaLLocalState AguaLAllocationFacts AguaLCommandRegisters AguaLWFLeafSafe AguaLPoolStateFrame
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLPhysicalGlobalRegions AguaLTemporaryFit AguaLPhysicalFrameFit.
Import ListNotations X64Words X64 X64Memory X64Frames X64FullFrame AguaLCompileContext AguaLTier
  AguaLLocalTarget AguaLLocalState AguaLAllocationFacts AguaLCommandRegisters AguaLWFLeafSafe AguaLPoolStateFrame
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLPhysicalGlobalRegions AguaLTemporaryFit AguaLPhysicalFrameFit.
Set Implicit Arguments.
Module AguaLPhysicalGlobalLocals.
Lemma global_region_not_stack G g q : LayoutOk G -> (g<AguaLTable.AguaLTable.ng (layoutTable G))%nat ->
  region (address (globalAddress G g)) 8 q -> ~InStack G (Z.to_nat (U q)).
Proof.
  intros L Gg Reg Stack; pose proof (@global_region_coordinate G g q L Gg Reg) as Cell.
  apply (@layout_table_stack G L (Z.to_nat (U q))); [|exact Stack]; apply global_in_table.
  unfold GlobalCell,globalAddress,InGlobal in *; lia.
Qed.
Theorem physical_global_locals_safe G c d F g : LayoutOk G -> FrameBounds G d F -> SlotFit c F ->
  (g<AguaLTable.AguaLTable.ng (layoutTable G))%nat -> LocalsSafe c d (region (address (globalAddress G g)) 8).
Proof.
  intros L Bounds Slots Gg x X Alloc i I Reg.
  apply (@global_region_not_stack G g (offset (addr d (localSlot x)) i) L Gg Reg).
  eapply fit_local_stack; [exact L|exact Bounds|exact Slots|exact X|].
  unfold localRegion; rewrite Alloc; exists i; auto.
Qed.
Theorem physical_global_local_frame G c l d u F g : LayoutOk G -> FrameBounds G d F -> SlotFit c F ->
  (g<AguaLTable.AguaLTable.ng (layoutTable G))%nat -> AllocationGood c -> LocalsAt c l d -> CachedTier (exprContext c) l d ->
  FullFrame (fun r=>In r (pool c)) (region (address (globalAddress G g)) 8) d u ->
  LocalsAt c l u /\ CachedTier (exprContext c) l u.
Proof.
  intros L Bounds Slots Gg Good Loc Cache Fm; split.
  - eapply locals_pool_frame; [exact Good|exact Loc|eapply physical_global_locals_safe; eauto|exact Fm].
  - intros x X; rewrite (full_regs Fm RSI (@pool_cached c x X)); exact (Cache x X).
Qed.
Print Assumptions physical_global_local_frame.
End AguaLPhysicalGlobalLocals.
