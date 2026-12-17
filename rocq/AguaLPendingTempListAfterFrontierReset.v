(** On the loaded path PT0[0] exists. A reset saves the persistent
    cursor before changing tiers. The active tier is restored from
    this same saved value when scratch mode ends. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLBce AguaLBceFacts
  AguaLBcePostContract AguaLBcePost AguaLAbiLayout AguaLAbiBinaryValues AguaLAbiInitialHeap
  AguaLArenaMemory AguaLArenaSlots AguaLArenaWriteRecordValue AguaLArenaPool AguaLArenaPoolAlloc0
  AguaLArenaScratchResetCode AguaLArenaScratchResetMemory AguaLArenaScratchResetInvoke
  AguaLArenaScratchResetFrame AguaLArenaScratchResetPoolLaws AguaLArenaScratchResetPoolAccess
  AguaLPendingLqReset AguaLPendingLqPath AguaLPendingSliceBounds AguaLPendingSliceHandoff
  AguaLPendingSliceTrace AguaLPendingTempListAfterFrontier AguaCheckerTable AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLBceState AguaLBceFacts AguaLBcePostContract AguaLBcePost
  AguaLAbiLayout AguaLAbiBinaryValues AguaLAbiInitialHeap AguaLArenaMemory AguaLArenaSlots
  AguaLArenaWriteRecordValue AguaLArenaPool AguaLArenaPoolAlloc0
  AguaLArenaScratchResetCode AguaLArenaScratchResetMemory AguaLArenaScratchResetInvoke
  AguaLArenaScratchResetFrame AguaLArenaScratchResetPoolLaws AguaLArenaScratchResetPoolAccess
  AguaLPendingLqPath AguaLPendingSliceBounds AguaLPendingSliceHandoff AguaLPendingSliceTrace
  AguaLPendingTempListAfterFrontier.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterFrontierReset.
Local Notation P := AguaCheckerSourceProgram.
Definition Slot m := bound (W 0) (words m (tier0 62)) = true.
Lemma size : 0 < abiSizeZ checkerTable (tier0 62).
Proof. vm_compute. reflexivity. Qed.
Lemma high : poolTier scratchPoolBase = W 1.
Proof. reflexivity. Qed.
Lemma scratch : alloc0Low scratchPoolBase = false.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram checkerTable W U abiWords abiSz Nat.pow invoke exec.
Lemma initial input pins : Slot (loaded input pins).
Proof.
  unfold Slot,bound. apply Z.ltb_lt. rewrite zero_unsigned.
  change (0 < Z.of_nat (List.length (repeat (W 0) (abiSz checkerTable (tier0 62))))).
  rewrite repeat_length, <- abi_size_binary. exact size.
Qed.
Lemma keeps k c s t : Slot (heap s) ->
  step P (exec P k) c s = Ok (Normal,t) -> Slot (heap t).
Proof.
  intros Start Run. unfold Slot,bound.
  rewrite (proj2 (post_sizes (@fsound_stepExec P k c s AguaLBce.empty Normal t
    Run (holds_empty s))) _). exact Start.
Qed.
Lemma reached input pins fuel owner k c s :
  site fuel (loaded input pins) owner k c s -> Slot (heap s).
Proof.
  intro Path. unfold site in Path. induction Path as
    [fd Lookup
    |owner k c d s Parent IH
    |owner k c d s mid Parent IH Prefix
    |owner k test c d s b Parent IH Test
    |owner k test c s Parent IH Test
    |owner k test c s mid Parent IH Test Prefix
    |owner k outputs name args s values fd Parent IH Args Lookup].
  - exact (initial input pins).
  - exact IH.
  - exact (keeps _ _ _ _ IH Prefix).
  - exact IH.
  - exact IH.
  - exact (keeps _ _ _ _ IH Prefix).
  - exact IH.
Qed.
Lemma low m : Capacity m -> alloc0Low (alloc0Q m) = true.
Proof.
  intros [[Small _] [_ Saved]]. unfold alloc0Q. destruct (alloc0Low (poolTop m)) eqn:Top.
  - exact Top.
  - unfold alloc0Low. apply (proj2 (scratch_pool_low_iff _)).
    unfold AguaLPendingSliceBounds.Saved in Saved. lia.
Qed.
Local Opaque add sub set64 poolTier X64Words.eqb.
Lemma reset_memory m f : Capacity m -> Slot m ->
  bound (W 62) (words m (tier0 1)) = true -> Advance m (scratchResetMemory m f).
Proof.
  intros Cap Pt Ctl _. set (b := scratchMemoryA (scratchPreMemory m) f).
  assert (SlotB : bound (W 0) (words b (tier0 62)) = true).
  { unfold b,bound. rewrite scratch_memory_a_sizes,scratch_pre_sizes. exact Pt. }
  assert (Saved : poolSavedTop (scratchSavedMemory b) = alloc0Q m).
  { rewrite (scratch_saved_frontier _ SlotB). unfold scratchPersistentTop,b.
    rewrite (proj1 (scratch_memory_a_frontiers _ _)),(proj2 (scratch_memory_a_frontiers _ _)),
      (proj1 (scratch_pre_frontiers _)),(proj2 (scratch_pre_frontiers _)). reflexivity. }
  assert (Room : bound (W 0) (words (scratchSavedMemory b) (tier0 1)) = true).
  { unfold scratchSavedMemory,b. destruct (X64Words.eqb _ _); unfold bound;
      try rewrite size_set64; rewrite scratch_memory_a_sizes,scratch_pre_sizes;
      exact (scratch_ctl62_top_room _ Ctl). }
  assert (Top : poolTop (scratchResetMemory m f) =
    if negb (X64Words.eqb f (W 0)) then scratchPoolBase else alloc0Q m).
  { change (poolTop (scratchTopMemory b f) =
      if negb (X64Words.eqb f (W 0)) then scratchPoolBase else alloc0Q m).
    unfold poolTop,scratchTopMemory. rewrite read_word_here by exact Room.
    rewrite <- Saved. reflexivity. }
  assert (Other : poolSavedTop (scratchResetMemory m f) = alloc0Q m).
  { change (poolSavedTop (scratchTopMemory b f) = alloc0Q m).
    unfold poolSavedTop,scratchTopMemory. rewrite read_word_set64_other by discriminate. exact Saved. }
  unfold AguaLPendingTempListAfterFrontier.Tier. unfold alloc0Q at 2.
  rewrite Top,Other. destruct (negb (X64Words.eqb f (W 0))).
  - rewrite scratch. split;[right;exact high|lia].
  - rewrite (low _ Cap). split;[left;apply X64Words.eqb_spec;exact (low _ Cap)|lia].
Qed.
Theorem reset k f s vs t : Capacity (heap s) -> Slot (heap s) ->
  invoke P (exec P k) "scratch_reset" [f] s = Ok (vs,t) -> Advance (heap s) (heap t).
Proof.
  intros Cap Pt Run.
  destruct (scratch_reset_success _ _ _ _ _ _ AguaLPendingLqReset.reset_code Run)
    as [_ [Final Ctl]]. rewrite Final. exact (reset_memory _ _ Cap Pt Ctl).
Qed.
End AguaLPendingTempListAfterFrontierReset.
Print Assumptions AguaLPendingTempListAfterFrontierReset.reached
  AguaLPendingTempListAfterFrontierReset.reset.
