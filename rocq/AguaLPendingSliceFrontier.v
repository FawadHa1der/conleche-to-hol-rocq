(** Cursor bookkeeping across the two operations that can write the saved
    low frontier PT0[0].  Its tag is always zero, even while the active
    pool lives on the high tier. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLAbiInitialHeap
  AguaLPresizeLoaded AguaLArenaMemory AguaLArenaSchemaArrays AguaLArenaWriteRecordValue
  AguaLArenaPool AguaLArenaPoolAlloc0 AguaLArenaPoolCopy0Loop
  AguaLArenaPoolCopy0Memory AguaLArenaPoolCopy0
  AguaLArenaScratchResetCode AguaLArenaScratchResetMemory AguaLArenaScratchResetInvoke
  AguaLArenaScratchResetEpoch AguaLArenaScratchResetNameFrame
  AguaLArenaScratchResetNameControl AguaLArenaScratchResetSlices
  AguaLArenaScratchResetPoolLaws AguaLArenaScratchResetPoolAccess
  AguaLPendingLqReset AguaLPendingSliceHandoff AguaLPendingSliceBypass
  AguaLPendingSliceCursor AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLBceState AguaLAbiInitialHeap
  AguaLPresizeLoaded AguaLArenaMemory AguaLArenaSchemaArrays AguaLArenaWriteRecordValue
  AguaLArenaPool AguaLArenaPoolAlloc0 AguaLArenaPoolCopy0Loop
  AguaLArenaPoolCopy0Memory AguaLArenaPoolCopy0
  AguaLArenaScratchResetCode AguaLArenaScratchResetMemory AguaLArenaScratchResetInvoke
  AguaLArenaScratchResetEpoch AguaLArenaScratchResetNameFrame
  AguaLArenaScratchResetNameControl AguaLArenaScratchResetSlices
  AguaLArenaScratchResetPoolLaws AguaLArenaScratchResetPoolAccess
  AguaLPendingSliceHandoff AguaLPendingSliceBypass AguaLPendingSliceCursor.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingSliceFrontier.
Local Notation P := AguaCheckerSourceProgram.
Definition Valid m := Cursor m /\ poolTier (poolSavedTop m) = W 0.
Lemma initial input pins : Valid (loaded input pins).
Proof.
  assert (Zero : forall a, readWord (loaded input pins) a (W 0) = W 0).
  { intro a. unfold loaded,initialHeap,readWord. apply load_heap_zero. }
  split.
  - intros _. unfold poolTop. rewrite Zero. exact pool_zero_tier.
  - unfold poolSavedTop. rewrite Zero. exact pool_zero_tier.
Qed.
Lemma frame m t :
  poolTop t = poolTop m -> Flag t = Flag m -> poolSavedTop t = poolSavedTop m ->
  Valid m -> Valid t.
Proof. unfold Valid,Cursor. intros Top F Saved. rewrite Top,F,Saved. exact (fun h => h). Qed.
Lemma apart : W 0 <> W 1.
Proof. vm_compute;discriminate. Qed.
Local Opaque AguaCheckerSourceProgram W U add X64Words.eqb exec invoke.
Lemma alloc m n :
  PoolSmall m -> PoolAlloc0Facts m n [alloc0Q m] (alloc0Mem m n) ->
  Valid m -> Valid (alloc0Mem m n).
Proof.
  intros Small Facts [Active Saved].
  pose proof (proj2 (proj2 (proj2 (pool_alloc0_geometry _ _ _ _ Small Facts)))) as Limit.
  pose proof (alloc0_store_bound _ _ _ _ Facts) as Bound.
  apply (proj2 (scratch_pool_low_iff _)) in Limit. apply X64Words.eqb_spec in Limit.
  unfold alloc0Mem,alloc0Header in *. destruct (alloc0Low (poolTop m)).
  - split.
    + intro Off. unfold poolTop at 1. rewrite read_word_here by exact Bound. exact Limit.
    + unfold poolSavedTop. rewrite read_word_set64_other by discriminate. exact Saved.
  - split.
    + unfold Cursor,Flag,poolTop. rewrite !read_word_set64_other by discriminate. exact Active.
    + unfold poolSavedTop at 1. rewrite read_word_here by exact Bound. exact Limit.
Qed.
Lemma copy k s o n vs t :
  invoke P (exec P k) "pool_copy0" [o;n] s = Ok (vs,t) ->
  PoolSmall (heap s) -> Valid (heap s) -> Valid (heap t).
Proof.
  intros Run Small Good.
  destruct (pool_copy0_literal_success _ _ _ _ _ _ _ copyCode allocCode Run)
    as [_ [Facts [_ Final]]].
  rewrite Final. refine (frame (alloc0Mem (heap s) n) _ _ _ _ (alloc _ _ Small Facts Good));
    unfold poolTop,Flag,poolSavedTop,readWord; rewrite cp0W_other by discriminate; reflexivity.
Qed.

Lemma flag m f :
  bound (W 62) (words m (tier0 1)) = true -> Flag (scratchResetMemory m f) = f.
Proof.
  intro Ctl. unfold Flag,scratchResetMemory,scratchTailMemory.
  rewrite scratch_top_other_control by exact apart.
  unfold scratchMemoryA. rewrite scratch_zero_ctl_read by
    (apply scratch_counts_apart; vm_compute;reflexivity).
  apply read_word_here. unfold bound. rewrite size_set64,scratch_pre_sizes.
  exact (scratch_ctl_small_index _ 1 ltac:(lia) Ctl).
Qed.
Lemma saved m f :
  poolTier (poolSavedTop m) = W 0 ->
  poolTier (poolSavedTop (scratchResetMemory m f)) = W 0.
Proof.
  intro Old.
  set (b := scratchMemoryA (scratchPreMemory m) f).
  assert (Before : poolTier (poolSavedTop b) = W 0).
  { unfold b. rewrite (proj2 (scratch_memory_a_frontiers _ _)),
      (proj2 (scratch_pre_frontiers _)). exact Old. }
  change (poolTier (poolSavedTop (scratchTopMemory b f)) = W 0).
  unfold scratchTopMemory,poolSavedTop.
  rewrite read_word_set64_other by discriminate.
  change (poolTier (poolSavedTop (scratchSavedMemory b)) = W 0).
  unfold scratchSavedMemory.
  change (poolTier (poolSavedTop (if X64Words.eqb (poolTier (poolTop b)) (W 0)
    then set64 b (tier0 62) (W 0) (poolTop b) else b)) = W 0).
  destruct (X64Words.eqb (poolTier (poolTop b)) (W 0)) eqn:Low; [|exact Before].
  apply X64Words.eqb_spec in Low. unfold poolSavedTop.
  rewrite read_word_set64,tier_eq_refl,X64Words.eqb_refl.
  destruct (bound (W 0) (words b (tier0 62))); [exact Low|exact Before].
Qed.
Theorem reset k f s vs t :
  invoke P (exec P k) "scratch_reset" [f] s = Ok (vs,t) ->
  Valid (heap s) -> Valid (heap t).
Proof.
  intros Run [_ Saved].
  destruct (scratch_reset_success _ _ _ _ _ _ AguaLPendingLqReset.reset_code Run)
    as [_ [Final Ctl]].
  split.
  - intro Off. assert (F : f = W 0).
    { rewrite Final in Off. cbn [setHeap heap] in Off.
      rewrite flag in Off by exact Ctl. exact Off. }
    subst f. rewrite (proj1 (scratch_reset_success_frontiers _ _ _ _ _
      AguaLPendingLqReset.reset_code Run)). unfold scratchPersistentTop.
    destruct (X64Words.eqb (poolTier (poolTop (heap s))) (W 0)) eqn:Low.
    + apply X64Words.eqb_spec; exact Low.
    + exact Saved.
  - rewrite Final. exact (saved _ _ Saved).
Qed.
End AguaLPendingSliceFrontier.
Print Assumptions AguaLPendingSliceFrontier.initial AguaLPendingSliceFrontier.alloc
  AguaLPendingSliceFrontier.copy AguaLPendingSliceFrontier.flag
  AguaLPendingSliceFrontier.saved AguaLPendingSliceFrontier.reset.
