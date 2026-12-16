(** Two independent capacity checks. The saved cursor names the physical
    low pool, even when the active cursor selects the high array. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLAbiInitialHeap
  AguaLPresizeLoaded AguaLArenaMemory AguaLArenaSchemaArrays AguaLArenaWriteRecordValue
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots AguaLArenaPoolAlloc0
  AguaLArenaScratchResetCode AguaLArenaScratchResetMemory AguaLArenaScratchResetInvoke
  AguaLArenaScratchResetFrame AguaLArenaScratchResetPoolLaws AguaLArenaScratchResetPoolAccess
  AguaLFrontPoolRoom AguaLPendingLqReset AguaLPendingSliceHandoff AguaLPendingSliceBypass
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLBceState AguaLAbiInitialHeap
  AguaLPresizeLoaded AguaLArenaMemory AguaLArenaSchemaArrays AguaLArenaWriteRecordValue
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots AguaLArenaPoolAlloc0
  AguaLArenaScratchResetCode AguaLArenaScratchResetMemory AguaLArenaScratchResetInvoke
  AguaLArenaScratchResetFrame AguaLArenaScratchResetPoolLaws AguaLArenaScratchResetPoolAccess
  AguaLFrontPoolRoom AguaLPendingSliceHandoff.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingSliceBounds.
Local Notation P := AguaCheckerSourceProgram.
Definition Active m x :=
  U (poolIndex x) <= Z.of_nat (List.length (words m (tierA 0 (poolTier x)))).
Definition Saved m x := U x <= Z.of_nat (List.length (words m (tier0 0))).
Definition Capacity m := PoolSmall m /\ Active m (poolTop m) /\ Saved m (poolSavedTop m).
Definition Reserved m x y := poolTier x = poolTier (poolTop m) /\ PoolRoom m x y.
Lemma low : tierA 0 (W 0) = tier0 0.
Proof. reflexivity. Qed.
Lemma base : poolIndex scratchPoolBase = W 0.
Proof. reflexivity. Qed.
Lemma initial input pins : Capacity (loaded input pins).
Proof.
  assert (Zero : forall a, readWord (loaded input pins) a (W 0) = W 0).
  { intro a. unfold loaded,initialHeap,readWord. apply load_heap_zero. }
  split; [exact (AguaLPendingSliceBypass.initial input pins)|].
  unfold Active,Saved,poolTop,poolSavedTop. rewrite !Zero,pool_zero_index,zero_unsigned. split;lia.
Qed.
Lemma frame m t :
  (forall a, List.length (words t a) = List.length (words m a)) ->
  poolTop t = poolTop m -> poolSavedTop t = poolSavedTop m -> Capacity m -> Capacity t.
Proof.
  intros Sizes Top Keep. unfold Capacity,PoolSmall,Active,Saved.
  rewrite Top,Keep,!Sizes. exact (fun h => h).
Qed.
Local Opaque AguaCheckerSourceProgram W U add X64Words.eqb exec invoke set64.
Lemma low_cursor m x : U x < 1099511627776 -> (Active m x <-> Saved m x).
Proof.
  intro Small. pose proof (proj2 (scratch_pool_low_iff x) Small) as Tag.
  apply X64Words.eqb_spec in Tag. unfold Active,Saved. rewrite Tag,low,pool_index_unsigned.
  rewrite Z.mod_small by (pose proof (U_range x);lia). reflexivity.
Qed.
Lemma commit m x y :
  Capacity m -> PoolRoom m x y ->
  bound (W 0) (words m (tier0 1)) = true ->
  Capacity (set64 m (tier0 1) (W 0) (add x y)).
Proof.
  intros [Small [_ Old]] Room Bound.
  pose proof (pool_room_small _ _ _ Small Room) as Limit.
  unfold Capacity,Active,Saved,poolTop,poolSavedTop,PoolSmall.
  rewrite read_word_here by exact Bound.
  rewrite read_word_set64_other by discriminate. rewrite !size_set64.
  split; [exact Small|]. split; [|exact Old].
  rewrite (pool_slice_tier _ _ Limit),(pool_slice_index _ _ Limit),add_unsigned.
  rewrite Z.mod_small by (pose proof (pool_index_bound x);pose proof (U_range y);
    unfold wordModulus;lia). exact Room.
Qed.
Lemma alloc k n s vs t :
  invoke P (exec P k) "pool_alloc0" [n] s = Ok (vs,t) ->
  Capacity (heap s) -> Capacity (heap t).
Proof.
  intros Run [Small [Here Old]].
  assert (Code : lookup P "pool_alloc0" = Some exactPoolAlloc0).
  { rewrite pool_alloc0_literal. exact AguaLPendingSliceBypass.allocCode. }
  destruct (pool_alloc0_success _ _ _ _ _ _ _ Code Run) as [_ Facts].
  destruct (pool_alloc0_geometry _ _ _ _ Small Facts) as [Room [Sum [_ Limit]]].
  pose proof (alloc0_store_bound _ _ _ _ Facts) as Bound.
  rewrite (alloc0_memory _ _ _ _ Facts).
  assert (Fits : Saved (heap s) (add (alloc0Q (heap s)) n)).
  { unfold Saved. rewrite Sum. exact Room. }
  unfold alloc0Mem,alloc0Header. unfold alloc0Header in Bound.
  destruct (alloc0Low (poolTop (heap s)));
    unfold Capacity,Active,Saved,PoolSmall,poolTop,poolSavedTop.
  - rewrite read_word_here by exact Bound.
    rewrite read_word_set64_other by discriminate. rewrite !size_set64.
    exact (conj Small (conj (proj2 (low_cursor _ _ Limit) Fits) Old)).
  - rewrite read_word_set64_other by discriminate. rewrite read_word_here by exact Bound.
    rewrite !size_set64. exact (conj Small (conj Here Fits)).
Qed.
Lemma saved m f : Capacity m ->
  Saved m (poolSavedTop (scratchSavedMemory (scratchMemoryA (scratchPreMemory m) f))).
Proof.
  intros [_ [Here Old]]. set (b := scratchMemoryA (scratchPreMemory m) f).
  assert (Before : poolSavedTop b = poolSavedTop m /\ poolTop b = poolTop m).
  { unfold b. rewrite (proj2 (scratch_memory_a_frontiers _ _)),
      (proj2 (scratch_pre_frontiers _)),(proj1 (scratch_memory_a_frontiers _ _)),
      (proj1 (scratch_pre_frontiers _)). split;reflexivity. }
  destruct Before as [Prev Top].
  change (Saved m (poolSavedTop (if X64Words.eqb (poolTier (poolTop b)) (W 0)
    then set64 b (tier0 62) (W 0) (poolTop b) else b))).
  rewrite Top. destruct (X64Words.eqb _ _) eqn:Low; [|rewrite Prev;exact Old].
  apply scratch_pool_low_iff in Low.
  unfold poolSavedTop. rewrite read_word_set64,tier_eq_refl,X64Words.eqb_refl.
  destruct (bound (W 0) (words b (tier0 62))).
  - exact (proj1 (low_cursor _ _ Low) Here).
  - change (Saved m (poolSavedTop b)). rewrite Prev. exact Old.
Qed.
Lemma reset_memory m f : bound (W 62) (words m (tier0 1)) = true ->
  Capacity m -> Capacity (scratchResetMemory m f).
Proof.
  intros Ctl Cap. pose proof (saved m f Cap) as Next.
  destruct Cap as [Small _]. pose proof (proj1 (scratch_reset_frame m f)) as Sizes.
  unfold Capacity,Active,Saved,PoolSmall. rewrite !Sizes.
  split; [exact Small|]. set (b := scratchMemoryA (scratchPreMemory m) f) in *.
  assert (Room : bound (W 0) (words (scratchSavedMemory b) (tier0 1)) = true).
  { unfold scratchSavedMemory,b. destruct (X64Words.eqb _ _); unfold bound;
      try rewrite size_set64; rewrite scratch_memory_a_sizes,scratch_pre_sizes;
      exact (scratch_ctl62_top_room _ Ctl). }
  change (Active m (poolTop (scratchTopMemory b f)) /\ Saved m (poolSavedTop (scratchTopMemory b f))).
  unfold scratchTopMemory,poolTop,poolSavedTop. rewrite read_word_here by exact Room.
  rewrite read_word_set64_other by discriminate. split; [|exact Next].
  destruct (negb (X64Words.eqb f (W 0))).
  - unfold Active. rewrite base,zero_unsigned. lia.
  - assert (Limit : U (poolSavedTop (scratchSavedMemory b)) < 1099511627776).
    { unfold Saved in Next. destruct Small as [Lo _]. lia. }
    exact (proj2 (low_cursor _ _ Limit) Next).
Qed.
Lemma reset k f s vs t :
  invoke P (exec P k) "scratch_reset" [f] s = Ok (vs,t) ->
  Capacity (heap s) -> Capacity (heap t).
Proof.
  intros Run Cap.
  destruct (scratch_reset_success _ _ _ _ _ _ AguaLPendingLqReset.reset_code Run)
    as [_ [Final Ctl]].
  rewrite Final. exact (reset_memory _ _ Ctl Cap).
Qed.
End AguaLPendingSliceBounds.
