(** The persistent cursor is the active top on tier zero and the
    saved top on tier one. Watch only nonempty slices whose descriptor
    is also present at the handoff. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLAbiLayout AguaLAbiInitialHeap AguaLPresizeLoaded
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots AguaLArenaPool AguaLArenaPoolAddress
  AguaLArenaPoolAlloc0 AguaLArenaScratchResetPoolLaws AguaLArenaWriteRecordValue
  AguaLFrontPoolRoom AguaLPendingSliceRows AguaLPendingSliceBounds AguaLPendingSliceHandoff
  AguaLPendingTempListAfterCells AguaLPendingTempListAfterDirect.
Import ListNotations X64Words AguaL AguaLAbiLayout AguaLAbiInitialHeap AguaLPresizeLoaded
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots AguaLArenaPool AguaLArenaPoolAddress
  AguaLArenaPoolAlloc0 AguaLArenaScratchResetPoolLaws AguaLArenaWriteRecordValue
  AguaLFrontPoolRoom AguaLPendingSliceRows AguaLPendingSliceBounds AguaLPendingSliceHandoff.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterFrontier.
Local Notation Inside := AguaLPendingTempListAfterCells.Inside.
Local Notation Covers := AguaLPendingTempListAfterCells.Covers.
Definition Tier m := poolTier (poolTop m) = W 0 \/ poolTier (poolTop m) = W 1.
Definition Mark final m f i o n :=
  f = Ls -> Pick final Ls i o n -> Inside o n -> n <> W 0 ->
  U o + U n <= U (alloc0Q m).
Definition Valid final m := Tier m /\ Good (Mark final m) m.
Definition Advance m t := Tier m -> Tier t /\ U (alloc0Q m) <= U (alloc0Q t).
Lemma initial input pins final : Valid final (loaded input pins).
Proof.
  split;[|apply AguaLPendingSliceHandoff.empty].
  left. unfold loaded,initialHeap,poolTop,readWord. rewrite load_heap_zero. reflexivity.
Qed.
Local Opaque U W add set64 poolTier poolIndex.
Lemma preserve final m t : Stable m t -> Advance m t -> Valid final m -> Valid final t.
Proof.
  intros Same Move [Tag Rows]. destruct (Move Tag) as [Next Order].
  split;[exact Next|]. apply (AguaLPendingSliceRows.transfer _ _ _ Same).
  intros f i o n Here IsList End Room Live.
  exact (Z.le_trans _ _ _ (Rows _ _ _ _ Here IsList End Room Live) Order).
Qed.
Lemma fixed m t : poolTop t = poolTop m -> poolSavedTop t = poolSavedTop m ->
  Advance m t.
Proof.
  intros Top Old. unfold Advance,Tier,alloc0Q. rewrite Top,Old. intros Tag. split;[exact Tag|lia].
Qed.
Lemma old_cell final m i o n x : Valid final m ->
  Pick m Ls i o n -> Pick final Ls i o n -> Inside o n -> Covers o n x ->
  U x < U (alloc0Q m).
Proof.
  intros [_ Rows] Here End Room Hit. unfold AguaLPendingTempListAfterCells.Covers in Hit.
  assert (Live : n <> W 0) by (intro Eq;rewrite Eq,zero_unsigned in Hit;lia).
  pose proof (Rows _ _ _ _ Here eq_refl End Room Live). lia.
Qed.
Lemma active m : Tier m -> tierA 0 (poolTier (poolTop m)) = tier0 0 ->
  U (alloc0Q m) = U (poolIndex (poolTop m)).
Proof.
  intros [Low|High] Tag.
  - unfold alloc0Q,alloc0Low. rewrite Low,X64Words.eqb_refl.
    rewrite pool_index_unsigned,Z.mod_small;[reflexivity|].
    split;[exact (proj1 (U_range _))|]. apply (proj1 (scratch_pool_low_iff _)).
    rewrite Low. apply X64Words.eqb_refl.
  - rewrite High in Tag. exact (False_rect _ (AguaLPendingTempListAfterDirect.tier_one Tag)).
Qed.
Lemma push m x y : Capacity m -> Reserved m x y ->
  (poolTier (poolTop m) = W 0 -> x = poolTop m) ->
  bound (W 0) (words m (tier0 1)) = true ->
  Advance m (set64 m (tier0 1) (W 0) (add x y)).
Proof.
  intros [Small _] [Tag Room] AtLow Slot. intro Before.
  pose proof (pool_room_small _ _ _ Small Room) as Limit.
  assert (Top : poolTop (set64 m (tier0 1) (W 0) (add x y)) = add x y).
  { unfold poolTop. rewrite read_word_here by exact Slot. reflexivity. }
  assert (Saved : poolSavedTop (set64 m (tier0 1) (W 0) (add x y)) = poolSavedTop m).
  { unfold poolSavedTop. apply read_word_set64_other. discriminate. }
  unfold Tier,alloc0Q,alloc0Low. rewrite Top,Saved,(pool_slice_tier _ _ Limit),Tag.
  split;[exact Before|]. destruct (X64Words.eqb (poolTier (poolTop m)) (W 0)) eqn:Low;[|lia].
  apply X64Words.eqb_spec in Low. rewrite (pool_slice_add_unsigned _ _ Limit), (AtLow Low).
  pose proof (U_range y). lia.
Qed.
Lemma allocated m n vs t : PoolSmall m -> PoolAlloc0Facts m n vs t ->
  alloc0Q t = add (alloc0Q m) n /\ Advance m t.
Proof.
  intros Small Facts.
  destruct (pool_alloc0_geometry _ _ _ _ Small Facts) as (_ & Sum & _ & Limit).
  pose proof (alloc0_store_bound _ _ _ _ Facts) as Slot.
  pose proof (proj2 (scratch_pool_low_iff _) Limit) as Low.
  assert (Tag : (Tier m -> Tier t) /\ alloc0Q t = add (alloc0Q m) n).
  { rewrite (alloc0_memory _ _ _ _ Facts).
    unfold alloc0Mem,alloc0Header. unfold alloc0Header in Slot.
    destruct (alloc0Low (poolTop m)) eqn:Which;try rewrite Which in Slot.
    - assert (Top : poolTop (set64 m (tier0 1) (W 0) (add (alloc0Q m) n)) = add (alloc0Q m) n).
      { unfold poolTop. apply read_word_here. exact Slot. }
      split.
      + intros _. left. rewrite Top. apply X64Words.eqb_spec. exact Low.
      + unfold alloc0Q at 1. rewrite Top.
        change (alloc0Low (add (alloc0Q m) n) = true) in Low. rewrite Low. reflexivity.
    - assert (Top : poolTop (set64 m (tier0 62) (W 0) (add (alloc0Q m) n)) = poolTop m).
      { unfold poolTop. apply read_word_set64_other. discriminate. }
      split.
      + unfold Tier. rewrite Top. exact (fun h => h).
      + unfold alloc0Q at 1. rewrite Top,Which.
        unfold poolSavedTop. apply read_word_here. exact Slot. }
  destruct Tag as [Next End]. split;[exact End|].
  intro Old. split;[exact (Next Old)|]. rewrite End,Sum. pose proof (U_range n). lia.
Qed.
End AguaLPendingTempListAfterFrontier.
Print Assumptions AguaLPendingTempListAfterFrontier.initial
  AguaLPendingTempListAfterFrontier.preserve AguaLPendingTempListAfterFrontier.old_cell
  AguaLPendingTempListAfterFrontier.push AguaLPendingTempListAfterFrontier.allocated.
