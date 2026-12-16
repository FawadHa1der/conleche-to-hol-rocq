(** The scratch reset handles both epoch branches for every constructor.
    On wrap use the selected vacated subarray. Otherwise the increment is
    strictly greater than every old live index, including wide applications. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema
  AguaLArenaSchemas AguaLArenaSlots AguaLArenaRelation AguaLArenaSlotGeometry
  AguaLArenaGrowZeroEffect AguaLArenaScratchResetCode AguaLArenaScratchResetMemory
  AguaLArenaScratchResetEpoch AguaLArenaScratchResetFrame AguaLArenaScratchResetSlotLaws
  AguaLArenaScratchResetSelectedArray.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema
  AguaLArenaSchemas AguaLArenaSlots AguaLArenaRelation AguaLArenaSlotGeometry
  AguaLArenaGrowZeroEffect AguaLArenaScratchResetCode AguaLArenaScratchResetMemory
  AguaLArenaScratchResetEpoch AguaLArenaScratchResetFrame AguaLArenaScratchResetSlotLaws
  AguaLArenaScratchResetSelectedArray.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingGraphSlots.

Lemma member c : In (slotArray (constructorSchema c)) scratchSlots.
Proof.
  destruct c;unfold scratchSlots;cbn [constructorSchema slotArray];
    repeat (first [left;reflexivity|right]).
Qed.

Lemma header_read c m f q :
  TierLayout (constructorSchema c) m (W 1) -> U q < 2 ->
  readWord (scratchResetMemory m f) (tierA (slotArray (constructorSchema c)) (W 1)) q =
  readWord m (tierA (slotArray (constructorSchema c)) (W 1)) q.
Proof.
  intros Layout Header.
  rewrite scratch_reset_scratch_read by apply member.
  destruct (U scratchLimit <=? U (readWord m (tier0 1) (W 62))); [|reflexivity].
  destruct (scratch_vac_layout_range _ _ Layout) as [Bytes Globals Sizes Reads].
  rewrite Reads.
  assert (Outside : inRange
    (U (slotOffset (slotArray (constructorSchema c)) m (W 1)) + 2)
    (U (slotOffset (slotArray (constructorSchema c)) m (W 1)) + 2 +
      2 * U (slotCount (slotArray (constructorSchema c)) m (W 1))) q = false).
  { unfold inRange. apply andb_false_iff. left. apply Z.leb_gt.
    pose proof (U_range (slotOffset (slotArray (constructorSchema c)) m (W 1))). lia. }
  rewrite Outside,andb_false_r. reflexivity.
Qed.

Lemma headers c m f :
  TierLayout (constructorSchema c) m (W 1) ->
  slotCount (slotArray (constructorSchema c)) (scratchResetMemory m f) (W 1) =
    slotCount (slotArray (constructorSchema c)) m (W 1) /\
  slotOffset (slotArray (constructorSchema c)) (scratchResetMemory m f) (W 1) =
    slotOffset (slotArray (constructorSchema c)) m (W 1).
Proof.
  intro Layout. split.
  - unfold slotCount. rewrite (header_read c m f (W 0) Layout) by (rewrite zero_unsigned;lia).
    reflexivity.
  - unfold slotOffset. apply (header_read c m f (W 1) Layout). rewrite one_unsigned. lia.
Qed.

Lemma layout c m f :
  TierLayout (constructorSchema c) m (W 1) ->
  TierLayout (constructorSchema c) (scratchResetMemory m f) (W 1).
Proof.
  intro Layout. destruct (headers c m f Layout) as [Count Offset].
  unfold TierLayout. rewrite Count,Offset,(proj1 (scratch_reset_frame m f)). exact Layout.
Qed.

Lemma vacated c m j : TierLayout (constructorSchema c) m (W 1) ->
  U j < U (slotCount (slotArray (constructorSchema c)) m (W 1)) ->
  readWord (scratchVacMemory (slotArray (constructorSchema c)) m)
    (tierA (slotArray (constructorSchema c)) (W 1))
    (slotAddress (slotArray (constructorSchema c)) m (W 1) j) = W 0.
Proof.
  intros Layout Index.
  destruct (scratch_vac_layout_range _ _ Layout) as [Bytes Globals Sizes Reads].
  rewrite Reads.
  assert (Inside : inRange
    (U (slotOffset (slotArray (constructorSchema c)) m (W 1)) + 2)
    (U (slotOffset (slotArray (constructorSchema c)) m (W 1)) + 2 +
      2 * U (slotCount (slotArray (constructorSchema c)) m (W 1)))
    (slotAddress (slotArray (constructorSchema c)) m (W 1) j) = true).
  { unfold inRange. rewrite (slot_address_value _ _ _ _ Layout Index).
    apply andb_true_iff. split; [apply Z.leb_le|apply Z.ltb_lt]; pose proof (U_range j);lia. }
  rewrite Inside. unfold tierEq. cbn [tierA arr hi]. rewrite Nat.eqb_refl. reflexivity.
Qed.

Theorem cleared c m f A D k eq R hash key tb :
  TierRelation A D k (constructorSchema c) eq R hash key m (W 1) tb ->
  TierLayout (constructorSchema c) m (W 1) ->
  bound (W 62) (words m (tier0 1)) = true ->
  forall j, U j < U (slotCount (slotArray (constructorSchema c)) (scratchResetMemory m f) (W 1)) ->
  slotValue (constructorSchema c) (scratchResetMemory m f) (W 1) j = W 0.
Proof.
  intros Tier Layout Ctl j Index.
  destruct (headers c m f Layout) as [Count Offset]. rewrite Count in Index.
  assert (Addr : slotAddress (slotArray (constructorSchema c)) (scratchResetMemory m f) (W 1) j =
    slotAddress (slotArray (constructorSchema c)) m (W 1) j).
  { unfold slotAddress,slotStart. now rewrite Offset. }
  unfold slotValue. rewrite scratch_slot_base_one,scratch_reset_epoch by exact Ctl.
  rewrite Addr. rewrite scratch_reset_scratch_read by apply member.
  destruct (U scratchLimit <=? U (readWord m (tier0 1) (W 62))) eqn:Wrap.
  - rewrite (vacated c m j Layout Index). apply slot_decode_zero.
  - apply Z.leb_gt in Wrap. change (U (readWord m (tier0 1) (W 62)) < 4611686018427387904) in Wrap.
    pose proof (tier_slot_bound_capacity _ _ _ _ _ _ _ _ _ _ _ Tier j Index) as Bound.
    unfold slotValue in Bound. rewrite scratch_slot_base_one in Bound.
    apply (scratch_slot_raise_free _ _ (nodeCapacity (constructorSchema c))).
    + exact Wrap.
    + unfold nodeCapacity. destruct (wideRecords (constructorSchema c)); lia.
    + exact Bound.
Qed.

End AguaLPendingGraphSlots.
Print Assumptions AguaLPendingGraphSlots.cleared AguaLPendingGraphSlots.layout.
