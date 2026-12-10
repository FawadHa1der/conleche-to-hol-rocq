(** Exact final logical emptiness of only the three name slot tables.
    All nineteen physical blocks remain in the selected-array transformation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema
  AguaLArenaSchemas AguaLArenaSlots AguaLArenaRelation AguaLArenaSlotGeometry
  AguaLArenaNameStores AguaLArenaGrowZeroEffect AguaLArenaScratchResetCode
  AguaLArenaScratchResetMemory AguaLArenaScratchResetEpoch
  AguaLArenaScratchResetSlotLaws AguaLArenaScratchResetSelectedArray.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema
  AguaLArenaSchemas AguaLArenaSlots AguaLArenaRelation AguaLArenaSlotGeometry
  AguaLArenaNameStores AguaLArenaGrowZeroEffect AguaLArenaScratchResetCode
  AguaLArenaScratchResetMemory AguaLArenaScratchResetEpoch
  AguaLArenaScratchResetSlotLaws AguaLArenaScratchResetSelectedArray.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaScratchResetLogicalSlots.
Lemma reset_name_slot_member c : ResetNameConstructor c ->
  In(slotArray(constructorSchema c))scratchSlots.
Proof.
  intros[->|[->|->]];unfold scratchSlots;cbn[constructorSchema slotArray];auto.
Qed.
Theorem name_reset_header_read graph m f c q :
  NameStores graph m -> ResetNameConstructor c -> U q<2 ->
  readWord(scratchResetMemory m f)(tierA(slotArray(constructorSchema c))(W 1))q=
  readWord m(tierA(slotArray(constructorSchema c))(W 1))q.
Proof.
  intros Stores Selected Header.
  rewrite scratch_reset_scratch_read by (apply reset_name_slot_member;exact Selected).
  destruct(U scratchLimit<=?U(readWord m(tier0 1)(W 62)));[|reflexivity].
  destruct(name_wrap_single_block_range graph m c Stores Selected)as[Bytes Globals Sizes Reads].
  rewrite Reads.
  assert(Outside:inRange
    (U(slotOffset(slotArray(constructorSchema c))m(W 1))+2)
    (U(slotOffset(slotArray(constructorSchema c))m(W 1))+2+
      2*U(slotCount(slotArray(constructorSchema c))m(W 1)))q=false).
  { unfold inRange;rewrite(proj2(Z.leb_gt _ _)ltac:(pose proof(U_range(slotOffset(slotArray(constructorSchema c))m(W 1)));lia));reflexivity. }
  rewrite Outside,andb_false_r;reflexivity.
Qed.
Theorem name_reset_slot_header graph m f c :
  NameStores graph m -> ResetNameConstructor c ->
  slotCount(slotArray(constructorSchema c))(scratchResetMemory m f)(W 1)=
    slotCount(slotArray(constructorSchema c))m(W 1) /\
  slotOffset(slotArray(constructorSchema c))(scratchResetMemory m f)(W 1)=
    slotOffset(slotArray(constructorSchema c))m(W 1).
Proof.
  intros Stores Selected;split.
  - unfold slotCount;rewrite(name_reset_header_read graph m f c(W 0)Stores Selected)
      by (rewrite zero_unsigned;lia);reflexivity.
  - unfold slotOffset;apply name_reset_header_read;try assumption;rewrite one_unsigned;lia.
Qed.
Lemma name_reset_slot_address graph m f c j :
  NameStores graph m -> ResetNameConstructor c ->
  slotAddress(slotArray(constructorSchema c))(scratchResetMemory m f)(W 1)j=
  slotAddress(slotArray(constructorSchema c))m(W 1)j.
Proof.
  intros Stores Selected;unfold slotAddress,slotStart.
  rewrite(proj2(name_reset_slot_header graph m f c Stores Selected));reflexivity.
Qed.
Theorem name_wrap_vac_slot_zero graph m c j :
  NameStores graph m -> ResetNameConstructor c ->
  U j<U(slotCount(slotArray(constructorSchema c))m(W 1)) ->
  readWord(scratchVacMemory(slotArray(constructorSchema c))m)
    (tierA(slotArray(constructorSchema c))(W 1))
    (slotAddress(slotArray(constructorSchema c))m(W 1)j)=W 0.
Proof.
  intros Stores Selected Index.
  pose proof(name_store_scratch_layout graph m c Stores Selected)as Layout.
  destruct(name_wrap_single_block_range graph m c Stores Selected)as[Bytes Globals Sizes Reads].
  rewrite Reads.
  assert(Inside:inRange
    (U(slotOffset(slotArray(constructorSchema c))m(W 1))+2)
    (U(slotOffset(slotArray(constructorSchema c))m(W 1))+2+
      2*U(slotCount(slotArray(constructorSchema c))m(W 1)))
    (slotAddress(slotArray(constructorSchema c))m(W 1)j)=true).
  { unfold inRange;rewrite(slot_address_value _ _ _ _ Layout Index).
    apply andb_true_iff;split;[apply Z.leb_le|apply Z.ltb_lt];pose proof(U_range j);lia. }
  rewrite Inside;cbn[tierEq tierA arr hi];rewrite Nat.eqb_refl;reflexivity.
Qed.
Theorem name_reset_logical_slots_empty graph m f c :
  NameStores graph m -> ResetNameConstructor c ->
  bound(W 62)(words m(tier0 1))=true ->
  forall j,U j<U(slotCount(slotArray(constructorSchema c))(scratchResetMemory m f)(W 1)) ->
  slotValue(constructorSchema c)(scratchResetMemory m f)(W 1)j=W 0.
Proof.
  intros Stores Selected Ctl j Index.
  rewrite(proj1(name_reset_slot_header graph m f c Stores Selected))in Index.
  unfold slotValue;rewrite scratch_slot_base_one,scratch_reset_epoch by exact Ctl.
  rewrite(name_reset_slot_address graph m f c j Stores Selected).
  rewrite scratch_reset_scratch_read by (apply reset_name_slot_member;exact Selected).
  destruct(U scratchLimit<=?U(readWord m(tier0 1)(W 62)))eqn:Wrap.
  - rewrite(name_wrap_vac_slot_zero graph m c j Stores Selected Index);apply slot_decode_zero.
  - apply Z.leb_gt in Wrap;change(4611686018427387904>U(readWord m(tier0 1)(W 62)))in Wrap.
    apply(name_ordinary_raised_base_free graph m c j Stores Selected);assumption.
Qed.
End AguaLArenaScratchResetLogicalSlots.
Print Assumptions AguaLArenaScratchResetLogicalSlots.name_reset_logical_slots_empty.
