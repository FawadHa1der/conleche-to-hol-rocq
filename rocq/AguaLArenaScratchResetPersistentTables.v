(** Concrete persistent tier relations survive reset. The generation base
    at tier zero is zero even though the scratch generation changes. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots AguaLArenaTable AguaLArenaRelation
  AguaLArenaNullaryFind AguaLArenaNamePhysical AguaLArenaNameStringRecord
  AguaLArenaNameStringRelation AguaLArenaNameNumberRelation
  AguaLArenaScratchResetMemory AguaLArenaScratchResetSlotLaws AguaLArenaScratchResetNameFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots AguaLArenaTable AguaLArenaRelation
  AguaLArenaNullaryFind AguaLArenaNamePhysical AguaLArenaNameStringRecord
  AguaLArenaNameStringRelation AguaLArenaNameNumberRelation
  AguaLArenaScratchResetMemory AguaLArenaScratchResetSlotLaws AguaLArenaScratchResetNameFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaScratchResetPersistentTables.
Lemma scratch_slot_base_zero m : slotBase m(W 0)=W 0.
Proof.
  unfold slotBase;apply U_injective;rewrite mul_unsigned,!AguaLArenaSlots.zero_unsigned,Z.mul_0_r.
  reflexivity.
Qed.
Lemma scratch_reset_persistent_slot_count m f c : ResetNameConstructor c ->
  slotCount(slotArray(constructorSchema c))(scratchResetMemory m f)(W 0)=
  slotCount(slotArray(constructorSchema c))m(W 0).
Proof.
  intro Selected;unfold slotCount,readWord.
  change(tierA(slotArray(constructorSchema c))(W 0))with(tier0(slotArray(constructorSchema c))).
  rewrite scratch_reset_persistent_name_slots by exact Selected;reflexivity.
Qed.
Theorem scratch_reset_persistent_slot_value m f c j : ResetNameConstructor c ->
  slotValue(constructorSchema c)(scratchResetMemory m f)(W 0)j=
  slotValue(constructorSchema c)m(W 0)j.
Proof.
  intro Selected;unfold slotValue;rewrite !scratch_slot_base_zero.
  unfold slotAddress,slotStart,slotOffset,readWord.
  change(tierA(slotArray(constructorSchema c))(W 0))with(tier0(slotArray(constructorSchema c))).
  rewrite !scratch_reset_persistent_name_slots by exact Selected;reflexivity.
Qed.
Theorem scratch_reset_persistent_slot_key m f c j : ResetNameConstructor c ->
  slotKey(constructorSchema c)(scratchResetMemory m f)(W 0)j=
  slotKey(constructorSchema c)m(W 0)j.
Proof.
  intro Selected;unfold slotKey,slotAddress,slotStart,slotOffset,readWord.
  change(tierA(slotArray(constructorSchema c))(W 0))with(tier0(slotArray(constructorSchema c))).
  rewrite !scratch_reset_persistent_name_slots by exact Selected;reflexivity.
Qed.
Theorem scratch_reset_persistent_layout m f c : ResetNameConstructor c ->
  TierLayout(constructorSchema c)m(W 0) ->
  TierLayout(constructorSchema c)(scratchResetMemory m f)(W 0).
Proof.
  intros Selected Layout;unfold TierLayout,slotCount,slotOffset,readWord in *.
  change(tierA(slotArray(constructorSchema c))(W 0))with(tier0(slotArray(constructorSchema c)))in *.
  rewrite !scratch_reset_persistent_name_slots by exact Selected;exact Layout.
Qed.
Theorem scratch_reset_string_cons_record m f tier index key :
  NameStringConsRecord(scratchResetMemory m f)tier index key <-> NameStringConsRecord m tier index key.
Proof.
  unfold NameStringConsRecord;rewrite scratch_reset_string_record.
  rewrite scratch_reset_name_field by (right;left;reflexivity);reflexivity.
Qed.
Theorem scratch_reset_anon_persistent_tier m f tb :
  NullaryTier unit word NameKind(constructorSchema CAnon)m(W 0)tb ->
  NullaryTier unit word NameKind(constructorSchema CAnon)(scratchResetMemory m f)(W 0)tb.
Proof.
  intro Rel;unfold NullaryTier,TierRelation,SlotsOK in *.
  rewrite scratch_reset_persistent_name_count by (left;reflexivity).
  rewrite scratch_reset_name_record_array by (left;reflexivity).
  rewrite scratch_reset_persistent_slot_count by (left;reflexivity).
  assert(Values:forall j,slotValue(constructorSchema CAnon)(scratchResetMemory m f)(W 0)j=
    slotValue(constructorSchema CAnon)m(W 0)j).
  { intro j;apply scratch_reset_persistent_slot_value;left;reflexivity. }
  assert(Keys:forall j,slotKey(constructorSchema CAnon)(scratchResetMemory m f)(W 0)j=
    slotKey(constructorSchema CAnon)m(W 0)j).
  { intro j;apply scratch_reset_persistent_slot_key;left;reflexivity. }
  setoid_rewrite Values;setoid_rewrite Keys.
  exact Rel.
Qed.
Theorem scratch_reset_string_persistent_tier m f tb : NameStringTier m(W 0)tb ->
  NameStringTier(scratchResetMemory m f)(W 0)tb.
Proof.
  intro Rel;unfold NameStringTier,TierRelation,SlotsOK in *.
  rewrite scratch_reset_persistent_name_count by (right;left;reflexivity).
  rewrite scratch_reset_name_record_array by (right;left;reflexivity).
  rewrite scratch_reset_persistent_slot_count by (right;left;reflexivity).
  assert(Values:forall j,slotValue(constructorSchema CStr)(scratchResetMemory m f)(W 0)j=
    slotValue(constructorSchema CStr)m(W 0)j).
  { intro j;apply scratch_reset_persistent_slot_value;right;left;reflexivity. }
  assert(Keys:forall j,slotKey(constructorSchema CStr)(scratchResetMemory m f)(W 0)j=
    slotKey(constructorSchema CStr)m(W 0)j).
  { intro j;apply scratch_reset_persistent_slot_key;right;left;reflexivity. }
  setoid_rewrite Values;setoid_rewrite Keys.
  setoid_rewrite(scratch_reset_string_hash m f(W 0)).
  setoid_rewrite(scratch_reset_string_cons_record m f(W 0)).
  exact Rel.
Qed.
Theorem scratch_reset_number_persistent_tier m f tb : NameNumberTier m(W 0)tb ->
  NameNumberTier(scratchResetMemory m f)(W 0)tb.
Proof.
  intro Rel;unfold NameNumberTier,TierRelation,SlotsOK in *.
  rewrite scratch_reset_persistent_name_count by (right;right;reflexivity).
  rewrite scratch_reset_name_record_array by (right;right;reflexivity).
  rewrite scratch_reset_persistent_slot_count by (right;right;reflexivity).
  assert(Values:forall j,slotValue(constructorSchema CNum)(scratchResetMemory m f)(W 0)j=
    slotValue(constructorSchema CNum)m(W 0)j).
  { intro j;apply scratch_reset_persistent_slot_value;right;right;reflexivity. }
  assert(Keys:forall j,slotKey(constructorSchema CNum)(scratchResetMemory m f)(W 0)j=
    slotKey(constructorSchema CNum)m(W 0)j).
  { intro j;apply scratch_reset_persistent_slot_key;right;right;reflexivity. }
  setoid_rewrite Values;setoid_rewrite Keys.
  setoid_rewrite(scratch_reset_number_hash m f(W 0)).
  setoid_rewrite(scratch_reset_number_record m f(W 0)).
  exact Rel.
Qed.
End AguaLArenaScratchResetPersistentTables.
Print Assumptions AguaLArenaScratchResetPersistentTables.scratch_reset_string_persistent_tier.
Print Assumptions AguaLArenaScratchResetPersistentTables.scratch_reset_number_persistent_tier.
