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
Local Opaque scratchResetMemory slotValue slotKey slotCount count constructorSchema U W.
(** Transfer the search witnesses explicitly. In particular, the same probe
    distance d still finds the node and each preceding probe is occupied. *)
Lemma reset_persistent_tier A D k c eq (R : mem -> word -> word -> A -> Prop)
    (hash : mem -> word -> word -> word) (key : mem -> word -> word -> word -> Prop) m f tb :
  ResetNameConstructor c ->
  (forall i a, R m (W 0) i a -> R (scratchResetMemory m f) (W 0) i a) ->
  (forall i, hash (scratchResetMemory m f) (W 0) i = hash m (W 0) i) ->
  (forall i q, key m (W 0) i q -> key (scratchResetMemory m f) (W 0) i q) ->
  TierRelation A D k (constructorSchema c) eq R hash key m (W 0) tb ->
  TierRelation A D k (constructorSchema c) eq R hash key (scratchResetMemory m f) (W 0) tb.
Proof.
  intros Selected Record Hash Key
    [Count [Cap [Room [Records [Find [Back [Bound [Keys Probe]]]]]]]].
  unfold TierRelation, SlotsOK.
  rewrite scratch_reset_persistent_name_count by exact Selected.
  rewrite scratch_reset_name_record_array by exact Selected.
  rewrite scratch_reset_persistent_slot_count by exact Selected.
  pose proof (fun j => scratch_reset_persistent_slot_value m f c j Selected) as Value.
  split; [exact Count|]. split; [exact Cap|]. split; [exact Room|].
  split; [intros i a At; apply Record; exact (Records i a At)|].
  split; [exact Find|]. split; [exact Back|]. split.
  - intros j J. rewrite Value. exact (Bound j J).
  - split.
    + intros j J. rewrite Value, scratch_reset_persistent_slot_key by exact Selected.
      intro Nonzero. apply Key. exact (Keys j J Nonzero).
    + intros i I. destruct (Probe i I) as [d [Found Prior]]. exists d.
      rewrite Hash. split; [rewrite Value; exact Found|].
      intros e E. rewrite Value. exact (Prior e E).
Qed.

Theorem scratch_reset_anon_persistent_tier m f tb :
  NullaryTier unit word NameKind(constructorSchema CAnon)m(W 0)tb ->
  NullaryTier unit word NameKind(constructorSchema CAnon)(scratchResetMemory m f)(W 0)tb.
Proof.
  unfold NullaryTier. apply reset_persistent_tier.
  - left; reflexivity.
  - intros; exact I.
  - intros; reflexivity.
  - intros; assumption.
Qed.
Theorem scratch_reset_string_persistent_tier m f tb : NameStringTier m(W 0)tb ->
  NameStringTier(scratchResetMemory m f)(W 0)tb.
Proof.
  unfold NameStringTier. apply reset_persistent_tier.
  - right; left; reflexivity.
  - intros i a. apply (proj2 (scratch_reset_string_cons_record m f (W 0) i a)).
  - apply scratch_reset_string_hash.
  - intros i q. rewrite scratch_reset_string_hash. trivial.
Qed.
Theorem scratch_reset_number_persistent_tier m f tb : NameNumberTier m(W 0)tb ->
  NameNumberTier(scratchResetMemory m f)(W 0)tb.
Proof.
  unfold NameNumberTier. apply reset_persistent_tier.
  - right; right; reflexivity.
  - intros i a. apply (proj2 (scratch_reset_number_record m f (W 0) i a)).
  - apply scratch_reset_number_hash.
  - intros i q. rewrite scratch_reset_number_hash. trivial.
Qed.
End AguaLArenaScratchResetPersistentTables.
Print Assumptions AguaLArenaScratchResetPersistentTables.scratch_reset_string_persistent_tier.
Print Assumptions AguaLArenaScratchResetPersistentTables.scratch_reset_number_persistent_tier.
