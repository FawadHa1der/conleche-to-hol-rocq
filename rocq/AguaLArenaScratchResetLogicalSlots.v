(** Exact final logical emptiness of only the three name slot tables.
    All nineteen physical blocks remain in the selected-array transformation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool Strings.String micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema
  AguaLArenaSchemas AguaLArenaSlots AguaLArenaRelation AguaLArenaSlotGeometry
  AguaLArenaNameStores AguaLArenaGrowZeroEffect AguaLArenaScratchResetCode
  AguaLArenaScratchResetMemory AguaLArenaScratchResetEpoch AguaLArenaScratchResetFrame
  AguaLArenaScratchResetInvoke
  AguaLArenaScratchResetSlotLaws AguaLArenaScratchResetSelectedArray.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema
  AguaLArenaSchemas AguaLArenaSlots AguaLArenaRelation AguaLArenaSlotGeometry
  AguaLArenaNameStores AguaLArenaGrowZeroEffect AguaLArenaScratchResetCode
  AguaLArenaScratchResetMemory AguaLArenaScratchResetEpoch AguaLArenaScratchResetFrame
  AguaLArenaScratchResetInvoke
  AguaLArenaScratchResetSlotLaws AguaLArenaScratchResetSelectedArray.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaScratchResetLogicalSlots.
Lemma reset_name_slot_member c : ResetNameConstructor c ->
  In(slotArray(constructorSchema c))scratchSlots.
Proof.
  intros [ -> | [ -> | -> ] ];unfold scratchSlots;cbn[constructorSchema slotArray];
    repeat(first[left;reflexivity|right]).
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
  { unfold inRange;apply andb_false_iff;left;apply Z.leb_gt.
    pose proof(U_range(slotOffset(slotArray(constructorSchema c))m(W 1)));lia. }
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
  - unfold slotOffset;apply (name_reset_header_read graph m f c (W 1) Stores Selected).
    rewrite one_unsigned;lia.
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
  rewrite Inside. unfold tierEq. cbn [tierA arr hi]. rewrite Nat.eqb_refl. reflexivity.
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
  - apply Z.leb_gt in Wrap;change(U(readWord m(tier0 1)(W 62))<4611686018427387904)in Wrap.
    apply(name_ordinary_raised_base_free graph m c j Stores Selected);assumption.
Qed.
Theorem name_reset_scratch_layout graph m f c :
  NameStores graph m -> ResetNameConstructor c ->
  TierLayout(constructorSchema c)(scratchResetMemory m f)(W 1).
Proof.
  intros Stores Selected.
  pose proof(name_store_scratch_layout graph m c Stores Selected)as Layout.
  destruct(name_reset_slot_header graph m f c Stores Selected)as[Count Offset].
  unfold TierLayout;rewrite Count,Offset, (proj1(scratch_reset_frame m f)).
  exact Layout.
Qed.
Theorem name_reset_success_logical_slots_empty p fuel s values final graph c :
  NameStores graph(heap s) -> ResetNameConstructor c ->
  lookup p "scratch_reset"=Some exactScratchReset ->
  invoke p(exec p fuel)"scratch_reset"[W 0]s=Ok(values,final) ->
  forall j,U j<U(slotCount(slotArray(constructorSchema c))(heap final)(W 1)) ->
  slotValue(constructorSchema c)(heap final)(W 1)j=W 0.
Proof.
  intros Stores Selected Code Run.
  destruct(scratch_reset_success p fuel s values final(W 0)Code Run)as[Values[Final Ctl]].
  subst final;cbn[setHeap heap].
  apply(name_reset_logical_slots_empty graph(heap s)(W 0)c Stores Selected Ctl).
Qed.
End AguaLArenaScratchResetLogicalSlots.
Print Assumptions AguaLArenaScratchResetLogicalSlots.name_reset_logical_slots_empty.
Print Assumptions AguaLArenaScratchResetLogicalSlots.name_reset_success_logical_slots_empty.
