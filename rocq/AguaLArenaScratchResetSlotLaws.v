(** Initial slot/layout consequences needed for the three physical name
    tables. No layout premise for any of the other sixteen reset blocks. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots AguaLArenaTable AguaLArenaRelation
  AguaLArenaGrowArithmetic AguaLArenaGrowZeroEffect AguaLArenaGrowZeroInterval
  AguaLArenaGrowZeroLoop AguaLArenaScratchResetCode AguaLArenaScratchResetMemory
  AguaLArenaNameStores AguaLArenaNullaryAppend AguaLArenaNameStringRelation
  AguaLArenaNameNumberRelation AguaLArenaFingerprintGrowth.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots AguaLArenaTable AguaLArenaRelation
  AguaLArenaGrowArithmetic AguaLArenaGrowZeroEffect AguaLArenaGrowZeroInterval
  AguaLArenaGrowZeroLoop AguaLArenaScratchResetCode AguaLArenaScratchResetMemory
  AguaLArenaNameStores AguaLArenaNullaryAppend AguaLArenaNameStringRelation
  AguaLArenaNameNumberRelation AguaLArenaFingerprintGrowth.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaScratchResetSlotLaws.
Definition ResetNameConstructor c := c=CAnon \/ c=CStr \/ c=CNum.
Lemma reset_epoch_step_unsigned : U scratchEpochStep=4294967296.
Proof. reflexivity. Qed.
Local Opaque U W add sub mul.
Theorem scratch_slot_raw_bound value base cap :
  0<=cap -> U(slotDecode value base)<=cap -> U value<=U base+cap.
Proof.
  intros Nonnegative Decoded;unfold slotDecode in Decoded.
  destruct(U value<=?U base)eqn:Below.
  - apply Z.leb_le in Below;lia.
  - apply Z.leb_gt in Below.
    rewrite sub_unsigned,Z.mod_small in Decoded;
      [lia|pose proof(U_range value);pose proof(U_range base);lia].
Qed.
Theorem scratch_slot_raise_free value base cap :
  U base<4611686018427387904 -> 0<=cap<=1073741824 ->
  U(slotDecode value base)<=cap ->
  slotDecode value(add base scratchEpochStep)=W 0.
Proof.
  intros Base Cap Decoded.
  pose proof(scratch_slot_raw_bound value base cap(proj1 Cap)Decoded)as Raw.
  assert(Raised:U(add base scratchEpochStep)=U base+4294967296).
  { rewrite add_unsigned,reset_epoch_step_unsigned,Z.mod_small;
      [reflexivity|pose proof(U_range base);unfold wordModulus;lia]. }
  unfold slotDecode;rewrite Raised.
  assert (Below : U value <= U base + 4294967296) by lia.
  rewrite(proj2(Z.leb_le _ _) Below);reflexivity.
Qed.
Lemma scratch_slot_base_one m : slotBase m(W 1)=readWord m(tier0 1)(W 62).
Proof.
  unfold slotBase;apply U_injective;rewrite mul_unsigned,one_unsigned,Z.mul_1_r.
  apply Z.mod_small;apply U_range.
Qed.
Theorem scratch_zero_memory_range sa n tier cursor m :
  U cursor+8*Z.of_nat n<wordModulus ->
  U cursor+8*Z.of_nat n<=Z.of_nat(List.length(words m(tierA sa tier))) ->
  ZeroRange(tierA sa tier)m(scratchZeroMemory sa n tier cursor m)
    (U cursor)(U cursor+8*Z.of_nat n).
Proof.
  intros Wrap Room.
  set(s:=State m(fun j=>if Nat.eqb j 0 then tier else if Nat.eqb j 7 then cursor else W 0)).
  pose proof(zero_iterations_effect sa n s)as Effect.
  rewrite scratch_zero_iterations_heap in Effect.
  cbn[s heap locals]in Effect;apply Effect;assumption.
Qed.
Theorem scratch_vac_layout_range schema m : TierLayout schema m(W 1) ->
  ZeroRange(tierA(slotArray schema)(W 1))m(scratchVacMemory(slotArray schema)m)
    (U(slotOffset(slotArray schema)m(W 1))+2)
    (U(slotOffset(slotArray schema)m(W 1))+2+2*U(slotCount(slotArray schema)m(W 1))).
Proof.
  intros[Len[Positive[Multiple[Room Persistent]]]].
  destruct(grow_arithmetic(slotCount(slotArray schema)m(W 1))
    (slotOffset(slotArray schema)m(W 1))
    (Z.of_nat(List.length(words m(tierA(slotArray schema)(W 1)))))
    Len Positive Multiple Room)as[Double[Quad[Start[Extra[Unused[Cursor[Quarter Cover]]]]]]].
  assert(Count:Z.of_nat(Z.to_nat(U(evalBin BShr(slotCount(slotArray schema)m(W 1))(W 2))))=
    U(slotCount(slotArray schema)m(W 1))/4).
  { rewrite Z2Nat.id by apply(proj1(U_range _));exact Quarter. }
  unfold scratchVacMemory.
  pose proof(scratch_zero_memory_range(slotArray schema)
    (Z.to_nat(U(evalBin BShr(slotCount(slotArray schema)m(W 1))(W 2))))
    (W 1)(slotStart(slotArray schema)m(W 1))m)as Range.
  unfold slotStart in Range;rewrite Start,Count,Cover in Range.
  apply Range;[unfold wordModulus;lia|lia].
Qed.
Theorem name_store_scratch_layout graph m c : NameStores graph m -> ResetNameConstructor c ->
  TierLayout(constructorSchema c)m(W 1).
Proof.
  intros[Observed[Anon[Str Num]]]Selected.
  unfold NullaryStore,NameStringStore,NameNumberStore,FingerprintStore,StoreRelation in Anon,Str,Num.
  destruct Anon as[_[_[_[_[AP AS]]]]].
  destruct Str as[_[_[_[_[SP SS]]]]].
  destruct Num as[_[_[_[_[NP NS]]]]].
  destruct Selected as [ -> | [ -> | -> ] ];assumption.
Qed.
Lemma tier_slot_bound_capacity A D k schema eq R hash key m tier tb :
  TierRelation A D k schema eq R hash key m tier tb ->
  forall j,U j<U(slotCount(slotArray schema)m tier) ->
  U(slotValue schema m tier j)<=nodeCapacity schema.
Proof.
  intros[Count[Cap[Room[Records[Forward[Backward[Bound Other]]]]]]]j Index.
  specialize(Bound j Index);lia.
Qed.
Theorem name_store_scratch_slot_bound graph m c : NameStores graph m -> ResetNameConstructor c ->
  forall j,U j<U(slotCount(slotArray(constructorSchema c))m(W 1)) ->
  U(slotValue(constructorSchema c)m(W 1)j)<=67108864.
Proof.
  intros[Observed[Anon[Str Num]]]Selected.
  unfold NullaryStore,NameStringStore,NameNumberStore,FingerprintStore,StoreRelation in Anon,Str,Num.
  destruct Anon as[_[_[_[AS _]]]].
  destruct Str as[_[_[_[SS _]]]].
  destruct Num as[_[_[_[NS _]]]].
  destruct Selected as [ -> | [ -> | -> ] ];intros j Index;
    [exact(tier_slot_bound_capacity _ _ _ _ _ _ _ _ _ _ _ AS j Index)|
     exact(tier_slot_bound_capacity _ _ _ _ _ _ _ _ _ _ _ SS j Index)|
     exact(tier_slot_bound_capacity _ _ _ _ _ _ _ _ _ _ _ NS j Index)].
Qed.
Theorem name_ordinary_raised_base_free graph m c j :
  NameStores graph m -> ResetNameConstructor c ->
  U(readWord m(tier0 1)(W 62))<4611686018427387904 ->
  U j<U(slotCount(slotArray(constructorSchema c))m(W 1)) ->
  slotDecode
    (readWord m(tierA(slotArray(constructorSchema c))(W 1))
      (slotAddress(slotArray(constructorSchema c))m(W 1)j))
    (add(readWord m(tier0 1)(W 62))scratchEpochStep)=W 0.
Proof.
  intros Stores Selected Base Index.
  pose proof(name_store_scratch_slot_bound graph m c Stores Selected j Index)as Bound.
  unfold slotValue in Bound;rewrite scratch_slot_base_one in Bound.
  apply(scratch_slot_raise_free _ _ 67108864);[exact Base|lia|exact Bound].
Qed.
Theorem name_wrap_single_block_range graph m c :
  NameStores graph m -> ResetNameConstructor c ->
  ZeroRange(tierA(slotArray(constructorSchema c))(W 1))m
    (scratchVacMemory(slotArray(constructorSchema c))m)
    (U(slotOffset(slotArray(constructorSchema c))m(W 1))+2)
    (U(slotOffset(slotArray(constructorSchema c))m(W 1))+2+
      2*U(slotCount(slotArray(constructorSchema c))m(W 1))).
Proof.
  intros Stores Selected;apply scratch_vac_layout_range.
  exact(name_store_scratch_layout graph m c Stores Selected).
Qed.
End AguaLArenaScratchResetSlotLaws.
Print Assumptions AguaLArenaScratchResetSlotLaws.name_ordinary_raised_base_free.
Print Assumptions AguaLArenaScratchResetSlotLaws.name_wrap_single_block_range.
