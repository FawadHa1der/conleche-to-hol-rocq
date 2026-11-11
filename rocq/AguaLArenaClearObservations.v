(** Exact old-slot, header and new-upper-half observations of clearing. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStackFrames AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaRelation AguaLArenaSlotGeometry AguaLArenaGrowZeroEffect
  AguaLArenaGrowClearModel AguaLArenaGrowComplete AguaLArenaGrowUpModel AguaLArenaGrowSweepModel
  AguaLArenaGrowthGeometry AguaLArenaClearGeometry AguaLArenaClearEffect.
Import X64Words AguaL AguaLStackFrames AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots AguaLArenaSchemaArrays
  AguaLArenaRelation AguaLArenaSlotGeometry AguaLArenaGrowZeroEffect AguaLArenaGrowClearModel AguaLArenaGrowComplete
  AguaLArenaGrowUpModel AguaLArenaGrowSweepModel AguaLArenaGrowthGeometry AguaLArenaClearGeometry AguaLArenaClearEffect.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaClearObservations.
Local Opaque U W add mul sub.
Theorem clear_memory_before schema m tier a q : TierLayout schema m tier -> growRoom (slotArray schema) tier m ->
  U q<U (slotOffset (slotArray schema) m tier)+2+2*U (slotCount (slotArray schema) m tier) ->
  readWord (clearMemory (slotArray schema) tier m) a q=
    readWord (set64 m (tierA (slotArray schema) tier) (W 0)
      (sub (mul (slotCount (slotArray schema) m tier) (W 2)) (W 8))) a q.
Proof.
  intros Layout Room Before; pose proof (clear_memory_effect schema m tier Layout Room) as Effect.
  rewrite (zero_range_words _ _ _ _ _ Effect a q); unfold inRange.
  rewrite (proj2 (Z.leb_gt _ _) Before); destruct (tierEq a (tierA (slotArray schema) tier)); reflexivity.
Qed.
Theorem clear_memory_headers schema m tier : TierLayout schema m tier -> growRoom (slotArray schema) tier m ->
  slotCount (slotArray schema) (clearMemory (slotArray schema) tier m) tier=mul (slotCount (slotArray schema) m tier) (W 2) /\
  slotOffset (slotArray schema) (clearMemory (slotArray schema) tier m) tier=slotOffset (slotArray schema) m tier.
Proof.
  intros Layout Room; pose proof Layout as [Len [Positive [Multiple [Capacity Persistent]]]].
  pose proof (U_range (slotOffset (slotArray schema) m tier)) as Off.
  assert (Zero:bound (W 0) (words m (tierA (slotArray schema) tier))=true).
  { unfold bound; rewrite zero_unsigned; apply Z.ltb_lt; lia. }
  split.
  - unfold slotCount at 1; rewrite (clear_memory_before schema m tier _ _ Layout Room) by (rewrite zero_unsigned; lia).
    rewrite read_word_set64,tier_eq_refl,eqb_refl,Zero; cbn [andb]; apply sub_add_restore.
  - unfold slotOffset at 1; rewrite (clear_memory_before schema m tier _ _ Layout Room) by (rewrite one_unsigned; lia).
    apply read_word_set64_index; intro Same; apply (f_equal U) in Same; rewrite zero_unsigned,one_unsigned in Same; discriminate.
Qed.
Theorem clear_old_slots schema m tier j : TierLayout schema m tier -> growRoom (slotArray schema) tier m ->
  U j<U (slotCount (slotArray schema) m tier) ->
  upRead (clearMemory (slotArray schema) tier m) (tierA (slotArray schema) tier) (slotStart (slotArray schema) m tier) j=
    upRead m (tierA (slotArray schema) tier) (slotStart (slotArray schema) m tier) j /\
  sweepKey (tierA (slotArray schema) tier) (slotStart (slotArray schema) m tier) j (clearMemory (slotArray schema) tier m)=
    sweepKey (tierA (slotArray schema) tier) (slotStart (slotArray schema) m tier) j m.
Proof.
  intros Layout Room J; unfold upRead,sweepKey; fold (slotAddress (slotArray schema) m tier j).
  split; rewrite (clear_memory_before schema m tier _ _ Layout Room).
  - apply read_word_set64_index; intro Same; apply (f_equal U) in Same.
    rewrite slot_address_value,zero_unsigned in Same by assumption; pose proof (U_range j);
    pose proof (U_range (slotOffset (slotArray schema) m tier)); lia.
  - rewrite slot_address_value by assumption; lia.
  - apply read_word_set64_index; intro Same; apply (f_equal U) in Same.
    rewrite slot_key_address_value,zero_unsigned in Same by assumption; pose proof (U_range j);
    pose proof (U_range (slotOffset (slotArray schema) m tier)); lia.
  - rewrite slot_key_address_value by assumption; lia.
Qed.
Theorem clear_upper_slots schema m tier j : TierLayout schema m tier -> growRoom (slotArray schema) tier m ->
  U (slotCount (slotArray schema) m tier)<=U j -> U j<U (mul (slotCount (slotArray schema) m tier) (W 2)) ->
  upRead (clearMemory (slotArray schema) tier m) (tierA (slotArray schema) tier) (slotStart (slotArray schema) m tier) j=W 0.
Proof.
  intros Layout Room Low High.
  pose proof (cleared_raw_layout schema m tier Layout Room) as Raw.
  pose proof (proj1 (raw_addresses_value _ _ _ _ j Raw High)) as Address.
  rewrite (slot_start_value schema m tier Layout) in Address.
  pose proof (clear_memory_effect schema m tier Layout Room) as Effect.
  destruct (clear_numeric_room schema m tier Layout Room) as [Double Capacity]; rewrite Double in High.
  unfold upRead; fold (rawAddress (slotStart (slotArray schema) m tier) j).
  rewrite (zero_range_words _ _ _ _ _ Effect),tier_eq_refl; unfold inRange; rewrite Address.
  rewrite (proj2 (Z.leb_le _ _)) by lia; rewrite (proj2 (Z.ltb_lt _ _)) by lia; reflexivity.
Qed.
Print Assumptions clear_upper_slots.
End AguaLArenaClearObservations.
