(** Exact new/old slot values and keys after append, with no assumed frame. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots
  AguaLArenaRelation AguaLArenaAppend AguaLArenaAppendReads AguaLArenaAppendControl
  AguaLArenaAppendLayout AguaLArenaSlotGeometry AguaLArenaSlotEquality AguaLArenaNewSlot.
Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots AguaLArenaRelation
  AguaLArenaAppend AguaLArenaAppendReads AguaLArenaAppendControl AguaLArenaAppendLayout
  AguaLArenaSlotGeometry AguaLArenaSlotEquality AguaLArenaNewSlot.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaAppendSlots.
Local Opaque U W add mul sub eqb.
Theorem append_slot_value_same s m t vs j c q k : SchemaWF s -> U t<2 ->
  TierLayout s m t -> U j<U (slotCount (slotArray s) m t) -> U k<U (slotCount (slotArray s) m t) ->
  U (readWord m (tier0 1) (W 62))<4611686022722355200 -> U c<1073741824 ->
  slotValue s (appendRecord s m t vs j c q) t k=
    if eqb j k then add c (W 1) else slotValue s m t k.
Proof.
  intros WF T Layout J K Base C; unfold slotValue,slotAddress.
  rewrite append_slot_start,append_base by assumption.
  fold (slotAddress (slotArray s) m t k); rewrite append_slot_read by exact WF.
  rewrite (proj2 (eqb_false _ _) (slot_key_not_value s m t j k Layout J K)).
  cbn [andb]; rewrite (proj1 (slot_addresses_inside s m t j Layout J)),slot_address_eqb by assumption.
  rewrite andb_true_r; destruct (eqb j k); [apply decode_new_slot; assumption|reflexivity].
Qed.
Theorem append_slot_key_same s m t vs j c q k : SchemaWF s -> U t<2 ->
  TierLayout s m t -> U j<U (slotCount (slotArray s) m t) -> U k<U (slotCount (slotArray s) m t) ->
  slotKey s (appendRecord s m t vs j c q) t k=if eqb j k then q else slotKey s m t k.
Proof.
  intros WF T Layout J K; unfold slotKey,slotAddress; rewrite append_slot_start by assumption.
  fold (slotAddress (slotArray s) m t k); rewrite append_slot_read by exact WF.
  rewrite (proj2 (slot_addresses_inside s m t j Layout J)),slot_key_address_eqb by assumption.
  rewrite andb_true_r.
  assert (Separate:slotAddress (slotArray s) m t j<>add (slotAddress (slotArray s) m t k) (W 1)).
  { pose proof (slot_key_not_value s m t k j Layout K J); congruence. }
  rewrite (proj2 (eqb_false _ _) Separate); reflexivity.
Qed.
Theorem append_slot_value_other s m t u vs j c q k : SchemaWF s -> U t<2 -> U u<2 -> t<>u ->
  TierLayout s m t -> U j<U (slotCount (slotArray s) m t) ->
  slotValue s (appendRecord s m t vs j c q) u k=slotValue s m u k.
Proof.
  intros WF T V Different Layout J; unfold slotValue,slotAddress;
    rewrite append_slot_start,append_base by assumption.
  unfold readWord; rewrite append_slot_other by assumption; reflexivity.
Qed.
Theorem append_slot_key_other s m t u vs j c q k : SchemaWF s -> U t<2 -> U u<2 -> t<>u ->
  TierLayout s m t -> U j<U (slotCount (slotArray s) m t) ->
  slotKey s (appendRecord s m t vs j c q) u k=slotKey s m u k.
Proof.
  intros WF T V Different Layout J; unfold slotKey,slotAddress; rewrite append_slot_start by assumption.
  unfold readWord; rewrite append_slot_other by assumption; reflexivity.
Qed.
Print Assumptions append_slot_value_same.
End AguaLArenaAppendSlots.
