(** No-wrap address, capacity and separation facts from the actual TierLayout. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSlots AguaLArenaRelation.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSlots AguaLArenaRelation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaSlotGeometry.
Lemma two_unsigned : U (W 2)=2.
Proof. reflexivity. Qed.
Local Opaque U W add mul.
Theorem slot_start_value s m t : TierLayout s m t ->
  U (slotStart (slotArray s) m t)=U (slotOffset (slotArray s) m t)+2.
Proof.
  intros [Size [Minimum [Multiple [Room Offset]]]].
  pose proof (U_range (slotOffset (slotArray s) m t)).
  unfold slotStart; rewrite add_unsigned,two_unsigned,Z.mod_small;
    [reflexivity|unfold wordModulus; lia].
Qed.
Theorem slot_address_value s m t j : TierLayout s m t -> U j<U (slotCount (slotArray s) m t) ->
  U (slotAddress (slotArray s) m t j)=U (slotOffset (slotArray s) m t)+2+2*U j.
Proof.
  intros Layout Index; pose proof Layout as [Size [Minimum [Multiple [Room Offset]]]].
  pose proof (U_range j); pose proof (U_range (slotOffset (slotArray s) m t)).
  assert (Mul:U (mul j (W 2))=U j*2).
  { rewrite mul_unsigned,two_unsigned,Z.mod_small; [reflexivity|unfold wordModulus; lia]. }
  unfold slotAddress; rewrite add_unsigned,slot_start_value by exact Layout.
  rewrite Mul,Z.mod_small; [lia|unfold wordModulus; lia].
Qed.
Theorem slot_key_address_value s m t j : TierLayout s m t -> U j<U (slotCount (slotArray s) m t) ->
  U (add (slotAddress (slotArray s) m t j) (W 1))=U (slotOffset (slotArray s) m t)+3+2*U j.
Proof.
  intros Layout Index; pose proof Layout as [Size [Minimum [Multiple [Room Offset]]]].
  pose proof (U_range j); pose proof (U_range (slotOffset (slotArray s) m t)).
  rewrite add_unsigned,one_unsigned,slot_address_value by assumption.
  rewrite Z.mod_small; [lia|unfold wordModulus; lia].
Qed.
Theorem slot_addresses_inside s m t j : TierLayout s m t -> U j<U (slotCount (slotArray s) m t) ->
  bound (slotAddress (slotArray s) m t j) (words m (tierA (slotArray s) t))=true /\
  bound (add (slotAddress (slotArray s) m t j) (W 1)) (words m (tierA (slotArray s) t))=true.
Proof.
  intros Layout Index; pose proof Layout as [Size [Minimum [Multiple [Room Offset]]]].
  unfold bound; rewrite slot_address_value,slot_key_address_value by assumption.
  split; apply Z.ltb_lt; lia.
Qed.
Theorem slot_addresses_not_metadata s m t j x : TierLayout s m t ->
  U j<U (slotCount (slotArray s) m t) -> U x<2 ->
  slotAddress (slotArray s) m t j<>x /\ add (slotAddress (slotArray s) m t j) (W 1)<>x.
Proof.
  intros Layout Index Meta; pose proof (U_range j); pose proof (U_range (slotOffset (slotArray s) m t)).
  split; intro Same; apply (f_equal U) in Same;
    [rewrite slot_address_value in Same|rewrite slot_key_address_value in Same]; try assumption; lia.
Qed.
Theorem slot_address_injective s m t j k : TierLayout s m t ->
  U j<U (slotCount (slotArray s) m t) -> U k<U (slotCount (slotArray s) m t) ->
  slotAddress (slotArray s) m t j=slotAddress (slotArray s) m t k -> j=k.
Proof.
  intros Layout J K Same; apply (f_equal U) in Same; rewrite !slot_address_value in Same by assumption.
  apply U_injective; lia.
Qed.
Theorem slot_key_not_value s m t j k : TierLayout s m t ->
  U j<U (slotCount (slotArray s) m t) -> U k<U (slotCount (slotArray s) m t) ->
  add (slotAddress (slotArray s) m t j) (W 1)<>slotAddress (slotArray s) m t k.
Proof.
  intros Layout J K Same; apply (f_equal U) in Same.
  rewrite slot_key_address_value,slot_address_value in Same by assumption; lia.
Qed.
Theorem slot_key_address_injective s m t j k : TierLayout s m t ->
  U j<U (slotCount (slotArray s) m t) -> U k<U (slotCount (slotArray s) m t) ->
  add (slotAddress (slotArray s) m t j) (W 1)=add (slotAddress (slotArray s) m t k) (W 1) -> j=k.
Proof.
  intros Layout J K Same; apply (f_equal U) in Same; rewrite !slot_key_address_value in Same by assumption.
  apply U_injective; lia.
Qed.
Print Assumptions slot_key_not_value.
End AguaLArenaSlotGeometry.
