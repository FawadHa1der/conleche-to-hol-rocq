(** Slot and key address equality tests are precisely slot-index equality. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSlots
  AguaLArenaRelation AguaLArenaSlotGeometry.
Import X64Words AguaL AguaLArenaSchema AguaLArenaSlots AguaLArenaRelation AguaLArenaSlotGeometry.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaSlotEquality.
Local Opaque U W add mul eqb.
Theorem slot_address_eqb s m t j k : TierLayout s m t ->
  U j<U (slotCount (slotArray s) m t) -> U k<U (slotCount (slotArray s) m t) ->
  eqb (slotAddress (slotArray s) m t j) (slotAddress (slotArray s) m t k)=eqb j k.
Proof.
  intros Layout J K; destruct (eqb j k) eqn:Eq.
  - apply eqb_spec in Eq; subst k; apply X64Words.eqb_refl.
  - apply eqb_false in Eq; apply eqb_false; intro Same; apply Eq.
    apply slot_address_injective with (s:=s) (m:=m) (t:=t); assumption.
Qed.
Theorem slot_key_address_eqb s m t j k : TierLayout s m t ->
  U j<U (slotCount (slotArray s) m t) -> U k<U (slotCount (slotArray s) m t) ->
  eqb (add (slotAddress (slotArray s) m t j) (W 1))
    (add (slotAddress (slotArray s) m t k) (W 1))=eqb j k.
Proof.
  intros Layout J K; destruct (eqb j k) eqn:Eq.
  - apply eqb_spec in Eq; subst k; apply X64Words.eqb_refl.
  - apply eqb_false in Eq; apply eqb_false; intro Same; apply Eq.
    apply slot_key_address_injective with (s:=s) (m:=m) (t:=t); assumption.
Qed.
Print Assumptions slot_key_address_eqb.
End AguaLArenaSlotEquality.
