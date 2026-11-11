(** The generation-tagged appended slot decodes to the new node index plus one. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSlots AguaLArenaSchemaArrays.
Import X64Words AguaL AguaLArenaMemory AguaLArenaSlots AguaLArenaSchemaArrays.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNewSlot.
Local Opaque U W add mul sub.
Theorem slot_base_bound m t : U t<2 -> U (readWord m (tier0 1) (W 62))<4611686022722355200 ->
  U (slotBase m t)<4611686022722355200.
Proof.
  intros T Base; unfold slotBase; destruct (tier_small_cases t T) as [-> | ->];
    rewrite mul_unsigned; [rewrite zero_unsigned,Z.mul_0_r|rewrite one_unsigned,Z.mul_1_r];
    rewrite Z.mod_small; try assumption; pose proof (U_range (readWord m (tier0 1) (W 62)));
    unfold wordModulus; lia.
Qed.
Theorem decode_new_slot m t c : U t<2 ->
  U (readWord m (tier0 1) (W 62))<4611686022722355200 -> U c<1073741824 ->
  slotDecode (add (add (slotBase m t) c) (W 1)) (slotBase m t)=add c (W 1).
Proof.
  intros T Base C; pose proof (slot_base_bound m t T Base) as B.
  pose proof (U_range (slotBase m t)); pose proof (U_range c).
  assert (Total:U (add (add (slotBase m t) c) (W 1))=U (slotBase m t)+U c+1).
  { rewrite !add_unsigned,one_unsigned; repeat rewrite Z.mod_small; unfold wordModulus; lia. }
  unfold slotDecode; rewrite Total,(proj2 (Z.leb_gt (U (slotBase m t)+U c+1) (U (slotBase m t))) ltac:(lia)).
  apply U_injective; rewrite sub_unsigned,Total,add_unsigned,one_unsigned.
  f_equal; lia.
Qed.
Print Assumptions decode_new_slot.
End AguaLArenaNewSlot.
