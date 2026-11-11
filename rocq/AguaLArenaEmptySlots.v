(** Connect the concrete presize slot/header invariant to the full arena
    layout and empty open-addressing slot relation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLConsPresize AguaLPresizeWords AguaLPresizeLayout
  AguaLPresizeEmpty AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots AguaLArenaRelation.
Import ListNotations X64Words AguaL AguaLConsPresize AguaLPresizeWords AguaLPresizeLayout
  AguaLPresizeEmpty AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots AguaLArenaRelation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaEmptySlots.
Lemma empty_cons_count m a : slotCount a m (W 0)=consSlotCount m a.
Proof. reflexivity. Qed.
Lemma empty_cons_offset m a : EmptyConsMemory m a -> slotOffset a m (W 0)=W 0.
Proof. intros [Layout Zero]; unfold slotOffset,readWord; change (getD (W 0) (words m (tier0 a)) 1=W 0); apply Zero; lia. Qed.
Lemma two_unsigned : U (W 2)=2.
Proof. reflexivity. Qed.
Local Opaque U W add mul.
Theorem empty_cons_slot_address m a j : EmptyConsMemory m a ->
  Z.of_nat (List.length (words m (tier0 a)))<2305843009213693952 ->
  U j<U (slotCount a m (W 0)) -> U (slotAddress a m (W 0) j)=2+2*U j.
Proof.
  intros [Layout Zero] Fit Index; unfold ConsHeaderLayout in Layout; rewrite empty_cons_count in Index.
  destruct Layout as [Min [Aligned Room]]; pose proof (U_range j) as J.
  assert (Offset:slotOffset a m (W 0)=W 0) by (apply empty_cons_offset; split; [unfold ConsHeaderLayout; auto|exact Zero]).
  assert (Start:slotStart a m (W 0)=W 2).
  { unfold slotStart; rewrite Offset; apply U_injective; rewrite add_unsigned,zero_unsigned,two_unsigned; reflexivity. }
  assert (Product:U (mul j (W 2))=2*U j).
  { rewrite mul_unsigned,two_unsigned,Z.mod_small by (unfold wordModulus; lia); lia. }
  unfold slotAddress; rewrite Start,add_unsigned,two_unsigned,Product,Z.mod_small by (unfold wordModulus; lia); reflexivity.
Qed.
Theorem empty_cons_slot_value s m j : EmptyConsMemory m (slotArray s) ->
  Z.of_nat (List.length (words m (tier0 (slotArray s))))<2305843009213693952 ->
  U j<U (slotCount (slotArray s) m (W 0)) -> slotValue s m (W 0) j=W 0.
Proof.
  intros Empty Fit Index; pose proof (empty_cons_slot_address m (slotArray s) j Empty Fit Index) as Address.
  unfold slotValue,readWord; rewrite presize_tier_zero.
  rewrite (proj2 Empty) by (pose proof (U_range j); lia); apply slot_decode_zero.
Qed.
Theorem empty_cons_tier_layout s m : EmptyConsMemory m (slotArray s) ->
  Z.of_nat (List.length (words m (tier0 (slotArray s))))<2305843009213693952 ->
  TierLayout s m (W 0).
Proof.
  intros Empty Fit; pose proof (proj1 Empty) as Layout; unfold ConsHeaderLayout in Layout.
  unfold TierLayout; rewrite presize_tier_zero,empty_cons_count,empty_cons_offset by exact Empty.
  rewrite zero_unsigned; split; [exact Fit|].
  destruct Layout as [Min [Aligned Room]]; split; [exact Min|split; [exact Aligned|split; [lia|reflexivity]]].
Qed.
Theorem zero_tier_layout s m t :
  (forall i,readWord m (tierA (slotArray s) t) i=W 0) ->
  18<=Z.of_nat (List.length (words m (tierA (slotArray s) t))) ->
  Z.of_nat (List.length (words m (tierA (slotArray s) t)))<2305843009213693952 -> TierLayout s m t.
Proof.
  intros Zero Min Max; unfold TierLayout,slotCount,slotOffset; rewrite !Zero.
  assert (Count:add (W 0) (W 8)=W 8) by (apply U_injective; rewrite add_unsigned,zero_unsigned,presize_eight_unsigned; reflexivity).
  rewrite Count,presize_eight_unsigned,zero_unsigned; repeat split; try reflexivity; lia.
Qed.
Theorem zero_tier_slots s m t : (forall i,readWord m (tierA (slotArray s) t) i=W 0) ->
  forall j,slotValue s m t j=W 0.
Proof. intros Zero j; unfold slotValue; rewrite Zero; apply slot_decode_zero. Qed.
Print Assumptions empty_cons_tier_layout.
Print Assumptions empty_cons_slot_value.
End AguaLArenaEmptySlots.
