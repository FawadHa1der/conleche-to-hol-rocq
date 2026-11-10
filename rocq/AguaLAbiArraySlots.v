(** Locate every ABI word array in its own slot or in the checked fragment
    after the table. Relative-array identity is retained in the classification
    so later separation proofs do not need to assume it. *)
From Stdlib Require Import Arith.PeanoNat ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import AguaL AguaLFunctionTrees AguaLTable AguaLTableFacts AguaLPhysicalLayout
  AguaLAbiLayout AguaLAbiGeometry AguaLAbiRelative.
Import AguaLFunctionTrees AguaLTable AguaLTableFacts AguaLPhysicalLayout AguaLAbiLayout AguaLAbiGeometry AguaLAbiRelative.
Open Scope nat_scope.
Set Implicit Arguments.
Module AguaLAbiArraySlots.
Definition InTbl t base x := base+tableSaveEnd t<=x<base+2^31.
Lemma abi_slot_words : 8*abiWords=abiSlot.
Proof. apply Nat2Z.inj; rewrite Nat2Z.inj_mul,abi_words_value,abi_slot_value; reflexivity. Qed.
Lemma abi_table_half_slot : 2^31<abiSlot.
Proof. unfold abiSlot; apply Nat.pow_lt_mono_r; lia. Qed.
Theorem relative_position_last t p c : abiTabOk t=true -> p<nb t+nw t ->
  tbl64 t (wAt t p)=Some c -> p=nb t+nw t-1.
Proof.
  intros Check Bound Relative; destruct (@checked_relative t (wAt t p) c Check Relative) as [_ [_ [_ Position]]].
  unfold pos64 in Position; rewrite (@table_find_wAt t p Bound) in Position; exact Position.
Qed.
Theorem ordinary_position_slot t p : abiTabOk t=true -> p<nb t+nw t -> tbl64 t (wAt t p)=None -> p<nslot t.
Proof.
  intros Check Bound NotRelative; destruct (@abi_table_checked t Check) as [NB [_ [_ _]]].
  unfold nslot; rewrite slot_index by exact NB; destruct (tbl t) as [[a c]|] eqn:Table; [|lia].
  assert (Relative:tbl64 t (AguaL.tier0 a)=Some c).
  { unfold tbl64; rewrite Table; cbn [AguaL.tier0 AguaL.hi AguaL.arr negb andb]; rewrite Nat.eqb_refl; reflexivity. }
  destruct (@checked_relative t (AguaL.tier0 a) c Check Relative) as [_ [_ [Domain Position]]].
  assert (Away:p<>nb t+nw t-1).
  { intro Equal; rewrite Equal,<-Position,(@table_wAt_pos64 t (AguaL.tier0 a) Domain),Relative in NotRelative; discriminate. }
  lia.
Qed.
Theorem table_fragment_slot t base x : InTbl t base x -> InSlot base 0 x.
Proof. unfold InTbl,InSlot; pose proof abi_table_half_slot; lia. Qed.
Theorem abi_word_locations t base input inputLength pins pinLength p x : abiTabOk t=true ->
  2<=p -> p<nb t+nw t -> InWordArray (abiLayout t base input inputLength pins pinLength) p x ->
  (tbl64 t (wAt t p)=None /\ p<nslot t /\ InSlot base p x) \/
  (exists c,tbl64 t (wAt t p)=Some c /\ InTbl t base x).
Proof.
  intros Check Lower Upper Location; destruct (@abi_table_checked t Check) as [NB [_ [_ _]]].
  unfold InWordArray in Location; rewrite abi_layout_word_address,abi_layout_word_size in Location by exact Lower.
  unfold abiOff,abiSz in Location; destruct (tbl64 t (wAt t p)) as [c|] eqn:Relative.
  - right; exists c; split; [reflexivity|].
    destruct (@checked_relative t (wAt t p) c Check Relative) as [Before [After _]].
    unfold InTbl; lia.
  - left; split; [reflexivity|split; [apply ordinary_position_slot; assumption|]].
    rewrite slot_index in Location by exact NB; rewrite abi_slot_words in Location; exact Location.
Qed.
Theorem abi_word_region t base input inputLength pins pinLength p x : abiTabOk t=true ->
  2<=p -> p<nb t+nw t -> InWordArray (abiLayout t base input inputLength pins pinLength) p x ->
  base+tableSaveEnd t<=x<base+abiNeed t.
Proof.
  intros Check Lower Upper Location.
  destruct (@abi_table_checked t Check) as [NB [Table _]]; pose proof (@abi_slots_at_least_two t Check) as Slots.
  destruct (@abi_word_locations t base input inputLength pins pinLength p x Check Lower Upper Location)
    as [[None [Index Slot]]|[c [Relative Fragment]]].
  - pose proof (@slot_below base p x (nslot t) Slot Index); pose proof (@slot_above base p x 2 Slot Lower).
    pose proof abi_table_half_slot; unfold abiNeed; lia.
  - pose proof (@table_fragment_slot t base x Fragment) as Slot.
    pose proof (@slot_below base 0 x (nslot t) Slot ltac:(lia)); unfold InTbl in Fragment; unfold abiNeed; lia.
Qed.
Print Assumptions abi_word_region.
End AguaLAbiArraySlots.
