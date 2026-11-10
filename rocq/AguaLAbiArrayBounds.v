(** Nonwrapping endpoints and separation of arrays from the compiler's
    table and stack in the actual ABI partition. *)
From Stdlib Require Import Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLTable AguaLPhysicalLayout AguaLAbiLayout AguaLAbiGeometry
  AguaLAbiRelative AguaLAbiArraySlots AguaLAbiSeparation.
Import X64Words AguaLTable AguaLPhysicalLayout AguaLAbiLayout AguaLAbiGeometry AguaLAbiRelative AguaLAbiArraySlots AguaLAbiSeparation.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLAbiArrayBounds.
Local Opaque Nat.pow abiSlot abiStack abiWords.
Theorem abi_stack_within_slot : abiStack<abiSlot.
Proof. pose proof abi_stack_value; pose proof abi_slot_value; lia. Qed.
Theorem abi_word_endpoint t base input inputLength pins pinLength p : abiTabOk t=true -> 2<=p -> p<nb t+nw t ->
  arrayAddress (abiLayout t base input inputLength pins pinLength) p+
    8*arraySize (abiLayout t base input inputLength pins pinLength) p<=base+abiNeed t.
Proof.
  intros Check Lower Upper; rewrite abi_layout_word_address,abi_layout_word_size by exact Lower.
  destruct (@abi_table_checked t Check) as [NB [Table _]]; pose proof (@abi_slots_at_least_two t Check) as Slots.
  unfold abiOff,abiSz; destruct (tbl64 t (wAt t p)) as [c|] eqn:Relative.
  - destruct (@checked_relative t (wAt t p) c Check Relative) as [_ [End _]].
    pose proof abi_table_half_slot; unfold abiNeed; nia.
  - rewrite slot_index by exact NB; rewrite abi_slot_words.
    pose proof (@ordinary_position_slot t p Check Upper Relative); unfold abiNeed; nia.
Qed.
Theorem abi_array_endpoint t base regionLength input inputLength pins pinLength p : abiTabOk t=true ->
  AbiGeom t base regionLength input inputLength pins pinLength -> p<nb t+nw t ->
  (Z.of_nat (arrayAddress (abiLayout t base input inputLength pins pinLength) p+
    width t p*arraySize (abiLayout t base input inputLength pins pinLength) p)<wordModulus)%Z.
Proof.
  intros Check Geometry Upper; destruct (@abi_table_checked t Check) as [NB _].
  destruct p as [|[|p]].
  - destruct Geometry as [_ _ End _ _ _ _]; cbn [abiLayout arrayAddress arraySize]; unfold width; rewrite NB.
    change (Z.of_nat (input+1*inputLength)<wordModulus)%Z; rewrite Nat.mul_1_l; exact End.
  - destruct Geometry as [_ _ _ End _ _ _]; cbn [abiLayout arrayAddress arraySize]; unfold width; rewrite NB.
    change (Z.of_nat (pins+1*pinLength)<wordModulus)%Z; rewrite Nat.mul_1_l; exact End.
  - rewrite word_width by lia.
    pose proof (@abi_word_endpoint t base input inputLength pins pinLength (Datatypes.S (Datatypes.S p)) Check ltac:(lia) Upper).
    destruct Geometry; lia.
Qed.
Theorem abi_table_size t base input inputLength pins pinLength :
  tableEnd (abiLayout t base input inputLength pins pinLength)+32=base+tableSaveEnd t.
Proof.
  unfold tableEnd,globalStart,resultStart,descriptorEnd,tableSaveEnd,abiLayout;
  cbn [tableAddress layoutTable entryArguments]; lia.
Qed.
Theorem abi_stack_array_disjoint t base regionLength input inputLength pins pinLength x : abiTabOk t=true ->
  AbiGeom t base regionLength input inputLength pins pinLength ->
  InStack (abiLayout t base input inputLength pins pinLength) x ->
  ~InArrays (abiLayout t base input inputLength pins pinLength) x.
Proof.
  intros Check Geometry Stack [p [Upper At]].
  cbn [abiLayout layoutTable] in Upper; unfold InStack in Stack; cbn [abiLayout stackLow stackHigh] in Stack.
  pose proof abi_stack_within_slot; pose proof (@abi_slots_at_least_two t Check) as Slots.
  assert (Region:base<=x<base+regionLength) by (destruct Geometry; unfold abiNeed in *; nia).
  destruct (@abi_array_locations t base input inputLength pins pinLength p x Check Upper At)
    as [[Zero Input]|[[One Pins]|[Lower Word]]].
  - destruct Geometry as [_ _ _ _ Separate _ _]; specialize (Separate x Input); lia.
  - destruct Geometry as [_ _ _ _ _ Separate _]; specialize (Separate x Pins); lia.
  - destruct (@abi_word_locations t base input inputLength pins pinLength p x Check Lower Upper Word)
      as [[None [Index Slot]]|[c [Relative Fragment]]].
    + pose proof (@slot_above base p x 2 Slot Lower); lia.
    + unfold InTbl in Fragment; pose proof abi_table_half_slot; lia.
Qed.
Theorem abi_table_array_disjoint t base regionLength input inputLength pins pinLength x : abiTabOk t=true ->
  AbiGeom t base regionLength input inputLength pins pinLength ->
  InTable (abiLayout t base input inputLength pins pinLength) x ->
  ~InArrays (abiLayout t base input inputLength pins pinLength) x.
Proof.
  intros Check Geometry Table [p [Upper At]].
  cbn [abiLayout layoutTable] in Upper; unfold InTable in Table; cbn [abiLayout tableAddress] in Table.
  pose proof (@abi_table_size t base input inputLength pins pinLength) as End.
  destruct (@abi_table_checked t Check) as [NB [Size _]]; pose proof abi_table_half_slot.
  pose proof (@abi_slots_at_least_two t Check) as Slots.
  assert (Region:base<=x<base+regionLength) by (destruct Geometry; unfold abiNeed in *; nia).
  destruct (@abi_array_locations t base input inputLength pins pinLength p x Check Upper At)
    as [[Zero Input]|[[One Pins]|[Lower Word]]].
  - destruct Geometry as [_ _ _ _ Separate _ _]; specialize (Separate x Input); lia.
  - destruct Geometry as [_ _ _ _ _ Separate _]; specialize (Separate x Pins); lia.
  - pose proof (@abi_word_region t base input inputLength pins pinLength p x Check Lower Upper Word); lia.
Qed.
Print Assumptions abi_array_endpoint.
Print Assumptions abi_table_array_disjoint.
End AguaLAbiArrayBounds.
