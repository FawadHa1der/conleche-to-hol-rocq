(** The actual successful growth room comparison derives the mathematical
    doubled-table layout directly from the incoming TierLayout. *)
From Stdlib Require Import ZArith.ZArith Lists.List micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSlots AguaLArenaRelation
  AguaLArenaSlotGeometry AguaLArenaGrowthFrame AguaLArenaGrowthGeometry AguaLArenaGrowArithmetic
  AguaLArenaGrowClearModel AguaLArenaGrowComplete AguaLArenaWholeGrowthFrame.
Import X64Words AguaL AguaLArenaSchema AguaLArenaSlots AguaLArenaRelation AguaLArenaSlotGeometry
  AguaLArenaGrowthFrame AguaLArenaGrowthGeometry AguaLArenaGrowArithmetic AguaLArenaGrowClearModel
  AguaLArenaGrowComplete AguaLArenaWholeGrowthFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaClearGeometry.
Local Opaque U W add mul sub.
Theorem clear_numeric_room schema m tier : TierLayout schema m tier -> growRoom (slotArray schema) tier m ->
  U (mul (slotCount (slotArray schema) m tier) (W 2))=2*U (slotCount (slotArray schema) m tier) /\
  U (slotOffset (slotArray schema) m tier)+2+4*U (slotCount (slotArray schema) m tier)<=
    Z.of_nat (List.length (words m (tierA (slotArray schema) tier))).
Proof.
  intros [Len [Positive [Multiple [OldRoom Persistent]]]] Room.
  destruct (grow_arithmetic (slotCount (slotArray schema) m tier) (slotOffset (slotArray schema) m tier)
    (Z.of_nat (List.length (words m (tierA (slotArray schema) tier)))) Len Positive Multiple OldRoom)
    as [Double [Quad [Start [End [Available Rest]]]]].
  unfold growRoom in Room; change (U (add (slotOffset (slotArray schema) m tier)
    (mul (mul (slotCount (slotArray schema) m tier) (W 2)) (W 2)))<=
    U (sub (W (Z.of_nat (List.length (words m (tierA (slotArray schema) tier))))) (W 2))) in Room.
  rewrite End,Available in Room; split; [exact Double|lia].
Qed.
Theorem cleared_raw_layout schema m tier : TierLayout schema m tier -> growRoom (slotArray schema) tier m ->
  RawLayout (tierA (slotArray schema) tier) (slotStart (slotArray schema) m tier)
    (mul (slotCount (slotArray schema) m tier) (W 2)) (clearMemory (slotArray schema) tier m).
Proof.
  intros Layout Room; destruct (clear_numeric_room schema m tier Layout Room) as [Double Capacity].
  unfold RawLayout; rewrite (slot_start_value schema m tier Layout),Double,
    (growth_sizes _ _ _ (clear_memory_frame (slotArray schema) tier m)).
  pose proof (U_range (slotOffset (slotArray schema) m tier)); destruct Layout as [Len Other]; repeat split; lia.
Qed.
Print Assumptions cleared_raw_layout.
End AguaLArenaClearGeometry.
