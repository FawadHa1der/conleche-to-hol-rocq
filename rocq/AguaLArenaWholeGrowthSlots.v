(** Whole successful growth preserves the original logical slot contents
    and lookup paths; every intermediate sweep assumption is discharged. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots AguaLArenaRelation
  AguaLArenaGrowUpModel AguaLArenaGrowthValues AguaLArenaGrowthFinished AguaLArenaGrowthFrame
  AguaLArenaWholeGrowthFrame AguaLArenaReinsertHashPath AguaLArenaGrowClearModel AguaLArenaGrowTail
  AguaLArenaGrowComplete AguaLArenaGrowOriginalModel AguaLArenaAfterClearInvariant
  AguaLArenaClearGeometry AguaLArenaClearObservations AguaLArenaClearIncoming.
Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots AguaLArenaRelation AguaLArenaGrowUpModel
  AguaLArenaGrowthValues AguaLArenaGrowthFinished AguaLArenaGrowthFrame AguaLArenaWholeGrowthFrame AguaLArenaReinsertHashPath
  AguaLArenaGrowClearModel AguaLArenaGrowTail AguaLArenaGrowComplete AguaLArenaGrowOriginalModel AguaLArenaAfterClearInvariant
  AguaLArenaClearGeometry AguaLArenaClearObservations AguaLArenaClearIncoming.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaWholeGrowthSlots.
Local Opaque U W add mul sub.
Theorem whole_growth_raw_slots schema kind hash KP m tier c count mf :
  TierLayout schema m tier -> U c=Z.of_nat count -> U (slotBase m tier)+U c+1<halfModulus ->
  SlotsOK schema hash KP m tier count -> GrowthHashOK kind c (KP m tier) (hash m tier) ->
  growModel (slotArray schema) kind tier m=Some mf ->
  RawSlotsOK (tierA (slotArray schema) tier) (slotStart (slotArray schema) m tier)
    (mul (slotCount (slotArray schema) m tier) (W 2)) (slotBase m tier) c (KP m tier) (hash m tier) mf /\
  GrowthFrame (tierA (slotArray schema) tier) m mf /\
  slotCount (slotArray schema) mf tier=mul (slotCount (slotArray schema) m tier) (W 2) /\
  slotOffset (slotArray schema) mf tier=slotOffset (slotArray schema) m tier /\ growRoom (slotArray schema) tier m.
Proof.
  intros Layout Count Bound Slots Hash Run; unfold growModel in Run.
  destruct (U (sub (len64 m (tierA (slotArray schema) tier)) (W 2))<?
    U (add (slotOffset (slotArray schema) m tier) (mul (mul (slotCount (slotArray schema) m tier) (W 2)) (W 2)))) eqn:Room;
    [discriminate|].
  apply Z.ltb_ge in Room; change (growRoom (slotArray schema) tier m) in Room.
  pose proof (cleared_raw_layout schema m tier Layout Room) as Raw.
  destruct (clear_numeric_room schema m tier Layout Room) as [Double Capacity].
  assert (Positive:8<=U (slotCount (slotArray schema) m tier)) by exact (proj1 (proj2 Layout)).
  assert (Upper:U (slotCount (slotArray schema) m tier)<=U (mul (slotCount (slotArray schema) m tier) (W 2))) by (rewrite Double; lia).
  assert (N:0<U (mul (slotCount (slotArray schema) m tier) (W 2))) by (rewrite Double; lia).
  pose proof (cleared_old_slots schema hash KP m tier c count Layout Room Count Bound Slots) as Old.
  pose proof (cleared_nodes schema hash KP m tier c count Layout Room Count Bound Slots) as Nodes.
  assert (Free:forall j,U (slotCount (slotArray schema) m tier)<=U j ->
    U j<U (mul (slotCount (slotArray schema) m tier) (W 2)) ->
    U (upRead (clearMemory (slotArray schema) tier m) (tierA (slotArray schema) tier) (slotStart (slotArray schema) m tier) j)<=U (slotBase m tier)).
  { intros j Low High; rewrite (clear_upper_slots schema m tier j Layout Room Low High),zero_unsigned; apply U_range. }
  destruct (after_clear_slots kind _ _ _ _ _ _ _ _ _ _ Raw Bound Upper N Old Hash Free Nodes Run)
    as [Final [Frame [H0 H1]]].
  split; [exact Final|]; split.
  - eapply growth_frame_trans; [apply clear_memory_frame|exact Frame].
  - destruct (clear_memory_headers schema m tier Layout Room) as [NewCount NewOffset].
    split; [unfold slotCount at 1; rewrite H0; exact NewCount|].
    split; [unfold slotOffset at 1; rewrite H1; exact NewOffset|exact Room].
Qed.
Print Assumptions whole_growth_raw_slots.
End AguaLArenaWholeGrowthSlots.
