(** All logical input obligations of sweep/reinsertion are supplied by
    the incoming SlotsOK relation and the actual header/zeroing operation. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSlots AguaLArenaRelation
  AguaLArenaGrowUpModel AguaLArenaGrowSweepModel AguaLArenaGrowthValues AguaLArenaGrowthFinished
  AguaLArenaSweepStepInvariant AguaLArenaGrowClearModel AguaLArenaGrowComplete
  AguaLArenaClearObservations AguaLArenaGrowthIncoming.
Import X64Words AguaL AguaLArenaSchema AguaLArenaSlots AguaLArenaRelation AguaLArenaGrowUpModel
  AguaLArenaGrowSweepModel AguaLArenaGrowthValues AguaLArenaGrowthFinished AguaLArenaSweepStepInvariant
  AguaLArenaGrowClearModel AguaLArenaGrowComplete AguaLArenaClearObservations AguaLArenaGrowthIncoming.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaClearIncoming.
Local Opaque U W add mul sub.
Theorem original_slots_raw schema hash KP m tier c count : U c=Z.of_nat count -> SlotsOK schema hash KP m tier count ->
  RawSlotsOK (tierA (slotArray schema) tier) (slotStart (slotArray schema) m tier)
    (slotCount (slotArray schema) m tier) (slotBase m tier) c (KP m tier) (hash m tier) m.
Proof.
  intros Count [Counts [Keys Found]]; unfold RawSlotsOK; split.
  - intros j J; rewrite Count; exact (Counts j J).
  - split; [intros j J NZ; exact (Keys j J NZ)|].
    intros x X; rewrite Count in X; exact (Found x X).
Qed.
Theorem cleared_old_slots schema hash KP m tier c count : TierLayout schema m tier -> growRoom (slotArray schema) tier m ->
  U c=Z.of_nat count -> U (slotBase m tier)+U c+1<halfModulus -> SlotsOK schema hash KP m tier count ->
  OldSlots (tierA (slotArray schema) tier) (slotStart (slotArray schema) m tier)
    (slotCount (slotArray schema) m tier) (slotBase m tier) c (KP m tier) (clearMemory (slotArray schema) tier m).
Proof.
  intros Layout Room Count Bound Slots j J.
  destruct (clear_old_slots schema m tier j Layout Room J) as [Value Key].
  unfold OldSlots; rewrite Value,Key.
  apply (raw_slots_old _ _ _ _ _ _ _ _ Bound (original_slots_raw schema hash KP m tier c count Count Slots) j J).
Qed.
Theorem cleared_nodes schema hash KP m tier c count : TierLayout schema m tier -> growRoom (slotArray schema) tier m ->
  U c=Z.of_nat count -> U (slotBase m tier)+U c+1<halfModulus -> SlotsOK schema hash KP m tier count ->
  forall x,U x<U c -> exists j,U j<U (slotCount (slotArray schema) m tier) /\
    upRead (clearMemory (slotArray schema) tier m) (tierA (slotArray schema) tier) (slotStart (slotArray schema) m tier) j=
      nodeWord (slotBase m tier) x.
Proof.
  intros Layout Room Count Bound Slots x X.
  assert (Positive:0<U (slotCount (slotArray schema) m tier)) by (destruct Layout as [_ [Positive _]]; lia).
  destruct (raw_slots_nodes _ _ _ _ _ _ _ _ Bound Positive
    (original_slots_raw schema hash KP m tier c count Count Slots) x X) as [j [J At]].
  exists j; split; [exact J|].
  rewrite (proj1 (clear_old_slots schema m tier j Layout Room J)); exact At.
Qed.
Print Assumptions cleared_nodes.
End AguaLArenaClearIncoming.
