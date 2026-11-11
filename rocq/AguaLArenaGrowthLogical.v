(** Transport the slot and record relations through the already proved
    physical growth frame using the existing read-based instance contracts. *)
From Stdlib Require Import ZArith.ZArith Lists.List micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSlots
  AguaLArenaTable AguaLArenaRelation AguaLArenaNewSlot AguaLArenaAppendContracts AguaLArenaGrowthFrame AguaLArenaGrowthPhysical.
Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSlots AguaLArenaTable AguaLArenaRelation
  AguaLArenaNewSlot AguaLArenaAppendContracts AguaLArenaGrowthFrame AguaLArenaGrowthPhysical.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowthLogical.
Local Opaque U W add mul sub.
Theorem growth_generation_bound schema m tier c n : U tier<2 ->
  U (readWord m (tier0 1) (W 62))<4611686022722355200 ->
  U c=Z.of_nat n -> Z.of_nat n<=nodeCapacity schema -> U (slotBase m tier)+U c+1<halfModulus.
Proof.
  intros Tier Generation Count Capacity; pose proof (slot_base_bound m tier Tier Generation).
  unfold nodeCapacity in Capacity; destruct (wideRecords schema); unfold halfModulus; lia.
Qed.
Theorem slots_change_interpretation schema hash KP hash' KP' m tier n :
  (forall i,hash' m tier i=hash m tier i) ->
  (forall i key,KP m tier i key -> KP' m tier i key) ->
  SlotsOK schema hash KP m tier n -> SlotsOK schema hash' KP' m tier n.
Proof.
  intros Hash Keys [Bounds [Values Found]]; split; [exact Bounds|]; split.
  - intros j J Nonzero; apply Keys,Values; assumption.
  - intros i I; rewrite Hash; apply Found; exact I.
Qed.
Theorem growth_frozen_slots A schema R hash KP m mf tier t n : SchemaWF schema -> U tier<2 ->
  GrowthFrame (tierA (slotArray schema) tier) m mf -> RecordFrame A schema R hash -> KeyFrame schema hash KP ->
  SlotsOK schema (fun _ _=>hash m t) (fun _ _=>KP m t) mf t n -> SlotsOK schema hash KP mf t n.
Proof.
  intros WF Tier Frame RF KF Slots.
  apply slots_change_interpretation with (hash:=fun _ _=>hash m t) (KP:=fun _ _=>KP m t).
  - intro i; exact (proj1 (proj2 (growth_interpretations A schema R hash KP m mf tier WF Tier Frame RF KF t i))).
  - intros i key; exact (proj2 (proj2 (growth_interpretations A schema R hash KP m mf tier WF Tier Frame RF KF t i)) key).
  - exact Slots.
Qed.
Theorem growth_tier_from_slots A D k schema eq R hash KP m mf tier t tb : SchemaWF schema -> U tier<2 ->
  GrowthFrame (tierA (slotArray schema) tier) m mf -> RecordFrame A schema R hash -> KeyFrame schema hash KP ->
  TierRelation A D k schema eq R hash KP m t tb ->
  SlotsOK schema hash KP mf t (List.length (nodes tb)) -> TierRelation A D k schema eq R hash KP mf t tb.
Proof.
  intros WF Tier Frame RF KF [Count [Capacity [Room [Records [Forward [Back Slots]]]]]] NewSlots.
  unfold TierRelation; unfold count at 1; rewrite (growth_control schema m mf tier _ WF Frame).
  split; [exact Count|]; split; [exact Capacity|].
  rewrite (growth_sizes _ _ _ Frame); split; [exact Room|]; split.
  - intros i a At; apply (proj1 (growth_interpretations A schema R hash KP m mf tier WF Tier Frame RF KF t i));
    apply Records; exact At.
  - exact (conj Forward (conj Back NewSlots)).
Qed.
Theorem growth_other_slots A schema R hash KP m mf tier t n : SchemaWF schema -> U tier<2 -> U t<2 -> t<>tier ->
  GrowthFrame (tierA (slotArray schema) tier) m mf -> RecordFrame A schema R hash -> KeyFrame schema hash KP ->
  SlotsOK schema hash KP m t n -> SlotsOK schema hash KP mf t n.
Proof.
  intros WF Tier T Different Frame RF KF [Bounds [Keys Found]].
  destruct (growth_other_metadata schema m mf tier t WF Tier T Different Frame) as [N [O Reads]].
  unfold SlotsOK; rewrite N; split.
  - intros j J; rewrite (proj1 (Reads j)); exact (Bounds j J).
  - split.
    + intros j J Nonzero; rewrite (proj1 (Reads j)) in Nonzero|-*; rewrite (proj2 (Reads j)).
      apply (proj2 (proj2 (growth_interpretations A schema R hash KP m mf tier WF Tier Frame RF KF t _))).
      apply Keys; assumption.
    + intros i I; rewrite (proj1 (proj2 (growth_interpretations A schema R hash KP m mf tier WF Tier Frame RF KF t i))).
      destruct (Found i I) as [d [At Path]]; exists d; split.
      * rewrite (proj1 (Reads _)); exact At.
      * intros e E; rewrite (proj1 (Reads _)); apply Path; exact E.
Qed.
Print Assumptions growth_other_slots.
End AguaLArenaGrowthLogical.
