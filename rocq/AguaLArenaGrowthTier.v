(** Complete grown-tier preservation uses only incoming store bounds and
    the existing record/key interpretation contracts. *)
From Stdlib Require Import ZArith.ZArith Lists.List.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSlots
  AguaLArenaTable AguaLArenaRelation AguaLArenaAppendContracts AguaLArenaGrowthFrame AguaLArenaReinsertHashPath
  AguaLArenaGrowOriginalModel AguaLArenaGrowthPost AguaLArenaGrowthLogical.
Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSlots AguaLArenaTable AguaLArenaRelation
  AguaLArenaAppendContracts AguaLArenaGrowthFrame AguaLArenaReinsertHashPath AguaLArenaGrowOriginalModel AguaLArenaGrowthPost AguaLArenaGrowthLogical.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowthTier.
Local Opaque U W add mul sub.
Theorem growth_tier A D k schema eq R hash KP m mf tier tb kind : SchemaWF schema -> U tier<2 ->
  U (readWord m (tier0 1) (W 62))<4611686022722355200 ->
  RecordFrame A schema R hash -> KeyFrame schema hash KP -> TierLayout schema m tier ->
  TierRelation A D k schema eq R hash KP m tier tb ->
  GrowthHashOK kind (count schema m tier) (KP m tier) (hash m tier) ->
  growModel (slotArray schema) kind tier m=Some mf ->
  TierLayout schema mf tier /\ TierRelation A D k schema eq R hash KP mf tier tb /\ GrowthFrame (tierA (slotArray schema) tier) m mf.
Proof.
  intros WF Tier Generation RF KF Layout Rel Hash Run.
  pose proof Rel as [Count [Capacity [Room [Records [Forward [Back Slots]]]]]].
  pose proof (growth_generation_bound schema m tier (count schema m tier) _ Tier Generation Count Capacity) as Bound.
  destruct (growth_post schema kind hash KP m tier (count schema m tier) _ mf WF Layout Count Bound Slots Hash Run)
    as [NewLayout [NewSlots [Frame Rest]]].
  split; [exact NewLayout|]; split; [|exact Frame].
  exact (growth_tier_from_slots A D k schema eq R hash KP m mf tier tier tb WF Tier Frame RF KF Rel
    (growth_frozen_slots A schema R hash KP m mf tier tier _ WF Tier Frame RF KF NewSlots)).
Qed.
Theorem growth_other_tier A D k schema eq R hash KP m mf tier t tb : SchemaWF schema -> U tier<2 -> U t<2 -> t<>tier ->
  GrowthFrame (tierA (slotArray schema) tier) m mf -> RecordFrame A schema R hash -> KeyFrame schema hash KP ->
  TierRelation A D k schema eq R hash KP m t tb -> TierRelation A D k schema eq R hash KP mf t tb.
Proof.
  intros WF Tier T Different Frame RF KF Rel.
  pose proof Rel as [Count [Capacity [Room [Records [Forward [Back Slots]]]]]].
  exact (growth_tier_from_slots A D k schema eq R hash KP m mf tier t tb WF Tier Frame RF KF Rel
    (growth_other_slots A schema R hash KP m mf tier t _ WF Tier T Different Frame RF KF Slots)).
Qed.
Print Assumptions growth_tier.
End AguaLArenaGrowthTier.
