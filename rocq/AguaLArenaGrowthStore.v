(** Complete two-tier StoreRelation preservation for the actual slot-growth
    memory model; no sweep, clearing or reinsertion invariant is assumed. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaTable AguaLArenaRelation AguaLArenaAppendContracts AguaLArenaGrowthFrame AguaLArenaReinsertHashPath
  AguaLArenaGrowOriginalModel AguaLArenaGrowthPhysical AguaLArenaGrowthTier.
Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSlots AguaLArenaSchemaArrays
  AguaLArenaTable AguaLArenaRelation AguaLArenaAppendContracts AguaLArenaGrowthFrame AguaLArenaReinsertHashPath
  AguaLArenaGrowOriginalModel AguaLArenaGrowthPhysical AguaLArenaGrowthTier.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowthStore.
Local Opaque U W add mul sub.
Theorem growth_store A D k schema eq R hash KP m mf on persistent scratch tier kind : SchemaWF schema -> U tier<2 ->
  RecordFrame A schema R hash -> KeyFrame schema hash KP ->
  StoreRelation A D k schema eq R hash KP m on persistent scratch ->
  GrowthHashOK kind (count schema m tier) (KP m tier) (hash m tier) ->
  growModel (slotArray schema) kind tier m=Some mf ->
  StoreRelation A D k schema eq R hash KP mf on persistent scratch.
Proof.
  intros WF Tier RF KF [[Ctl Generation] [Open [Persistent [Scratch [L0 L1]]]]] Hash Run.
  assert (Zero:U (W 0)<2) by reflexivity; assert (One:U (W 1)<2) by reflexivity.
  destruct (tier_small_cases tier Tier) as [IsZero|IsOne]; subst tier.
  - destruct (growth_tier A D k schema eq R hash KP m mf (W 0) persistent kind WF Zero Generation RF KF L0 Persistent Hash Run)
      as [Layout [Grown Frame]].
    pose proof (growth_other_tier A D k schema eq R hash KP m mf (W 0) (W 1) scratch WF Zero One ltac:(discriminate) Frame RF KF Scratch) as Other.
    pose proof (growth_other_layout schema m mf (W 0) (W 1) WF Zero One ltac:(discriminate) Frame L1) as OtherLayout.
    unfold StoreRelation; rewrite (growth_sizes _ _ _ Frame),!(growth_control schema m mf (W 0) _ WF Frame).
    exact (conj (conj Ctl Generation) (conj Open (conj Grown (conj Other (conj Layout OtherLayout))))).
  - destruct (growth_tier A D k schema eq R hash KP m mf (W 1) scratch kind WF One Generation RF KF L1 Scratch Hash Run)
      as [Layout [Grown Frame]].
    pose proof (growth_other_tier A D k schema eq R hash KP m mf (W 1) (W 0) persistent WF One Zero ltac:(discriminate) Frame RF KF Persistent) as Other.
    pose proof (growth_other_layout schema m mf (W 1) (W 0) WF One Zero ltac:(discriminate) Frame L0) as OtherLayout.
    unfold StoreRelation; rewrite (growth_sizes _ _ _ Frame),!(growth_control schema m mf (W 1) _ WF Frame).
    exact (conj (conj Ctl Generation) (conj Open (conj Other (conj Grown (conj OtherLayout Layout))))).
Qed.
Print Assumptions growth_store.
End AguaLArenaGrowthStore.
