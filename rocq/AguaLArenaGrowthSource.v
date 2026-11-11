(** The actual complete staged growth command, including local renaming,
    preserves the original logical two-tier store. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLMapState AguaLMapExec
  AguaLArenaSchema AguaLArenaSchemaArrays AguaLArenaRelation AguaLArenaAppendContracts AguaLArenaReinsertHashPath
  AguaLArenaGrowComplete AguaLArenaGrowCompleteMap AguaLArenaGrowthStore.
Import X64Words AguaL AguaLMapSource AguaLMapState AguaLMapExec AguaLArenaSchema AguaLArenaSchemaArrays AguaLArenaRelation
  AguaLArenaAppendContracts AguaLArenaReinsertHashPath AguaLArenaGrowComplete AguaLArenaGrowCompleteMap AguaLArenaGrowthStore.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowthSource.
Local Opaque U W.
Theorem store_tier_layout A D k schema eq R hash KP m on persistent scratch tier : U tier<2 ->
  StoreRelation A D k schema eq R hash KP m on persistent scratch -> TierLayout schema m tier.
Proof.
  intros Tier [_ [_ [_ [_ [L0 L1]]]]]; destruct (tier_small_cases tier Tier) as [-> | ->]; assumption.
Qed.
Theorem mapped_growth_store p fuel f A D k schema eq R hash KP s r t on persistent scratch kind :
  Injective f -> SchemaWF schema -> U (locals s (f 0%nat))<2 -> RecordFrame A schema R hash -> KeyFrame schema hash KP ->
  StoreRelation A D k schema eq R hash KP (heap s) on persistent scratch ->
  GrowthHashOK kind (count schema (heap s) (locals s (f 0%nat))) (KP (heap s) (locals s (f 0%nat))) (hash (heap s) (locals s (f 0%nat))) ->
  exec p fuel (mapS f (growCode (slotArray schema) kind)) s=Ok (r,t) ->
  r=Normal /\ StoreRelation A D k schema eq R hash KP (heap t) on persistent scratch /\
    GrowFrame (pullLocals f s) (pullLocals f t).
Proof.
  intros Inj WF Tier RF KF Rel Hash Run.
  pose proof (store_tier_layout A D k schema eq R hash KP (heap s) on persistent scratch _ Tier Rel) as Layout.
  destruct (mapped_grow_complete p fuel f schema kind s r t Inj WF Layout Run) as [Signal [Model Frame]].
  exact (conj Signal (conj (growth_store A D k schema eq R hash KP (heap s) (heap t) on persistent scratch
    (locals s (f 0%nat)) kind WF Tier RF KF Rel Hash Model) Frame)).
Qed.
Print Assumptions mapped_growth_store.
End AguaLArenaGrowthSource.
