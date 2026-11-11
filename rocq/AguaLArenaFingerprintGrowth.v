(** Fingerprint slots store the node hash itself. This discharges hash and
    key framing for all such tables without assuming collision-freedom. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaRelation AguaLArenaAppendContracts
  AguaLArenaGrowHash AguaLArenaGrowOriginalModel AguaLArenaGrowthStore.
Import X64Words AguaL AguaLArenaSchema AguaLArenaRelation AguaLArenaAppendContracts AguaLArenaGrowHash
  AguaLArenaGrowOriginalModel AguaLArenaGrowthStore.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaFingerprintGrowth.
Definition FingerprintStore A D k schema eq R hash m on persistent scratch :=
  StoreRelation A D k schema eq R hash (fun m t i key=>key=hash m t i) m on persistent scratch.
Theorem fingerprint_key_frame schema hash : KeyFrame schema hash (fun m t i key=>key=hash m t i).
Proof. intros m mf t i Fields Hash key Key; rewrite Hash; exact Key. Qed.
Theorem fingerprint_growth_store A D k schema eq R hash m mf on persistent scratch tier : SchemaWF schema -> U tier<2 ->
  RecordFrame A schema R hash -> FingerprintStore A D k schema eq R hash m on persistent scratch ->
  growModel (slotArray schema) Fingerprint tier m=Some mf -> FingerprintStore A D k schema eq R hash mf on persistent scratch.
Proof.
  intros WF Tier RF Rel Run.
  exact (growth_store A D k schema eq R hash (fun m t i key=>key=hash m t i) m mf on persistent scratch tier
    Fingerprint WF Tier RF (fingerprint_key_frame schema hash) Rel (fun _ _ _ Key=>Key) Run).
Qed.
Print Assumptions fingerprint_growth_store.
End AguaLArenaFingerprintGrowth.
