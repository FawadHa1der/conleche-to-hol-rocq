(** Fingerprint growth preserves any pure interpretation of actual record
    words and the shared pool, with all physical and hash contracts discharged. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaRecordView AguaLArenaPooledRecordFrame
  AguaLArenaGrowHash AguaLArenaGrowOriginalModel AguaLArenaFingerprintGrowth.
Import X64Words AguaL AguaLArenaSchema AguaLArenaRecordView AguaLArenaPooledRecordFrame AguaLArenaGrowHash
  AguaLArenaGrowOriginalModel AguaLArenaFingerprintGrowth.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPooledGrowth.
Definition PooledStore A D k schema eq interpret hashWords m on persistent scratch :=
  FingerprintStore A D k schema eq (PooledRecord A schema interpret)
    (fun m t i=>hashWords (recordWords schema m t i)) m on persistent scratch.
Theorem pooled_growth_store A D k schema eq interpret hashWords m mf on persistent scratch tier :
  SchemaWF schema -> recordArray schema<>0%nat -> slotArray schema<>0%nat -> U tier<2 ->
  PooledStore A D k schema eq interpret hashWords m on persistent scratch ->
  growModel (slotArray schema) Fingerprint tier m=Some mf ->
  PooledStore A D k schema eq interpret hashWords mf on persistent scratch.
Proof.
  intros WF RA SA Tier Rel Run.
  exact (fingerprint_growth_store A D k schema eq (PooledRecord A schema interpret)
    (fun m t i=>hashWords (recordWords schema m t i)) m mf on persistent scratch tier WF Tier
    (pooled_record_frame A schema interpret hashWords RA SA) Rel Run).
Qed.
Print Assumptions pooled_growth_store.
End AguaLArenaPooledGrowth.
