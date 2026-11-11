(** Exact pair growth recovers both key halves and preserves the complete
    logical store for packed and separate record representations. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSlots AguaLArenaRelation AguaLArenaPackKey
  AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaGrowHash AguaLArenaReinsertHashPath
  AguaLArenaGrowOriginalModel AguaLArenaGrowthStore.
Import X64Words AguaL AguaLArenaSchema AguaLArenaSlots AguaLArenaRelation AguaLArenaPackKey AguaLArenaPairFind
  AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaGrowHash AguaLArenaReinsertHashPath AguaLArenaGrowOriginalModel AguaLArenaGrowthStore.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPairGrowth.
Local Opaque U W add mul sub.
Theorem pair_growth_hash a b : U a<4294967296 -> U b<4294967296 -> growthHash ExactPair (packKey a b)=fnvPair a b.
Proof.
  intros A B; unfold growthHash,hashLow,hashHigh; rewrite key_low_instruction,key_high_instruction,
    pack_key_low,pack_key_high by assumption; reflexivity.
Qed.
Theorem pair_growth_store D k schema lo hi m mf on persistent scratch tier : SchemaWF schema -> U tier<2 ->
  PairAccessFrame schema lo hi -> PairStore D k schema lo hi fnvPair m on persistent scratch ->
  growModel (slotArray schema) ExactPair tier m=Some mf -> PairStore D k schema lo hi fnvPair mf on persistent scratch.
Proof.
  intros WF Tier Access Rel Run.
  apply (growth_store (word*word) D k schema pairEq (fun m t i key=>lo m t i=fst key /\ hi m t i=snd key)
    (fun m t i=>fnvPair (lo m t i) (hi m t i))
    (fun m t i key=>U (lo m t i)<4294967296 /\ U (hi m t i)<4294967296 /\ key=packKey (lo m t i) (hi m t i))
    m mf on persistent scratch tier ExactPair WF Tier
    (pair_record_frame schema lo hi fnvPair Access) (pair_key_frame schema lo hi fnvPair Access) Rel).
  - intros x q X [Low [High Key]]; rewrite Key; apply pair_growth_hash; assumption.
  - exact Run.
Qed.
Theorem packed_growth_store D k schema m mf on persistent scratch tier : SchemaWF schema -> U tier<2 ->
  0<U (recordWidth schema) -> PairStore D k schema (packedFieldLow schema) (packedFieldHigh schema) fnvPair m on persistent scratch ->
  growModel (slotArray schema) ExactPair tier m=Some mf ->
  PairStore D k schema (packedFieldLow schema) (packedFieldHigh schema) fnvPair mf on persistent scratch.
Proof.
  intros WF Tier Width Rel Run; exact (pair_growth_store D k schema _ _ m mf on persistent scratch tier
    WF Tier (packed_access_frame schema Width) Rel Run).
Qed.
Theorem separate_growth_store D k schema m mf on persistent scratch tier : SchemaWF schema -> U tier<2 ->
  1<U (recordWidth schema) -> PairStore D k schema (separateFieldLow schema) (separateFieldHigh schema) fnvPair m on persistent scratch ->
  growModel (slotArray schema) ExactPair tier m=Some mf ->
  PairStore D k schema (separateFieldLow schema) (separateFieldHigh schema) fnvPair mf on persistent scratch.
Proof.
  intros WF Tier Width Rel Run; exact (pair_growth_store D k schema _ _ m mf on persistent scratch tier
    WF Tier (separate_access_frame schema Width) Rel Run).
Qed.
Print Assumptions packed_growth_store.
Print Assumptions separate_growth_store.
End AguaLArenaPairGrowth.
