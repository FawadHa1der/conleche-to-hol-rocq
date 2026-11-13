(** Numeric-name growth preserves the actual fingerprint and full-width
    record relation. No collision-freedom or packed-key bound is assumed. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaPairFind AguaLArenaGrowHash AguaLArenaGrowOriginalModel AguaLArenaFingerprintGrowth
  AguaLArenaNamePhysical AguaLArenaNameNumberRelation.
Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaPairFind AguaLArenaGrowHash
  AguaLArenaGrowOriginalModel AguaLArenaFingerprintGrowth AguaLArenaNamePhysical AguaLArenaNameNumberRelation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNameNumberGrowth.
Theorem name_number_growth m mf on persistent scratch tier : U tier<2 -> NameNumberStore m on persistent scratch ->
  growModel (slotArray (constructorSchema CNum)) Fingerprint tier m=Some mf ->
  NameNumberStore mf on persistent scratch.
Proof.
  intros Tier Store Run; exact (fingerprint_growth_store (word*word) word NameKind (constructorSchema CNum)
    pairEq NameNumberRecord nameNumberHash m mf on persistent scratch tier (constructor_schema_wf CNum)
    Tier name_number_record_frame Store Run).
Qed.
Print Assumptions name_number_growth.
End AguaLArenaNameNumberGrowth.
