(** String-name growth preserves the actual fingerprint and full-width
    record relation. No collision-freedom or packed-key bound is assumed. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaPairFind AguaLArenaGrowHash AguaLArenaGrowOriginalModel AguaLArenaFingerprintGrowth
  AguaLArenaNameGraphAppend AguaLArenaNamePhysical AguaLArenaNameStringRecord AguaLArenaNameStringRelation.
Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaPairFind AguaLArenaGrowHash
  AguaLArenaGrowOriginalModel AguaLArenaFingerprintGrowth AguaLArenaNameGraphAppend AguaLArenaNamePhysical AguaLArenaNameStringRecord AguaLArenaNameStringRelation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNameStringGrowth.
Theorem name_string_growth m mf on persistent scratch tier : U tier<2 -> NameStringStore m on persistent scratch ->
  growModel (slotArray (constructorSchema CStr)) Fingerprint tier m=Some mf ->
  NameStringStore mf on persistent scratch.
Proof.
  intros Tier Store Run; exact (fingerprint_growth_store (word*list nat) word NameKind (constructorSchema CStr)
    nameStrEq NameStringConsRecord nameStringStoredHash m mf on persistent scratch tier (constructor_schema_wf CStr)
    Tier name_string_record_frame Store Run).
Qed.
Print Assumptions name_string_growth.
End AguaLArenaNameStringGrowth.
