(** Original fingerprint growth preserves the complete shared literal store,
    including records of both discriminator kinds and arbitrary collisions. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaGrowHash AguaLArenaGrowOriginalModel AguaLArenaFingerprintGrowth AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation.
Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaGrowHash AguaLArenaGrowOriginalModel AguaLArenaFingerprintGrowth AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLiteralRawGrowth.
Theorem literal_raw_growth m mf on persistent scratch tier:U tier<2->LiteralRawStore m on persistent scratch->
 growModel(slotArray(constructorSchema CLit))Fingerprint tier m=Some mf->LiteralRawStore mf on persistent scratch.
Proof.
 intros Tier Store Run;exact(fingerprint_growth_store literalRawKey word ExprKind(constructorSchema CLit)
 literalRawEq LiteralRawRecord literalRawStoredHash m mf on persistent scratch tier(constructor_schema_wf CLit)Tier literal_raw_record_frame Store Run).
Qed.
End AguaLArenaLiteralRawGrowth.
Print Assumptions AguaLArenaLiteralRawGrowth.literal_raw_growth.
