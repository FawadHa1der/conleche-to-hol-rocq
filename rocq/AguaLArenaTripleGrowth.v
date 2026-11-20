(** Real fingerprint growth preserves every concrete triple record and its
    complete two-tier store, without any collision-freedom assumption. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaGrowHash AguaLArenaGrowOriginalModel AguaLArenaFingerprintGrowth AguaLArenaTripleExprLayout.
Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaGrowHash AguaLArenaGrowOriginalModel AguaLArenaFingerprintGrowth AguaLArenaTripleExprLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTripleGrowth.
Theorem triple_growth kind m mf on persistent scratch tier:U tier<2->TripleStore kind m on persistent scratch->
 growModel(slotArray(constructorSchema(tripleExprConstructor kind)))Fingerprint tier m=Some mf->
 TripleStore kind mf on persistent scratch.
Proof.
 intros Tier Store Run;exact(fingerprint_growth_store(word*word*word)word ExprKind
 (constructorSchema(tripleExprConstructor kind))tripleEq(TripleRecord kind)(tripleHash kind)m mf on persistent scratch tier
 (constructor_schema_wf(tripleExprConstructor kind))Tier(triple_record_frame kind)Store Run).
Qed.
End AguaLArenaTripleGrowth.
Print Assumptions AguaLArenaTripleGrowth.triple_growth.
