(** A simultaneous invariant for finite mixed bvar/sort/app/lam/forall/let/projection
    source lines. Universe-list interpretation remains an explicit interface. *)
From ConLeche Require Import Frontend ScanTypes AguaL AguaLArenaExprGraph AguaLArenaExprObservation
 AguaLArenaNameLevelState AguaLArenaExprPackedUpdate AguaLFrontPackedSource AguaLFrontTripleExprStores
 AguaLFrontMemoryExprTable AguaLFrontLevelTable AguaLFrontNameTable AguaLArenaTripleExprLayout AguaLFrontTripleSource.
Import AguaL AguaLArenaExprGraph AguaLArenaExprObservation AguaLArenaNameLevelState AguaLArenaExprPackedUpdate
 AguaLFrontPackedSource AguaLFrontTripleExprStores AguaLFrontMemoryExprTable AguaLFrontLevelTable AguaLFrontNameTable AguaLArenaTripleExprLayout AguaLFrontTripleSource.
Unset Implicit Arguments.
Module AguaLFrontSevenSourceState.
Inductive sevenExprRecord:=SevenBvar(n:nat)|SevenSort(u:nat)|SevenPacked(k:packedExprKind)(a b:nat)|SevenTriple(k:tripleExprKind)(a b c:nat).
Definition sevenScanRecord record:=match record with SevenBvar n=>ScanTypes.ERBvar n|
 SevenSort u=>ScanTypes.ERSort u|SevenPacked k a b=>packedSourceRecord k a b|SevenTriple k a b c=>tripleSourceRecord k a b c end.
Definition sevenFrontendLine i record:=match record with SevenBvar n=>LRExprBVar i n|
 SevenSort u=>LRExprSort i u|SevenPacked k a b=>packedFrontendLine k i a b|SevenTriple k a b c=>tripleFrontendLine k i a b c end.
Record SevenSourceState names levels lists graph m handles levelHandles st:Prop:={
 seven_shared:NameLevelState names levels m;
 seven_observed:ExprObserved graph m;
 seven_stores:TripleExprStores graph m;
 seven_expr_ids:FrontMemoryExprTable levels lists graph m handles(st_exprs st);
 seven_level_ids:FrontLevelTable levels m levelHandles(st_levels st);
 seven_name_ids:exists nameHandles,FrontNameTable m nameHandles(st_names st)
}.
End AguaLFrontSevenSourceState.
