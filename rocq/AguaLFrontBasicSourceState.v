(** A simultaneous invariant for finite mixed bvar/sort/app/lam/forall
    source lines. Universe-list interpretation remains an explicit interface. *)
From ConLeche Require Import Frontend ScanTypes AguaL AguaLArenaExprGraph AguaLArenaExprObservation
 AguaLArenaNameLevelState AguaLArenaExprPackedUpdate AguaLFrontPackedSource AguaLFrontBasicExprStores
 AguaLFrontMemoryExprTable AguaLFrontLevelTable.
Import AguaL AguaLArenaExprGraph AguaLArenaExprObservation AguaLArenaNameLevelState AguaLArenaExprPackedUpdate
 AguaLFrontPackedSource AguaLFrontBasicExprStores AguaLFrontMemoryExprTable AguaLFrontLevelTable.
Unset Implicit Arguments.
Module AguaLFrontBasicSourceState.
Inductive basicExprRecord:=BasicBvar(n:nat)|BasicSort(u:nat)|BasicPacked(k:packedExprKind)(a b:nat).
Definition basicScanRecord record:=match record with BasicBvar n=>ScanTypes.ERBvar n|
 BasicSort u=>ScanTypes.ERSort u|BasicPacked k a b=>packedSourceRecord k a b end.
Definition basicFrontendLine i record:=match record with BasicBvar n=>LRExprBVar i n|
 BasicSort u=>LRExprSort i u|BasicPacked k a b=>packedFrontendLine k i a b end.
Record BasicSourceState names levels lists graph m handles levelHandles st:Prop:={
 basic_shared:NameLevelState names levels m;
 basic_observed:ExprObserved graph m;
 basic_stores:BasicExprStores graph m;
 basic_expr_ids:FrontMemoryExprTable levels lists graph m handles(st_exprs st);
 basic_level_ids:FrontLevelTable levels m levelHandles(st_levels st)
}.
End AguaLFrontBasicSourceState.
