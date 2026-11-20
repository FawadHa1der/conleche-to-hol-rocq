(** Mixed eight-constructor source state. Every expression leaf reader is
    concrete; full stores and pool slice bounds support subsequent constants. *)
From ConLeche Require Import Frontend ScanTypes AguaL AguaLArenaPool AguaLArenaNamePoolBounded AguaLArenaLiteralPoolBounded
 AguaLArenaNameLevelState AguaLArenaExprGraph AguaLArenaExprObservation AguaLArenaUniverseListGraph AguaLArenaUniverseListColumnStore AguaLArenaUniverseListPoolBounded
 AguaLFrontTripleExprStores AguaLFrontConstantPrefixFrame AguaLFrontFullMemoryExprTable AguaLFrontNameTable AguaLFrontLevelTable AguaLFrontSevenSourceState.
Import AguaL AguaLArenaPool AguaLArenaNamePoolBounded AguaLArenaLiteralPoolBounded AguaLArenaNameLevelState
 AguaLArenaExprGraph AguaLArenaExprObservation AguaLArenaUniverseListGraph AguaLArenaUniverseListColumnStore AguaLArenaUniverseListPoolBounded
 AguaLFrontTripleExprStores AguaLFrontConstantPrefixFrame AguaLFrontFullMemoryExprTable AguaLFrontNameTable AguaLFrontLevelTable AguaLFrontSevenSourceState.
Unset Implicit Arguments.
Module AguaLFrontEightSourceState.
Inductive eightExprRecord:=EightEarlier(record:sevenExprRecord)|EightConst(name:nat)(us:list nat).
Definition eightScanRecord record:=match record with EightEarlier r=>sevenScanRecord r|EightConst n us=>ScanTypes.ERConst n us end.
Definition eightFrontendLine i record:=match record with EightEarlier r=>sevenFrontendLine i r|EightConst n us=>LRExprConst i n us end.
Record EightSourceState names levels lists graph m handles nameHandles levelHandles st:Prop:={
 eight_shared:NameLevelState names levels m;
 eight_pool:PoolOK m;
 eight_name_bound:NamePoolBounded m;
 eight_literal_bound:LiteralPoolBounded m;
 eight_list_bound:UniverseListPoolBounded m;
 eight_lists:UniverseListColumns m(universeListsOpen lists)(persistentUniverseLists lists)(scratchUniverseLists lists);
 eight_observed:ExprObserved graph m;
 eight_stores:TripleExprStores graph m;
 eight_constants:ConstExprStore graph m;
 eight_expr_ids:FrontFullMemoryExprTable levels graph m handles(st_exprs st);
 eight_level_ids:FrontLevelTable levels m levelHandles(st_levels st);
 eight_name_ids:FrontNameTable m nameHandles(st_names st)
}.
End AguaLFrontEightSourceState.
