(** The new list returned by actual str_ls1 decodes to the singleton of the
    input level, using the preserved concrete name and level readers. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLArenaPool
 AguaLArenaNamePoolBounded AguaLArenaLiteralPoolBounded AguaLArenaNameLevelState
 AguaLArenaNameMemorySyntax AguaLArenaLevelSyntax AguaLArenaLevelFuelExtension
 AguaLArenaUniverseListGraph AguaLArenaUniverseListColumnStore AguaLArenaUniverseListPoolBounded
 AguaLArenaUniverseListSyntax AguaLArenaExprObservation
 AguaLStrLs1Preservation AguaLInternLsPhysicalMeaning AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaPool
 AguaLArenaNamePoolBounded AguaLArenaLiteralPoolBounded AguaLArenaNameLevelState
 AguaLArenaNameMemorySyntax AguaLArenaLevelSyntax AguaLArenaLevelFuelExtension
 AguaLArenaUniverseListGraph AguaLArenaUniverseListColumnStore AguaLArenaUniverseListPoolBounded
 AguaLArenaUniverseListSyntax AguaLArenaExprObservation.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLStrLs1LevelMeaning.

Theorem loaded names levels expressions lists fuel s value values final nameFuel levelFuel level:
 PoolOK(heap s)->NamePoolBounded(heap s)->LiteralPoolBounded(heap s)->UniverseListPoolBounded(heap s)->
 NameLevelState names levels(heap s)->ExprObserved expressions(heap s)->
 UniverseListColumns(heap s)(universeListsOpen lists)(persistentUniverseLists lists)(scratchUniverseLists lists)->
 denoteSyntaxLevel(denoteMemorySyntaxName(heap s)nameFuel)levels levelFuel value=Some level->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"str_ls1"[value]s=Ok(values,final)->
 exists handle,values=[handle] /\denoteMemoryUniverseList levels(heap final)nameFuel levelFuel handle=Some[level].
Proof.
 intros Pool NameBounds LiteralBounds ListBounds Names Exprs Store Input Run.
 destruct(AguaLStrLs1Preservation.loaded names levels expressions lists fuel s value values final
  Pool NameBounds LiteralBounds ListBounds Names Exprs Store Run)
 as(AfterPool & AfterNames & AfterExprs & Rest).
 destruct(AguaLInternLsPhysicalMeaning.str_ls1 lists fuel s value values final Pool ListBounds Store Run)
 as(lists' & handle & Values & Observed & AfterStore & Extend & Read).
 exists handle;split;[exact Values|].
 unfold denoteMemoryUniverseList;rewrite Read;cbn[readUniverseHandles].
 rewrite(memory_level_fuel_frame names levels(heap s)(heap final)nameFuel levelFuel nameFuel levelFuel
  (state_names _ _ _ Names)(state_names _ _ _ AfterNames)(Nat.le_refl _)(Nat.le_refl _)value level Input).
 reflexivity.
Qed.
End AguaLStrLs1LevelMeaning.
Print Assumptions AguaLStrLs1LevelMeaning.loaded.
