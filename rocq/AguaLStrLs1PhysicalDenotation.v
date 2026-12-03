(** Actual str_ls1 source execution with fully physical recursive level
    and universe-list interpretation. This retains every conclusion of the
    concrete canonical singleton theorem and additionally derives physical
    input/output denotation without supplying a level graph to either reader.

    Full source representation hypotheses are unchanged. Graphs remain
    proof witnesses within those structural hypotheses, not reader inputs.
    Reachable-state establishment, all remaining CoreS operations, complete
    store WF/primitive hash/String correspondence, and native x64 execution
    remain required; this module does not claim those open endpoints. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaHandle AguaLArenaPool
 AguaLArenaNamePoolBounded AguaLArenaNameLevelInvariant AguaLArenaNameMemorySyntax
 AguaLArenaLevelSyntax AguaLArenaUniverseListPhysical AguaLArenaUniverseListPoolBounded
 AguaLArenaUniverseListSyntax AguaLArenaUniverseListKeys AguaLArenaUniverseListTables
 AguaLArenaUniverseListColumnStore AguaLArenaTypedNameLevelStore AguaLArenaTypedLsStore
 AguaLArenaTypedExprStore AguaLArenaTypedState AguaLArenaTypedNameProjection
 AguaLArenaTypedLevelProjection AguaLArenaTypedLevelDenotation
 AguaLArenaTypedStoreProjection AguaLArenaTypedLsDenotation
 AguaLStrLs1ArenaOperation AguaLStrLs1ArenaState AguaLInternLsPhysicalMeaning
 AguaLCoreGrowth AguaCheckerSourceProgram AguaLStrLs1ConcreteDenotation
 AguaLArenaPhysicalLevelDenotation.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaPool
 AguaLArenaNamePoolBounded AguaLArenaNameLevelInvariant AguaLArenaNameMemorySyntax
 AguaLArenaLevelSyntax AguaLArenaUniverseListPhysical AguaLArenaUniverseListPoolBounded
 AguaLArenaUniverseListSyntax AguaLArenaUniverseListKeys AguaLArenaUniverseListTables
 AguaLArenaUniverseListColumnStore AguaLArenaTypedNameLevelStore AguaLArenaTypedLsStore
 AguaLArenaTypedExprStore AguaLArenaTypedState AguaLArenaTypedNameProjection
 AguaLArenaTypedLevelProjection AguaLArenaTypedLevelDenotation
 AguaLArenaTypedStoreProjection AguaLArenaTypedLsDenotation
 AguaLStrLs1ArenaOperation AguaLCoreGrowth AguaLStrLs1ConcreteDenotation
 AguaLArenaPhysicalLevelDenotation.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLStrLs1PhysicalDenotation.

Theorem loaded a mixHash fuel s value values final level :
 PoolOK(heap s) -> NamePoolBounded(heap s) -> UniverseListPoolBounded(heap s) ->
 NameLevelInvariant(nStoreGraph(lNames(arenaLevels a)))(lStoreGraph(arenaLevels a))(heap s) ->
 ListStoreColumns(heap s)a -> NStoreNumbersFit(lNames(arenaLevels a)) ->
 LevelLeafFlags(arenaLevels a) -> U value<hmodulus ->
 lDenote(arenaLevels a)(@decode LevelKind value)=Some level ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"str_ls1"[value]s=Ok(values,final) ->
 exists result h a',values=[result] /\ U result<hmodulus /\ decode result=h /\
 internLsNode mixHash[@decode LevelKind value]a=ArenaOK(h,a') /\
 lsStoreInternChecked mixHash(arenaLists a)[@decode LevelKind value]=Some(h,arenaLists a') /\
 physicalUniverseListView(heap final)result=Some[value] /\
 lsStoreView(arenaLists a')h=Some[@decode LevelKind value] /\
 lsDenote(arenaLists a')h=Some[level] /\
 ListStoreColumns(heap final)a' /\
 NameLevelInvariant(nStoreGraph(lNames(arenaLevels a')))(lStoreGraph(arenaLevels a'))(heap final) /\
 NStoreNumbersFit(lNames(arenaLevels a')) /\ LevelLeafFlags(arenaLevels a') /\
 denoteMemoryUniverseList(lStoreGraph(arenaLevels a'))(heap final)
  (canonicalNameFuel(arenaLevels a'))(canonicalLevelFuel(arenaLevels a'))result=Some[level] /\
 (forall old oldValues,lsDenote(arenaLists a)old=Some oldValues ->
   lsDenote(arenaLists a')old=Some oldValues) /\
 arenaLevels a'=arenaLevels a /\ LsStep a a' /\ arenaMemos a'=arenaMemos a /\
 PoolOK(heap final) /\ NamePoolBounded(heap final) /\ UniverseListPoolBounded(heap final) /\
 CoreStackKept(heap s)(heap final) /\
 denotePhysicalLevel(heap s)(canonicalNameFuel(arenaLevels a))(canonicalLevelFuel(arenaLevels a))value=Some level /\
 denotePhysicalUniverseList(heap final)(canonicalNameFuel(arenaLevels a'))
  (canonicalLevelFuel(arenaLevels a'))result=Some[level].
Proof.
 Local Opaque U W.
 intros Pool NameBounds ListBounds Invariant Columns Numbers Leaves ValueFit Input Run.
 destruct(AguaLStrLs1ConcreteDenotation.loaded a mixHash fuel s value values final level
  Pool NameBounds ListBounds Invariant Columns Numbers Leaves ValueFit Input Run)
 as(result & h & a' & Values & Fit & Decoded & Abstract & Checked & PhysicalView & TypedView &
  Semantic & AfterColumns & AfterInvariant & AfterNumbers & AfterLeaves & CanonicalRead &
  Preserve & Levels & Step & Memos & AfterPool & AfterNameBounds & AfterListBounds & Stack).
 assert(PhysicalInput:denotePhysicalLevel(heap s)(canonicalNameFuel(arenaLevels a))
  (canonicalLevelFuel(arenaLevels a))value=Some level).
 { rewrite(physical_level_canonical_word(arenaLevels a)(heap s)value Numbers
    (invariant_names _ _ _ Invariant)(invariant_levels _ _ _ Invariant)ValueFit).
   exact Input. }
 assert(PhysicalOutput:denotePhysicalUniverseList(heap final)(canonicalNameFuel(arenaLevels a'))
  (canonicalLevelFuel(arenaLevels a'))result=Some[level]).
 { rewrite(physical_universe_list_readback(lStoreGraph(arenaLevels a'))(heap final)
    (canonicalNameFuel(arenaLevels a'))(canonicalLevelFuel(arenaLevels a'))result
    (invariant_levels _ _ _ AfterInvariant)).
   exact CanonicalRead. }
 exists result,h,a';repeat first[assumption|split].
Qed.

End AguaLStrLs1PhysicalDenotation.
Print Assumptions AguaLStrLs1PhysicalDenotation.loaded.
