(** Actual str_ls1 source execution from a full concrete LWFAt and actual
    nested name/level physical table relations. The input premise is an
    actual successful lStoreView, not successful semantic readback. Full
    nested ranks derive canonical input denotation. Full WF separately
    derives stored leaf flags and the projected graph invariant, discharging
    those formerly external singleton premises.

    All conclusions of the physical singleton theorem are retained, along
    with full nested LWFAt in the final state at the SAME rank because the
    operation leaves the level/name stores unchanged. The list interner uses
    the same explicit mix primitive as the nested full name/level WF.

    This does not claim full LsWF preservation: list cons/derived invariants
    after insertion remain a separate proof. Actual table representations,
    pool bounds and numeric-name representability remain explicit premises;
    reachable-state establishment, source String/primitive hash realization,
    the remaining CoreS fields and native/x64 execution remain open. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaHandle AguaLArenaPool
 AguaLArenaNamePoolBounded AguaLArenaNameStores AguaLArenaLevelStores
 AguaLArenaNameLevelInvariant AguaLArenaNameMemorySyntax AguaLArenaLevelSyntax
 AguaLArenaUniverseListPhysical AguaLArenaUniverseListPoolBounded AguaLArenaUniverseListSyntax
 AguaLArenaUniverseListKeys AguaLArenaUniverseListTables AguaLArenaUniverseListColumnStore
 AguaLArenaTypedNameLevelStore AguaLArenaTypedLsStore AguaLArenaTypedExprStore AguaLArenaTypedState
 AguaLArenaTypedNameOperations AguaLArenaTypedNameProjection AguaLArenaTypedLevelProjection
 AguaLArenaTypedLevelDenotation AguaLArenaTypedLevelRank AguaLArenaTypedLevelWF
 AguaLArenaTypedLevelWFProjection AguaLArenaTypedStoreProjection AguaLArenaTypedLsDenotation
 AguaLStrLs1ArenaOperation AguaLCoreGrowth AguaCheckerSourceProgram
 AguaLStrLs1ConcreteDenotation AguaLArenaPhysicalLevelDenotation AguaLStrLs1PhysicalDenotation.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaPool AguaLArenaNamePoolBounded
 AguaLArenaNameStores AguaLArenaLevelStores AguaLArenaNameLevelInvariant AguaLArenaNameMemorySyntax
 AguaLArenaLevelSyntax AguaLArenaUniverseListPhysical AguaLArenaUniverseListPoolBounded
 AguaLArenaUniverseListSyntax AguaLArenaUniverseListKeys AguaLArenaUniverseListTables
 AguaLArenaUniverseListColumnStore AguaLArenaTypedNameLevelStore AguaLArenaTypedLsStore
 AguaLArenaTypedExprStore AguaLArenaTypedState AguaLArenaTypedNameOperations
 AguaLArenaTypedNameProjection AguaLArenaTypedLevelProjection AguaLArenaTypedLevelDenotation
 AguaLArenaTypedLevelRank AguaLArenaTypedLevelWF AguaLArenaTypedLevelWFProjection
 AguaLArenaTypedStoreProjection AguaLArenaTypedLsDenotation AguaLStrLs1ArenaOperation
 AguaLCoreGrowth AguaLStrLs1ConcreteDenotation AguaLArenaPhysicalLevelDenotation.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLStrLs1WellFormed.

Theorem loaded a hashes rank fuel s value values final node :
 PoolOK(heap s) -> NamePoolBounded(heap s) -> UniverseListPoolBounded(heap s) ->
 LWFAt hashes(arenaLevels a)rank ->
 NameStores(nStoreGraph(lNames(arenaLevels a)))(heap s) ->
 LevelStores(lStoreGraph(arenaLevels a))(heap s) ->
 ListStoreColumns(heap s)a -> NStoreNumbersFit(lNames(arenaLevels a)) ->
 U value<hmodulus -> lStoreView(arenaLevels a)(@decode LevelKind value)=Some node ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"str_ls1"[value]s=Ok(values,final) ->
 exists level result h a',
 lDenote(arenaLevels a)(@decode LevelKind value)=Some level /\
 values=[result] /\ U result<hmodulus /\ decode result=h /\
 internLsNode(nameMixHash hashes)[@decode LevelKind value]a=ArenaOK(h,a') /\
 lsStoreInternChecked(nameMixHash hashes)(arenaLists a)[@decode LevelKind value]=Some(h,arenaLists a') /\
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
  (canonicalLevelFuel(arenaLevels a'))result=Some[level] /\
 LWFAt hashes(arenaLevels a')rank.
Proof.
 Local Opaque U W.
 intros Pool NameBounds ListBounds WF Names Levels Columns Numbers ValueFit View Run.
 destruct(l_wf_denote_live hashes(arenaLevels a)rank(@decode LevelKind value)WF
  (ex_intro _ node View))as[level Input].
 pose proof(l_wf_name_level_invariant hashes(arenaLevels a)rank(heap s)WF Names Levels)as Invariant.
 pose proof(l_wf_leaf_flags hashes(arenaLevels a)rank WF)as Leaves.
 destruct(AguaLStrLs1PhysicalDenotation.loaded a(nameMixHash hashes)fuel s value values final level
  Pool NameBounds ListBounds Invariant Columns Numbers Leaves ValueFit Input Run)
 as(result & h & a' & Values & Fit & Decoded & Abstract & Checked & PhysicalView & TypedView &
  Semantic & AfterColumns & AfterInvariant & AfterNumbers & AfterLeaves & CanonicalRead &
  Preserve & SameLevels & Step & Memos & AfterPool & AfterNameBounds & AfterListBounds & Stack &
  PhysicalInput & PhysicalOutput).
 assert(AfterWF:LWFAt hashes(arenaLevels a')rank).
 { rewrite SameLevels;exact WF. }
 exists level,result,h,a';repeat first[assumption|split].
Qed.

End AguaLStrLs1WellFormed.
Print Assumptions AguaLStrLs1WellFormed.loaded.
