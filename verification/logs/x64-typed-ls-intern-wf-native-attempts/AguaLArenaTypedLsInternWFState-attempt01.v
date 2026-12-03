(** Actual AM internLsNode and executed pinned str_ls1 with full LsWF
    before and after. The live input's canonical level denotation, the
    stored leaf constraints and the graph metadata invariant are derived
    from full nested WF, not supplied as correctness assumptions.

    Physical NameStores/LevelStores/list columns, pool bounds and numeric
    name representability remain explicit representation premises. Hash
    primitive realization, source String correspondence, full EStore/CoreS
    and native/x64 execution are not asserted by this component theorem. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaHandle AguaLArenaPool
 AguaLArenaNamePoolBounded AguaLArenaNameStores AguaLArenaLevelStores AguaLArenaNameLevelInvariant
 AguaLArenaUniverseListPhysical AguaLArenaUniverseListPoolBounded AguaLArenaUniverseListSyntax
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations AguaLArenaTypedNameProjection
 AguaLArenaTypedLevelDenotation AguaLArenaTypedLevelRank AguaLArenaTypedLevelWF
 AguaLArenaTypedLevelWFProjection AguaLArenaTypedLevelProjection AguaLArenaTypedStoreProjection
 AguaLArenaTypedLsStore AguaLArenaTypedLsDenotation AguaLArenaTypedLsRank AguaLArenaTypedLsWF
 AguaLArenaTypedExprStore AguaLArenaTypedState AguaLArenaTypedLsInternWF
 AguaLStrLs1ArenaOperation AguaLStrLs1ConcreteDenotation AguaLCoreGrowth AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaPool AguaLArenaNamePoolBounded
 AguaLArenaNameStores AguaLArenaLevelStores AguaLArenaNameLevelInvariant AguaLArenaUniverseListPhysical
 AguaLArenaUniverseListPoolBounded AguaLArenaUniverseListSyntax AguaLArenaTypedNameLevelStore
 AguaLArenaTypedNameOperations AguaLArenaTypedNameProjection AguaLArenaTypedLevelDenotation
 AguaLArenaTypedLevelRank AguaLArenaTypedLevelWF AguaLArenaTypedLevelWFProjection
 AguaLArenaTypedLevelProjection AguaLArenaTypedStoreProjection AguaLArenaTypedLsStore
 AguaLArenaTypedLsDenotation AguaLArenaTypedLsRank AguaLArenaTypedLsWF AguaLArenaTypedExprStore
 AguaLArenaTypedState AguaLArenaTypedLsInternWF AguaLStrLs1ArenaOperation
 AguaLStrLs1ConcreteDenotation AguaLCoreGrowth.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTypedLsInternWFState.

Theorem intern_ls_node_wf_spec hashes key a h a' :
 LsWF hashes(arenaLists a) -> LsViewOK(arenaLists a)key ->
 internLsNode(nameMixHash hashes)key a=ArenaOK(h,a') ->
 LsWF hashes(arenaLists a') /\ lsStoreView(arenaLists a')h=Some key /\
 lsStoreDerived(arenaLists a')h=lsDerOfView(nameMixHash hashes)(arenaLists a)key /\
 lsDenote(arenaLists a')h=lDenoteList(arenaLevels a)key /\
 (exists values,lsDenote(arenaLists a')h=Some values) /\
 (forall i value,lsStoreView(arenaLists a)i=Some value -> lsStoreView(arenaLists a')i=Some value) /\
 (forall i,LsLive(arenaLists a)i -> lsDenote(arenaLists a')i=lsDenote(arenaLists a)i) /\
 arenaLevels a'=arenaLevels a /\ lsScratchOn(arenaLists a')=lsScratchOn(arenaLists a).
Proof.
 intros WF Valid Run.
 exact(lsi_checked_spec hashes(arenaLists a)key h(arenaLists a')WF Valid
  (arena_intern_checked(nameMixHash hashes)key a h a' Run)).
Qed.

Theorem str_ls1_loaded hashes a fuel s value values final :
 LsWF hashes(arenaLists a) ->
 PoolOK(heap s) -> NamePoolBounded(heap s) -> UniverseListPoolBounded(heap s) ->
 NameStores(nStoreGraph(lNames(arenaLevels a)))(heap s) ->
 LevelStores(lStoreGraph(arenaLevels a))(heap s) -> ListStoreColumns(heap s)a ->
 NStoreNumbersFit(lNames(arenaLevels a)) -> U value<hmodulus ->
 LLive(arenaLevels a)(@decode LevelKind value) ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"str_ls1"[value]s=Ok(values,final) ->
 exists level result h a',
 lDenote(arenaLevels a)(@decode LevelKind value)=Some level /\
 values=[result] /\ U result<hmodulus /\ decode result=h /\
 internLsNode(nameMixHash hashes)[@decode LevelKind value]a=ArenaOK(h,a') /\
 lsStoreInternChecked(nameMixHash hashes)(arenaLists a)[@decode LevelKind value]=Some(h,arenaLists a') /\
 LsWF hashes(arenaLists a') /\
 physicalUniverseListView(heap final)result=Some[value] /\
 lsStoreView(arenaLists a')h=Some[@decode LevelKind value] /\
 lsStoreDerived(arenaLists a')h=lsDerOfView(nameMixHash hashes)(arenaLists a)[@decode LevelKind value] /\
 lsDenote(arenaLists a')h=Some[level] /\ ListStoreColumns(heap final)a' /\
 NameLevelInvariant(nStoreGraph(lNames(arenaLevels a')))(lStoreGraph(arenaLevels a'))(heap final) /\
 NStoreNumbersFit(lNames(arenaLevels a')) /\
 denoteMemoryUniverseList(lStoreGraph(arenaLevels a'))(heap final)
  (canonicalNameFuel(arenaLevels a'))(canonicalLevelFuel(arenaLevels a'))result=Some[level] /\
 (forall old,LsLive(arenaLists a)old -> lsDenote(arenaLists a')old=lsDenote(arenaLists a)old) /\
 arenaLevels a'=arenaLevels a /\ LsStep a a' /\ arenaMemos a'=arenaMemos a /\
 PoolOK(heap final) /\ NamePoolBounded(heap final) /\ UniverseListPoolBounded(heap final) /\
 CoreStackKept(heap s)(heap final).
Proof.
 Local Opaque U W.
 intros WF Pool NameBounds ListBounds Names Levels Columns Numbers ValueFit Live Run.
 destruct(ls_wf_levels hashes(arenaLists a)WF)as[rank LevelWF].
 assert(InputTotal:exists level,lDenote(arenaLevels a)(@decode LevelKind value)=Some level).
 { apply l_denote_live with(rank:=rank).
   - exact(l_wf_rank hashes(arenaLevels a)rank LevelWF).
   - exact Live. }
 destruct InputTotal as[level Input].
 pose proof(l_wf_leaf_flags hashes(arenaLevels a)rank LevelWF)as Leaves.
 pose proof(l_wf_name_level_invariant hashes(arenaLevels a)rank(heap s)LevelWF Names Levels)as Invariant.
 destruct(AguaLStrLs1ConcreteDenotation.loaded a(nameMixHash hashes)fuel s value values final level
  Pool NameBounds ListBounds Invariant Columns Numbers Leaves ValueFit Input Run)
 as(result & h & a' & Values & Fit & Decoded & Abstract & Checked & Physical & TypedView & Semantic &
  AfterColumns & AfterInvariant & AfterNumbers & AfterLeaves & Memory & OldSuccess & LevelFrame &
  Step & Memos & AfterPool & AfterNameBounds & AfterListBounds & Stack).
 assert(Valid:LsViewOK(arenaLists a)[@decode LevelKind value]).
 { intros c[Same|Impossible];[subst c;exact Live|contradiction]. }
 destruct(lsi_checked_spec hashes(arenaLists a)[@decode LevelKind value]h(arenaLists a')WF Valid Checked)
 as(AfterWF & View & Derived & Meaning & Total & OldView & OldMeaning & SameLevels & SameMode).
 exists level,result,h,a';repeat first[assumption|split].
Qed.

End AguaLArenaTypedLsInternWFState.
Print Assumptions AguaLArenaTypedLsInternWFState.intern_ls_node_wf_spec.
Print Assumptions AguaLArenaTypedLsInternWFState.str_ls1_loaded.
