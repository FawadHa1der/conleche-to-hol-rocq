(** Actual pinned str_ls1 execution composed with concrete canonical
    ConRon NStore/LStore/LsStore denotation. The input is denoted by the real
    nested LStore at its canonical fuel. Each parameter reads that store's
    actual NStore at its own canonical fuel. No arbitrary successful fuel is
    shortened, and no name/level denotation oracle is supplied.

    The returned physical singleton view is derived from the actual source
    execution. Together with the proved post-state columns it identifies the
    concrete typed list view; checked interning's raw cons hits are never
    assumed correct. The concrete output denotation then follows through
    ls_denote_intern_checked_physical_singleton, with the nested stores and
    their canonical fuels unchanged exactly.

    This remains a CoreRef component, not the full checker theorem. The
    explicit preconditions are physical pool bounds, the concrete name/level
    representation and local graph invariant, list columns, representable
    numeric-name payloads, and actual leaf-column constraints. Establishing
    these for all reachable states, full store WF/ranks and totality, source
    String validity, abstract hash realization, existing-hit metadata,
    remaining CoreS fields, and native/x64 execution are not claimed here.
    The memory denotation reads real list/name storage and uses the projected
    level graph, as in the previously established readback interfaces. *)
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
 AguaLCoreGrowth AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaPool
 AguaLArenaNamePoolBounded AguaLArenaNameLevelInvariant AguaLArenaNameMemorySyntax
 AguaLArenaLevelSyntax AguaLArenaUniverseListPhysical AguaLArenaUniverseListPoolBounded
 AguaLArenaUniverseListSyntax AguaLArenaUniverseListKeys AguaLArenaUniverseListTables
 AguaLArenaUniverseListColumnStore AguaLArenaTypedNameLevelStore AguaLArenaTypedLsStore
 AguaLArenaTypedExprStore AguaLArenaTypedState AguaLArenaTypedNameProjection
 AguaLArenaTypedLevelProjection AguaLArenaTypedLevelDenotation
 AguaLArenaTypedStoreProjection AguaLArenaTypedLsDenotation
 AguaLStrLs1ArenaOperation AguaLCoreGrowth.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLStrLs1ConcreteDenotation.

(** Transparent projections of the actual AState, not substitute frames. *)
Definition arenaLists (a:AState) : LsStore := eLists(arenaStore a).
Definition arenaLevels (a:AState) : LStore := lsLevels(arenaLists a).

Theorem input_memory a m value :
 NameLevelInvariant(nStoreGraph(lNames(arenaLevels a)))(lStoreGraph(arenaLevels a))m ->
 NStoreNumbersFit(lNames(arenaLevels a)) -> U value<hmodulus ->
 canonicalMemoryLevelReader(arenaLevels a)m value=
 lDenote(arenaLevels a)(@decode LevelKind value).
Proof.
 intros Invariant Numbers Fit;apply l_store_denote_memory_word;
 [exact Numbers|exact(invariant_names _ _ _ Invariant)|exact Fit].
Qed.

Theorem input_memory_encoded a m h :
 NameLevelInvariant(nStoreGraph(lNames(arenaLevels a)))(lStoreGraph(arenaLevels a))m ->
 NStoreNumbersFit(lNames(arenaLevels a)) ->
 canonicalMemoryLevelReader(arenaLevels a)m(encode h)=lDenote(arenaLevels a)h.
Proof.
 intros Invariant Numbers;rewrite(input_memory a m(encode h)Invariant Numbers(encoded_handle_fit LevelKind h)),
  decode_encode;reflexivity.
Qed.

Theorem arena_intern_checked mixHash key a h a' :
 internLsNode mixHash key a=ArenaOK(h,a') ->
 lsStoreInternChecked mixHash(arenaLists a)key=Some(h,arenaLists a').
Proof.
 unfold arenaLists;rewrite intern_ls_node_checked.
 destruct(lsStoreInternChecked mixHash(eLists(arenaStore a))key)as[[returned lss]|]eqn:Checked;
 [|discriminate].
 intro Run;injection Run as Handle State;subst h a';reflexivity.
Qed.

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
 CoreStackKept(heap s)(heap final).
Proof.
 Local Opaque U W.
 intros Pool NameBounds ListBounds Invariant Columns Numbers Leaves ValueFit Input Run.
 assert(MemoryInput:canonicalMemoryLevelReader(arenaLevels a)(heap s)value=Some level).
 { rewrite(input_memory a(heap s)value Invariant Numbers ValueFit);exact Input. }
 destruct(AguaLStrLs1ArenaState.loaded
  (nStoreGraph(lNames(arenaLevels a)))(lStoreGraph(arenaLevels a))
  a mixHash fuel s value values final(canonicalNameFuel(arenaLevels a))(canonicalLevelFuel(arenaLevels a))level
  Pool NameBounds ListBounds Invariant Columns eq_refl Leaves MemoryInput Run)
 as(result & h & a' & Values & Fit & Decoded & Abstract & AfterColumns & AfterInvariant & Read &
  Step & Memos & AfterProjection & AfterLeaves & AfterPool & AfterNameBounds & AfterListBounds & Stack).
 assert(Checked:lsStoreInternChecked mixHash(arenaLists a)[@decode LevelKind value]=Some(h,arenaLists a')).
 { apply arena_intern_checked;exact Abstract. }
 assert(Levels:arenaLevels a'=arenaLevels a).
 { exact(stepLevels a a' Step). }

 (** This is derived from the actual execution, not added as a premise. *)
 destruct(AguaLInternLsPhysicalMeaning.str_ls1(lsStoreGraph(arenaLists a))fuel s value values final
  Pool ListBounds Columns Run)
 as(physicalGraph & physicalResult & PhysicalValues & Observed & PhysicalColumns & Extended & PhysicalView).
 assert(Same:physicalResult=result)by congruence;subst physicalResult.
 assert(Encoded:encode h=result).
 { rewrite <-Decoded;apply encode_decode;exact Fit. }
 assert(EncodedView:physicalUniverseListView(heap final)(encode h)=Some[encode(@decode LevelKind value)]).
 { rewrite Encoded,(encode_decode LevelKind value ValueFit);exact PhysicalView. }
 assert(TypedView:lsStoreView(arenaLists a')h=Some[@decode LevelKind value]).
 { apply(proj1(ls_store_columns_view_some(arenaLists a')(heap final)h[@decode LevelKind value]AfterColumns)).
   exact EncodedView. }
 pose proof(ls_denote_intern_checked_physical_singleton mixHash(arenaLists a)(@decode LevelKind value)
  h(arenaLists a')(heap final)Checked AfterColumns EncodedView)as Semantic.
 change(lsDenote(arenaLists a')h=
  option_map(fun u=>[u])(lDenote(arenaLevels a)(@decode LevelKind value)))in Semantic.
 rewrite Input in Semantic;cbn[option_map]in Semantic.

 assert(ConcreteInvariant:NameLevelInvariant(nStoreGraph(lNames(arenaLevels a')))
  (lStoreGraph(arenaLevels a'))(heap final)).
 { rewrite Levels;exact AfterInvariant. }
 assert(AfterNumbers:NStoreNumbersFit(lNames(arenaLevels a'))).
 { rewrite Levels;exact Numbers. }
 assert(CanonicalRead:denoteMemoryUniverseList(lStoreGraph(arenaLevels a'))(heap final)
  (canonicalNameFuel(arenaLevels a'))(canonicalLevelFuel(arenaLevels a'))result=Some[level]).
 { rewrite Levels;exact Read. }
 assert(Preserve:forall old oldValues,lsDenote(arenaLists a)old=Some oldValues ->
  lsDenote(arenaLists a')old=Some oldValues).
 { intros old oldValues Old;exact(ls_denote_intern_checked_preserves mixHash(arenaLists a)
    [@decode LevelKind value]h(arenaLists a')old oldValues Checked Old). }
 exists result,h,a';repeat first[assumption|split].
Qed.

End AguaLStrLs1ConcreteDenotation.
Print Assumptions AguaLStrLs1ConcreteDenotation.input_memory.
Print Assumptions AguaLStrLs1ConcreteDenotation.input_memory_encoded.
Print Assumptions AguaLStrLs1ConcreteDenotation.arena_intern_checked.
Print Assumptions AguaLStrLs1ConcreteDenotation.loaded.
