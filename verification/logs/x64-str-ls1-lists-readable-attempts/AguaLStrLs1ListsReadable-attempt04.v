(** Physical counterpart of upstream StoreDen.LsAll: every valid list
    handle has a concrete name/level readback. Actual str_ls1 preserves it
    when its input level reads back. No post-state decoder is assumed. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLArenaPoolReadback
 AguaLArenaNamePoolBounded AguaLArenaNameLevelState AguaLArenaNameMemorySyntax
 AguaLArenaLevelSyntax AguaLArenaLevelFuelExtension AguaLArenaUniverseListGraph
 AguaLArenaUniverseListPhysical AguaLArenaUniverseListReadback AguaLArenaUniverseListRelation
 AguaLArenaUniverseListColumnStore AguaLArenaUniverseListPoolBounded AguaLArenaUniverseListSyntax
 AguaLArenaUniverseListReadModel AguaLArenaUniverseListInternModel
 AguaLFrontStringStateFrame AguaLFrontUniverseListStoreFrame AguaLFrontUniverseListMemoryFrame
 AguaLStrLs1Pool AguaLStrLs1Execution AguaLUniverseListInternOrigins
 AguaCheckerSourceProgram AguaCheckerSourceData AguaCheckerFrontUniverseListIntern AguaCheckerFrontUniverseListArena.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLArenaPoolReadback
 AguaLArenaNamePoolBounded AguaLArenaNameLevelState AguaLArenaNameMemorySyntax
 AguaLArenaLevelSyntax AguaLArenaLevelFuelExtension AguaLArenaUniverseListGraph
 AguaLArenaUniverseListPhysical AguaLArenaUniverseListReadback AguaLArenaUniverseListRelation
 AguaLArenaUniverseListColumnStore AguaLArenaUniverseListPoolBounded AguaLArenaUniverseListSyntax
 AguaLArenaUniverseListReadModel AguaLArenaUniverseListInternModel
 AguaLFrontStringStateFrame AguaLFrontUniverseListStoreFrame AguaLFrontUniverseListMemoryFrame
 AguaLStrLs1Pool AguaLStrLs1Execution.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLStrLs1ListsReadable.
Definition AllListsReadable levels m:=forall h words,
 physicalUniverseListView m h=Some words->
 exists nf lf values,denoteMemoryUniverseList levels m nf lf h=Some values.

Theorem intern_origins lists fuel s offset length values final:
 UniverseListColumns(heap s)(universeListsOpen lists)(persistentUniverseLists lists)(scratchUniverseLists lists)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_ls"[offset;length]s=Ok(values,final)->
 forall h words,physicalUniverseListView(heap final)h=Some words->
 physicalUniverseListView(heap s)h=Some words \/words=poolWords(heap s)offset length.
Proof.
 intros Store Run.
 destruct(checker_intern_ls_storage fuel s offset length(universeListsOpen lists)
  (persistentUniverseLists lists)(scratchUniverseLists lists)values final Store Run)
 as[Locals[result[Values Post]]].
 pose proof(AguaLUniverseListInternOrigins.view_origin lists(poolWords(heap s)offset length)
  (universeListParam AguaCheckerSourceData0000(heap s)offset length))as Origins.
 destruct(universeListInternModel(poolWords(heap s)offset length)
  (universeListParam AguaCheckerSourceData0000(heap s)offset length)(universeListsOpen lists)
  (persistentUniverseLists lists)(scratchUniverseLists lists))as[[handle persistent]scratch].
 destruct Post as[Decoded After].
 pose proof(universe_list_store_observed(UniverseListGraph persistent scratch(universeListsOpen lists))
  (heap final)(proj1 After))as Observed.
 intros h words View;rewrite(universe_list_view_readback _ _ _ Observed)in View.
 destruct(Origins h words View)as[Old|New];[left|right;exact New].
 rewrite(universe_list_view_readback lists(heap s)h(universe_list_store_observed lists(heap s)(proj1 Store)));exact Old.
Qed.

Theorem origins lists fuel s value values final:
 PoolOK(heap s)->UniverseListPoolBounded(heap s)->
 UniverseListColumns(heap s)(universeListsOpen lists)(persistentUniverseLists lists)(scratchUniverseLists lists)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"str_ls1"[value]s=Ok(values,final)->
 forall h words,physicalUniverseListView(heap final)h=Some words->
 physicalUniverseListView(heap s)h=Some words \/words=[value].
Proof.
 intros Pool Bounds Store Run.
 destruct(AguaLStrLs1Execution.loaded fuel s value values final Pool Run)
 as(k & returned & called & Fuel & Call & Values & Heap & AppendedPool & Prefix & Word & Top).
 pose proof(universe_list_columns_pool_frame _ _ _ _ _(AguaLStrLs1Pool.frame(heap s)value)Prefix Bounds Store)as AppendedStore.
 intros h words View;rewrite Heap in View.
 destruct(intern_origins lists k(ready(State(heap s)(localsInit[value])))(poolTop(heap s))(W (BinNums.Zpos BinNums.xH))
  returned called AppendedStore Call h words View)as[Old|New].
 - left;change(physicalUniverseListView(pushed(heap s)value)h=Some words)in Old.
   rewrite(universe_list_view_readback lists(pushed(heap s)value)h
    (universe_list_store_observed lists(pushed(heap s)value)(proj1 AppendedStore)))in Old.
   rewrite(universe_list_view_readback lists(heap s)h(universe_list_store_observed lists(heap s)(proj1 Store)));exact Old.
 - right;change(words=[poolRead(pushed(heap s)value)(add(poolTop(heap s))(W BinNums.Z0))])in New.
   rewrite add_zero,Word in New;exact New.
Qed.

Theorem loaded names levels lists fuel s value values final nf lf level:
 PoolOK(heap s)->NamePoolBounded(heap s)->UniverseListPoolBounded(heap s)->NameLevelState names levels(heap s)->
 UniverseListColumns(heap s)(universeListsOpen lists)(persistentUniverseLists lists)(scratchUniverseLists lists)->
 AllListsReadable levels(heap s)->
 denoteSyntaxLevel(denoteMemorySyntaxName(heap s)nf)levels lf value=Some level->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"str_ls1"[value]s=Ok(values,final)->
 AllListsReadable levels(heap final).
Proof.
 intros Pool NameBounds ListBounds Names Store Before Input Run.
 destruct(AguaLStrLs1Execution.loaded fuel s value values final Pool Run)
 as(k & returned & called & Fuel & Call & Values & Heap & AppendedPool & Prefix & Word & Top).
 pose proof(string_shared_state_frame names levels(heap s)(pushed(heap s)value)
  (AguaLStrLs1Pool.frame(heap s)value)Prefix NameBounds Names)as AppendedNames.
 pose proof(checker_intern_ls_constructor_frame k(ready(State(heap s)(localsInit[value])))
  (poolTop(heap s))(W (BinNums.Zpos BinNums.xH))returned called Call)as Frame.
 assert(AfterNames:NameLevelState names levels(heap final)).
 { rewrite Heap;exact(universe_list_extra_name_level_state names levels _ _ Frame AppendedNames). }
 intros h words View;destruct(origins lists fuel s value values final Pool ListBounds Store Run h words View)as[Old|New].
 - destruct(Before h words Old)as[nameFuel[levelFuel[decoded Read]]].
   exists nameFuel,levelFuel,decoded;unfold denoteMemoryUniverseList in *;rewrite Old in Read;rewrite View.
   apply read_universe_handles_preserved with(before:=denoteSyntaxLevel(denoteMemorySyntaxName(heap s)nameFuel)levels levelFuel).
   + exact(memory_level_fuel_frame names levels(heap s)(heap final)nameFuel levelFuel nameFuel levelFuel
      (state_names _ _ _ Names)(state_names _ _ _ AfterNames)(Nat.le_refl _)(Nat.le_refl _)).
   + exact Read.
 - exists nf,lf,[level];unfold denoteMemoryUniverseList;rewrite View,New;cbn[readUniverseHandles].
   rewrite(memory_level_fuel_frame names levels(heap s)(heap final)nf lf nf lf
    (state_names _ _ _ Names)(state_names _ _ _ AfterNames)(Nat.le_refl _)(Nat.le_refl _)value level Input);reflexivity.
Qed.
End AguaLStrLs1ListsReadable.
Print Assumptions AguaLStrLs1ListsReadable.intern_origins.
Print Assumptions AguaLStrLs1ListsReadable.origins.
Print Assumptions AguaLStrLs1ListsReadable.loaded.
