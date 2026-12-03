(** Actual str_ls1 realizes typed list-table interning with its parameter
    bit computed from the incoming level. The abstract hash is universally
    quantified because the physical relation does not represent that field;
    it is not replaced by a dummy hash. This generalized source proof uses structural graph invariants in either
    scratch mode. Concrete LsStore.derOfView/AState composition and the full
    CoreRef obligations are separate. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaPool
 AguaLArenaNamePoolBounded AguaLArenaNameLevelInvariant AguaLArenaNameMemorySyntax
 AguaLArenaLevelSyntax AguaLArenaLevelFuelExtension AguaLArenaLevelMetadataEquations
 AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaUniverseListColumnStore
 AguaLArenaUniverseListPoolBounded AguaLArenaUniverseListSyntax AguaLArenaUniverseListKeys
 AguaLArenaUniverseListTables AguaLArenaUniverseListCheckedModel AguaLArenaUniverseListTypedIntern
 AguaLStrLs1CheckedOperation AguaLStrLs1InvariantMetadata AguaLInternLsPhysicalMeaning
 AguaLCoreGrowth AguaLStrLs1CoreGrowth AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaPool
 AguaLArenaNamePoolBounded AguaLArenaNameLevelInvariant AguaLArenaNameMemorySyntax
 AguaLArenaLevelSyntax AguaLArenaLevelFuelExtension AguaLArenaLevelMetadataEquations
 AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaUniverseListColumnStore
 AguaLArenaUniverseListPoolBounded AguaLArenaUniverseListSyntax AguaLArenaUniverseListKeys
 AguaLArenaUniverseListTables AguaLArenaUniverseListCheckedModel AguaLArenaUniverseListTypedIntern
 AguaLCoreGrowth.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLStrLs1InvariantOperation.

Theorem loaded names levels on persistent scratch fuel s value values final nameFuel levelFuel level hash:
 PoolOK(heap s)->NamePoolBounded(heap s)->UniverseListPoolBounded(heap s)->
 NameLevelInvariant names levels(heap s)->
 UniverseListColumns(heap s)on(lsTableWords persistent)(lsTableWords scratch)->
 denoteSyntaxLevel(denoteMemorySyntaxName(heap s)nameFuel)levels levelFuel value=Some level->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"str_ls1"[value]s=Ok(values,final)->
 exists result h persistent' scratch',values=[result] /\U result<hmodulus /\decode result=h /\
 typedListInternChecked[@decode LevelKind value](LevelDerived hash(syntaxHasParam level))
  on persistent scratch=Some(h,persistent',scratch') /\
 UniverseListColumns(heap final)on(lsTableWords persistent')(lsTableWords scratch') /\
 NameLevelInvariant names levels(heap final) /\
 denoteMemoryUniverseList levels(heap final)nameFuel levelFuel result=Some[level] /\
 CoreStackKept(heap s)(heap final).
Proof.
 Local Opaque U W typedListInternChecked.
 intros Pool NameBounds ListBounds Names Store Input Run.
 destruct(AguaLStrLs1InvariantMetadata.input_metadata names levels fuel s value values final nameFuel levelFuel level
  Pool NameBounds Names Input Run)as[Key Metadata].
 pose proof(AguaLStrLs1InvariantMetadata.after_names names levels fuel s value values final Pool NameBounds Names Run)as AfterNames.
 destruct(AguaLStrLs1CheckedOperation.loaded on(lsTableWords persistent)(lsTableWords scratch)fuel s value values final
  Pool ListBounds Store Run)as(result & h & physicalP & physicalS & Values & Decoded & Checked & AfterStore).
 rewrite Metadata in Checked.
 pose proof(typed_list_intern_checked_representation[@decode LevelKind value](LevelDerived hash(syntaxHasParam level))
  on persistent scratch)as Representation.
 rewrite Key in Representation;change(hpWord(LevelDerived hash(syntaxHasParam level)))with(boolWord(syntaxHasParam level))in Representation.
 rewrite Representation in Checked.
 destruct(typedListInternChecked[@decode LevelKind value](LevelDerived hash(syntaxHasParam level))on persistent scratch)
 as[[[typedHandle persistent']scratch']|]eqn:Typed;[|discriminate].
 cbn[option_map projectListInternResult]in Checked;injection Checked as Handle Persistent Scratch.
 subst typedHandle physicalP physicalS.
 set(graph:=UniverseListGraph(lsTableWords persistent)(lsTableWords scratch)on).
 destruct(AguaLInternLsPhysicalMeaning.str_ls1 graph fuel s value values final Pool ListBounds Store Run)
 as(graph' & physicalResult & PhysicalValues & Observed & PhysicalStore & Extend & PhysicalRead).
 assert(Same:physicalResult=result)by(congruence);subst physicalResult.
 assert(Fit:U result<hmodulus).
 { unfold physicalUniverseListView in PhysicalRead;destruct(U result<?hmodulus)eqn:Bound;[apply Z.ltb_lt;exact Bound|discriminate]. }
 exists result,h,persistent',scratch';split;[exact Values|split;[exact Fit|split;[exact Decoded|]]].
 split;[reflexivity|split;[exact AfterStore|split;[exact AfterNames|split]]].
 - unfold denoteMemoryUniverseList;rewrite PhysicalRead;cbn[readUniverseHandles].
   rewrite(memory_level_fuel_frame names levels(heap s)(heap final)nameFuel levelFuel nameFuel levelFuel
    (invariant_names _ _ _ Names)(invariant_names _ _ _ AfterNames)(Nat.le_refl _)(Nat.le_refl _)value level Input);reflexivity.
 - exact(AguaLStrLs1CoreGrowth.loaded graph fuel s value values final Pool ListBounds Store Run).
Qed.
End AguaLStrLs1InvariantOperation.
Print Assumptions AguaLStrLs1InvariantOperation.loaded.
