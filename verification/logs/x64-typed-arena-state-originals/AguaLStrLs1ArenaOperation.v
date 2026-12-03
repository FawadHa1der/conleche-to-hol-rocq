(** Actual str_ls1 refines the concrete AState operation internLsNode with
    LsStore.derOfView computed from the nested full level store. The explicit
    LevelFlag premise is the relevant projection of the level-store semantic
    invariant; this theorem does not pretend to establish that invariant for
    arbitrary stored derived columns. It is not yet the complete CoreRef
    theorem, and does not certify existing hit metadata or runtime mixHash. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaPool
 AguaLArenaNamePoolBounded AguaLArenaNameLevelState AguaLArenaNameMemorySyntax
 AguaLArenaLevelSyntax AguaLArenaLevelMetadataEquations
 AguaLArenaUniverseListColumnStore AguaLArenaUniverseListPoolBounded
 AguaLArenaUniverseListSyntax AguaLArenaUniverseListKeys AguaLArenaUniverseListTables
 AguaLArenaUniverseListTypedIntern AguaLArenaTypedNameLevelStore AguaLArenaTypedLsStore
 AguaLArenaTypedExprStore AguaLArenaTypedCoreState AguaLArenaTypedState
 AguaLStrLs1TypedOperation AguaLCoreGrowth AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaPool
 AguaLArenaNamePoolBounded AguaLArenaNameLevelState AguaLArenaNameMemorySyntax
 AguaLArenaLevelSyntax AguaLArenaLevelMetadataEquations
 AguaLArenaUniverseListColumnStore AguaLArenaUniverseListPoolBounded
 AguaLArenaUniverseListSyntax AguaLArenaUniverseListKeys AguaLArenaUniverseListTables
 AguaLArenaUniverseListTypedIntern AguaLArenaTypedNameLevelStore AguaLArenaTypedLsStore
 AguaLArenaTypedExprStore AguaLArenaTypedCoreState AguaLArenaTypedState AguaLCoreGrowth.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLStrLs1ArenaOperation.

Definition ListStoreColumns m a :=
 let lss:=eLists(arenaStore a) in
 UniverseListColumns m (lsScratchOn lss)(lsTableWords(lsPers lss))(lsTableWords(lsScr lss)).

Theorem loaded names levels a mixHash fuel s value values final nameFuel levelFuel level:
 PoolOK(heap s)->NamePoolBounded(heap s)->UniverseListPoolBounded(heap s)->
 NameLevelState names levels(heap s)->ListStoreColumns(heap s)a->
 denoteSyntaxLevel(denoteMemorySyntaxName(heap s)nameFuel)levels levelFuel value=Some level->
 levelHasParameter(lStoreDerived(lsLevels(eLists(arenaStore a)))(@decode LevelKind value))=
  syntaxHasParam level->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"str_ls1"[value]s=Ok(values,final)->
 exists result h a', values=[result] /\ U result<hmodulus /\ decode result=h /\
 internLsNode mixHash[@decode LevelKind value]a=ArenaOK(h,a') /\
 ListStoreColumns(heap final)a' /\ NameLevelState names levels(heap final) /\
 denoteMemoryUniverseList levels(heap final)nameFuel levelFuel result=Some[level] /\
 arenaMemos a'=arenaMemos a /\ arenaCaches a'=arenaCaches a /\ arenaPins a'=arenaPins a /\
 ePers(arenaStore a')=ePers(arenaStore a) /\ eScr(arenaStore a')=eScr(arenaStore a) /\
 eScratchOn(arenaStore a')=eScratchOn(arenaStore a) /\
 lsLevels(eLists(arenaStore a'))=lsLevels(eLists(arenaStore a)) /\
 lsScratchOn(eLists(arenaStore a'))=lsScratchOn(eLists(arenaStore a)) /\
 LsStep a a' /\
 CoreStackKept(heap s)(heap final).
Proof.
 Local Opaque U W typedListInternChecked.
 intros Pool NameBounds ListBounds Names Columns Input LevelFlag Run.
 set(lss:=eLists(arenaStore a)).
 set(hash:=mixHash(levelHash(lStoreDerived(lsLevels lss)(@decode LevelKind value)))(W 13)).
 assert(Der:lsDerOfView mixHash lss [@decode LevelKind value]=LevelDerived hash(syntaxHasParam level)).
 { rewrite ls_der_of_view_singleton;unfold lss;rewrite LevelFlag;reflexivity. }
 destruct(AguaLStrLs1TypedOperation.loaded names levels (lsScratchOn lss)(lsPers lss)(lsScr lss)
  fuel s value values final nameFuel levelFuel level hash Pool NameBounds ListBounds Names Columns Input Run)
 as(result & h & p & q & Values & Fit & Decoded & Typed & AfterColumns & AfterNames & Read & Stack).
 set(lss':=withLsTables lss p q).
 assert(Checked:lsStoreInternChecked mixHash lss [@decode LevelKind value]=Some(h,lss')).
 { rewrite ls_store_intern_checked_tables,Der,Typed;reflexivity. }
 pose proof(intern_ls_node_success mixHash [@decode LevelKind value] a h lss' Checked)as Abstract.
 pose proof(intern_ls_node_fields mixHash [@decode LevelKind value] a h (withArenaLists a lss') Abstract)as Fields.
 pose proof(intern_ls_node_step mixHash [@decode LevelKind value] a h (withArenaLists a lss') Abstract)as Step.
 exists result,h,(withArenaLists a lss').
 split;[exact Values|split;[exact Fit|split;[exact Decoded|split;[exact Abstract|]]]].
 split;[exact AfterColumns|split;[exact AfterNames|split;[exact Read|]]].
 destruct Fields as[Memos & Caches & Pins & Pers & Scr & On & Levels & LsOn].
 tauto.
Qed.

End AguaLStrLs1ArenaOperation.
Print Assumptions AguaLStrLs1ArenaOperation.loaded.
