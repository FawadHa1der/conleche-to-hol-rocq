(** Concrete universe-list reads use the real CLevels counts, record
    offsets and lengths, and tagged pool words. No list reader is supplied. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaTable AguaLArenaPoolReadback AguaLArenaUniverseListGraph.
Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
 AguaLArenaPoolReadback AguaLArenaUniverseListGraph.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaUniverseListPhysical.
Definition universeListRecord m t i:=poolWords m(field(constructorSchema CLevels)m t i(W 0))(field(constructorSchema CLevels)m t i(W 1)).
Definition physicalUniverseListRecord m t i:=if U i<?U(count(constructorSchema CLevels)m t)then Some(universeListRecord m t i)else None.
Record UniverseListTierObserved(rows:universeListRows)m t:Prop:={
 universe_list_count:U(count(constructorSchema CLevels)m t)=Z.of_nat(List.length(nodes rows));
 universe_list_record:forall i key,nth_error(nodes rows)(Z.to_nat(U i))=Some key->universeListRecord m t i=key
}.
Definition UniverseListsObserved graph m:=
 negb(eqb(readWord m(tier0 1)(W 1))(W 0))=universeListsOpen graph /\
 UniverseListTierObserved(persistentUniverseLists graph)m(W 0) /\UniverseListTierObserved(scratchUniverseLists graph)m(W 1).
Definition physicalUniverseListView m h:=if U h<?hmodulus then let d:=@decode LevelsKind h in
 if(tier d=?0)||negb(eqb(readWord m(tier0 1)(W 1))(W 0))then
 if isWide d then None else if tag d=?0 then physicalUniverseListRecord m(W(tier d))(W(index d))else None else None else None.
End AguaLArenaUniverseListPhysical.
