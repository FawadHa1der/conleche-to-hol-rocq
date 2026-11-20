(** Physical universe-list entries decode to exactly the frontend level
    table list. Independent finite level/name budgets can be combined. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Frontend Syntax X64Words AguaL AguaLFrontDecodedIds AguaLFrontLevelMeaning
 AguaLFrontLevelTable AguaLFrontUniverseReadIds AguaLFrontUniverseReadModel
 AguaLArenaNameStores AguaLArenaNameMemorySyntax AguaLArenaLevelSyntax AguaLArenaLevelFuelExtension AguaLArenaUniverseListSyntax.
Import ListNotations X64Words AguaL AguaLFrontDecodedIds AguaLFrontLevelMeaning
 AguaLFrontLevelTable AguaLFrontUniverseReadIds AguaLFrontUniverseReadModel
 AguaLArenaNameStores AguaLArenaNameMemorySyntax AguaLArenaLevelSyntax AguaLArenaLevelFuelExtension AguaLArenaUniverseListSyntax.
Unset Implicit Arguments.
Module AguaLFrontUniverseReadMeaning.
Theorem universe_entries_decoded levels m handles values entries:
 DecodedIdTable(FrontLevelMeaning levels m)handles values->Forall(UniverseEntryBound handles)entries->
 exists us,table_get_list values(map universeEntryId entries)=Some us /\
 Forall2(FrontLevelMeaning levels m)(map snd entries)us.
Proof.
 intros Decoded Bound;induction Bound as[|[id value]rest[Read Fits]Bound IH].
 - exists[];split;[reflexivity|constructor].
 - destruct(decoded_ids_get Syntax.Level(FrontLevelMeaning levels m)handles values Decoded _ _ Read)as[u[Get Meaning]].
   destruct IH as[us[Reads Meanings]];exists(u::us);split.
   + cbn[table_get_list map];change(table_get values(universeEntryId(id,value)))with(table_get values(universeEntryId(id,value)))in Get.
     rewrite Get,Reads;reflexivity.
   + constructor;assumption.
Qed.
Theorem universe_levels_shared_fuel names levels m handles values:
 NameStores names m->Forall2(FrontLevelMeaning levels m)handles values->
 exists nf lf,readUniverseHandles(denoteSyntaxLevel(denoteMemorySyntaxName m nf)levels lf)handles=Some values.
Proof.
 intros Names Related;induction Related as[|h u hs us Meaning Related IH].
 - exists 0,0;reflexivity.
 - destruct Meaning as[nf[lf Read]];destruct IH as[nf'[lf' Reads]].
   exists(Nat.max nf nf'),(Nat.max lf lf');cbn[readUniverseHandles].
   rewrite(memory_level_fuel_frame names levels m m nf lf(Nat.max nf nf')(Nat.max lf lf')
    Names Names(Nat.le_max_l _ _)(Nat.le_max_l _ _)h u Read).
   rewrite(read_universe_handles_preserved _ _ hs us
    (memory_level_fuel_frame names levels m m nf' lf'(Nat.max nf nf')(Nat.max lf lf')Names Names(Nat.le_max_r _ _)(Nat.le_max_r _ _))Reads).
   reflexivity.
Qed.
Theorem universe_read_meaning names levels m handles values fuel cursor entries:
 NameStores names m->FrontLevelTable levels m handles values->universeReadFuel fuel m cursor=Some entries->
 exists us nf lf,table_get_list values(map universeEntryId entries)=Some us /\
 readUniverseHandles(denoteSyntaxLevel(denoteMemorySyntaxName m nf)levels lf)(map snd entries)=Some us.
Proof.
 intros Names[_[Table Decoded]]Run.
 destruct(universe_entries_decoded levels m handles values entries Decoded(universe_read_ids fuel m cursor entries handles Table Run))as[us[Get Meanings]].
 destruct(universe_levels_shared_fuel names levels m(map snd entries)us Names Meanings)as[nf[lf Read]].
 exists us,nf,lf;auto.
Qed.
End AguaLFrontUniverseReadMeaning.
Print Assumptions AguaLFrontUniverseReadMeaning.universe_read_meaning.
