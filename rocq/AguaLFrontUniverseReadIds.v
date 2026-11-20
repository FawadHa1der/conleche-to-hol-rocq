(** Every collected physical entry is a defined frontend table lookup.
    This excludes invented default handles on missing source IDs. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import Frontend X64Words AguaL AguaLArenaMemoLayout AguaLFrontIdLookup
 AguaLFrontNatIds AguaLFrontSourceIds AguaLFrontUniverseReadModel.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLFrontIdLookup
 AguaLFrontNatIds AguaLFrontSourceIds AguaLFrontUniverseReadModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUniverseReadIds.
Definition universeEntryId(entry:word*word):=wordId(fst entry).
Definition UniverseEntryBound table(entry:word*word):=table_get table(universeEntryId entry)=Some(snd entry) /\U(snd entry)<4294967296.
Theorem universe_read_emit m cursor ending id value:
 universeReadNext m cursor=Some(UniverseReadEmit ending id value)->
 id<>W 18446744073709551615 /\frontIdLookup 65(W 71)(MemoSchema 73(W 66))m id=Some value.
Proof.
 unfold universeReadNext.
 repeat match goal with |-context[if ?b then _ else _]=>destruct b eqn:? end;try discriminate.
 destruct(frontIdLookup _ _ _ _ _)as[found|]eqn:Found;[|discriminate].
 intro Run;injection Run as Ending Id Value;subst ending id value.
 split;[apply eqb_false;assumption|exact Found].
Qed.
Theorem universe_read_ids fuel m cursor entries handles:
 FrontSourceTable 65(W 71)(MemoSchema 73(W 66))m handles->
 universeReadFuel fuel m cursor=Some entries->Forall(UniverseEntryBound handles)entries.
Proof.
 intro Table;revert cursor entries;induction fuel as[|fuel IH];intros cursor entries Run;[discriminate|].
 cbn[universeReadFuel]in Run;destruct(universeReadNext m cursor)as[[|next|next id value]|]eqn:Next;try discriminate.
 - injection Run as Entries;subst entries;constructor.
 - eapply IH;exact Run.
 - destruct(universeReadFuel fuel m next)as[rest|]eqn:Rest;[|discriminate].
   injection Run as Entries;subst entries;constructor;[|eapply IH;exact Rest].
   destruct(universe_read_emit m cursor next id value Next)as[Allowed Found].
   exact(front_id_lookup_sound 65(W 71)(MemoSchema 73(W 66))m(fun i=>table_get handles(wordId i))id value Table Allowed Found).
Qed.
Theorem universe_entries_table handles entries:
 Forall(UniverseEntryBound handles)entries->table_get_list handles(map universeEntryId entries)=Some(map snd entries).
Proof.
 intro Bound;induction Bound as[|[id value]rest[Read Fits]Bound IH];[reflexivity|].
 cbn[table_get_list map];cbn[UniverseEntryBound universeEntryId fst snd]in Read;rewrite Read,IH;reflexivity.
Qed.
Theorem universe_read_table fuel m cursor entries handles:
 FrontSourceTable 65(W 71)(MemoSchema 73(W 66))m handles->
 universeReadFuel fuel m cursor=Some entries->table_get_list handles(map universeEntryId entries)=Some(map snd entries).
Proof. intros Table Run;apply universe_entries_table;eapply universe_read_ids;eassumption. Qed.
End AguaLFrontUniverseReadIds.
Print Assumptions AguaLFrontUniverseReadIds.universe_read_table.
