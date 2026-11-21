(** Every collected physical entry is a defined frontend table lookup.
    This excludes invented default handles on missing source IDs. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import Frontend X64Words AguaL AguaLArenaMemoLayout AguaLFrontIdLookup
 AguaLFrontNatIds AguaLFrontSourceIds AguaLFrontParamReadModel.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLFrontIdLookup
 AguaLFrontNatIds AguaLFrontSourceIds AguaLFrontParamReadModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontParamReadIds.
Definition paramEntryId(entry:word*word):=wordId(fst entry).
Definition ParamEntryBound table(entry:word*word):=table_get table(paramEntryId entry)=Some(snd entry) /\U(snd entry)<4294967296.
Theorem param_read_emit m cursor ending id value:
 paramReadNext m cursor=Some(ParamReadEmit ending id value)->
 id<>W 18446744073709551615 /\frontIdLookup 64(W 70)(MemoSchema 72(W 64))m id=Some value.
Proof.
 unfold paramReadNext.
 repeat match goal with |-context[if ?b then _ else _]=>destruct b eqn:? end;try discriminate.
 destruct(frontIdLookup _ _ _ _ _)as[found|]eqn:Found;[|discriminate].
 intro Run;injection Run as Ending Id Value;subst ending id value.
 split;[apply eqb_false;assumption|exact Found].
Qed.
Theorem param_read_ids fuel m cursor entries handles:
 FrontSourceTable 64(W 70)(MemoSchema 72(W 64))m handles->
 paramReadFuel fuel m cursor=Some entries->Forall(ParamEntryBound handles)entries.
Proof.
 intro Table;revert cursor entries;induction fuel as[|fuel IH];intros cursor entries Run;[discriminate|].
 cbn[paramReadFuel]in Run;destruct(paramReadNext m cursor)as[[|next|next id value]|]eqn:Next;try discriminate.
 - injection Run as Entries;subst entries;constructor.
 - eapply IH;exact Run.
 - destruct(paramReadFuel fuel m next)as[rest|]eqn:Rest;[|discriminate].
   injection Run as Entries;subst entries;constructor;[|eapply IH;exact Rest].
   destruct(param_read_emit m cursor next id value Next)as[Allowed Found].
   exact(front_id_lookup_sound 64(W 70)(MemoSchema 72(W 64))m(fun i=>table_get handles(wordId i))id value Table Allowed Found).
Qed.
Theorem param_entries_table handles entries:
 Forall(ParamEntryBound handles)entries->table_get_list handles(map paramEntryId entries)=Some(map snd entries).
Proof.
 intro Bound;induction Bound as[|[id value]rest[Read Fits]Bound IH];[reflexivity|].
 cbn[table_get_list map];cbn[ParamEntryBound paramEntryId fst snd]in Read;rewrite Read,IH;reflexivity.
Qed.
Theorem param_read_table fuel m cursor entries handles:
 FrontSourceTable 64(W 70)(MemoSchema 72(W 64))m handles->
 paramReadFuel fuel m cursor=Some entries->table_get_list handles(map paramEntryId entries)=Some(map snd entries).
Proof. intros Table Run;apply param_entries_table;eapply param_read_ids;eassumption. Qed.
End AguaLFrontParamReadIds.
Print Assumptions AguaLFrontParamReadIds.param_read_table.
