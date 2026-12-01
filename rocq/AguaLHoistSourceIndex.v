(** Canonical persistent name handles make the actual first-binding memo
    update exactly SourceHoistIndex.addFirst, rather than a supplied result. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax SourceHoistIndex X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaNameGraph
 AguaLArenaNameStores AguaLArenaNameMemorySyntax AguaLArenaNamePhysicalView AguaLArenaMemoRelation
 AguaLFrontNameMeaning AguaLFrontNameReadbackView AguaLFrontPersistentNameEquality AguaLDeclNameSequence
 AguaLFrontTableOverwrite AguaLHoistIndexGet AguaLHoistIndexInsert.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaNameGraph
 AguaLArenaNameStores AguaLArenaNameMemorySyntax AguaLArenaNamePhysicalView AguaLArenaMemoRelation
 AguaLFrontNameMeaning AguaLFrontNameReadbackView AguaLFrontPersistentNameEquality AguaLDeclNameSequence
 AguaLFrontTableOverwrite AguaLHoistIndexGet AguaLHoistIndexInsert.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistSourceIndex.
Definition indexWord(position:nat):=W(Z.of_nat(Datatypes.S position)).
Definition IndexMeaning m(table:word->option word)(index:SourceHoistIndex.Index):=
 forall key name,FrontNameMeaning m key name->table key=option_map indexWord(SourceHoistIndex.get index name).
Local Opaque U W eqb.
Theorem name_allowed m key name:FrontNameMeaning m key name->key<>tombstone.
Proof.
 intro Meaning;destruct(name_readback_view m key name Meaning)as[node[View Payload]].
 unfold physicalNameView in View;destruct(U key<?hmodulus)eqn:Small;[|discriminate];apply Z.ltb_lt in Small.
 intro Same;subst key;change(18446744073709551615<4294967296)in Small;lia.
Qed.
Theorem empty m:IndexMeaning m(fun _=>None)[].
Proof. intros key name Meaning;reflexivity. Qed.
Theorem position_word position index:U position=Z.of_nat index->add position(W 1)=indexWord index.
Proof.
 intro Position;unfold add,indexWord;rewrite Position,U_W;change(W(Z.of_nat index+1)=W(Z.of_nat(Datatypes.S index))).
 rewrite Nat2Z.inj_succ;f_equal;lia.
Qed.
Theorem insert_meaning graph m table index key name position sourcePosition:
 NameStores graph m->nameScratchOpen graph=false->FrontNameMeaning m key name->IndexMeaning m table index->
 U position=Z.of_nat sourcePosition->
 IndexMeaning m(insertFirst table key(add position(W 1)))(SourceHoistIndex.addFirst index name sourcePosition).
Proof.
 intros Stores Closed Key Before Position query queryName Query.
 pose proof(Before key name Key)as Current.
 unfold insertFirst,SourceHoistIndex.addFirst;destruct(SourceHoistIndex.get index name)as[old|]eqn:Found;cbn[option_map]in Current;rewrite Current.
 - exact(Before query queryName Query).
 - unfold bindFront;cbn[SourceHoistIndex.get].
   rewrite(comparison graph m query key queryName name Stores Closed Query Key),source_name_equal_sym.
   destruct(Syntax.Name_eqb name queryName);[rewrite(position_word position sourcePosition Position);reflexivity|exact(Before query queryName Query)].
Qed.
Theorem same_names graph m final:
 NameStores graph m->NameStores graph final->forall key name,FrontNameMeaning m key name<->FrontNameMeaning final key name.
Proof.
 intros Before After key name;split;intros[fuel Read];exists fuel.
 - rewrite(name_memory_syntax_readback graph final fuel key After).
   rewrite(name_memory_syntax_readback graph m fuel key Before)in Read;exact Read.
 - rewrite(name_memory_syntax_readback graph m fuel key Before).
   rewrite(name_memory_syntax_readback graph final fuel key After)in Read;exact Read.
Qed.
Theorem frame graph m final table index:
 NameStores graph m->NameStores graph final->IndexMeaning m table index->IndexMeaning final table index.
Proof. intros Before After Meaning key name Read;apply Meaning;apply(same_names graph m final Before After key name);exact Read. Qed.
Theorem lookup_meaning m table index key name:
 IndexMeaning m table index->FrontNameMeaning m key name->
 indexResult table key=match SourceHoistIndex.get index name with None=>W 0|Some position=>indexWord position end.
Proof. intros Meaning Read;unfold indexResult;rewrite(Meaning key name Read);destruct(SourceHoistIndex.get index name);reflexivity. Qed.
End AguaLHoistSourceIndex.
Print Assumptions AguaLHoistSourceIndex.insert_meaning.
