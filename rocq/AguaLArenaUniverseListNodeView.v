(** The actual ls_node bit masks agree with successful physical list views;
    its returned offset/length therefore reads exactly the observed sequence. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaHandleFields AguaLArenaHandleWords AguaLArenaHandleNarrowEta
 AguaLArenaHandleNarrowRead AguaLArenaLevelColumnCode AguaLArenaSchema AguaLArenaSchemas AguaLArenaPoolReadback
 AguaLArenaUniverseListPhysical AguaLArenaUniverseListNodeCode AguaLArenaUniverseListNodeRead.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaHandleFields AguaLArenaHandleWords AguaLArenaHandleNarrowEta
 AguaLArenaHandleNarrowRead AguaLArenaLevelColumnCode AguaLArenaSchema AguaLArenaSchemas AguaLArenaPoolReadback
 AguaLArenaUniverseListPhysical AguaLArenaUniverseListNodeCode AguaLArenaUniverseListNodeRead.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaUniverseListNodeView.
Local Opaque U W decode.
Theorem universe_list_view_fields m h key:physicalUniverseListView m h=Some key->
 poolWords m(field(constructorSchema CLevels)m(handleTierWord h)(handleIndexWord h)(W 0))
 (field(constructorSchema CLevels)m(handleTierWord h)(handleIndexWord h)(W 1))=key.
Proof.
 unfold physicalUniverseListView;destruct(U h<?hmodulus)eqn:Fit;[|discriminate].
 destruct((tier(@decode LevelsKind h)=?0)||negb(eqb(readWord m(tier0 1)(W 1))(W 0)));[|discriminate].
 destruct(isWide(@decode LevelsKind h))eqn:Shape;[discriminate|].
 destruct(tag(@decode LevelsKind h)=?0);[|discriminate].
 unfold physicalUniverseListRecord;destruct(U(W(index(@decode LevelsKind h)))<?U(count(constructorSchema CLevels)m(W(tier(@decode LevelsKind h)))));[|discriminate].
 intro View;injection View as Record.
 apply Z.ltb_lt in Fit;pose proof(narrow_word_eta LevelsKind h Fit Shape)as Eta.
 destruct(narrow_field_bounds LevelsKind(decode h)Shape)as[G[T I]].
 assert(GW:U(W(tag(@decode LevelsKind h)))<16)by(rewrite U_W,Z.mod_small;unfold wordModulus;lia).
 assert(TW:U(W(tier(@decode LevelsKind h)))<2)by(rewrite U_W,Z.mod_small;unfold wordModulus;lia).
 assert(IW:U(W(index(@decode LevelsKind h)))<67108864)by(rewrite U_W,Z.mod_small;unfold wordModulus;lia).
 assert(Tier:handleTierWord h=W(tier(@decode LevelsKind h))).
 { rewrite <-Eta at 1;apply narrow_tier_reader;assumption. }
 assert(Index:handleIndexWord h=W(index(@decode LevelsKind h))).
 { rewrite <-Eta at 1;apply narrow_index_reader;assumption. }
 rewrite Tier,Index;exact Record.
Qed.
Theorem universe_list_node_words p name table fuel s h key values final:
 physicalUniverseListView(heap s)h=Some key->lookup p name=Some(exactUniverseListNode table)->
 invoke p(exec p fuel)name[h]s=Ok(values,final)->final=s /\
 exists o l,values=[o;l] /\poolWords(heap s)o l=key.
Proof.
 intros View Lookup Run;destruct(universe_list_node_invoke p name table fuel s h values final Lookup Run)as[Final Values].
 split;[exact Final|];eexists; eexists;split;[exact Values|apply universe_list_view_fields;exact View].
Qed.
End AguaLArenaUniverseListNodeView.
Print Assumptions AguaLArenaUniverseListNodeView.universe_list_node_words.
