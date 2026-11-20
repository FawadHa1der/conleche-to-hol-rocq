(** Canonical list handles recover their stored sequence, and appending rows
    preserves all existing list views across either storage tier. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaHandleFields AguaLArenaHandleWords
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaNameGraphExtension
 AguaLArenaUniverseListGraph AguaLArenaUniverseListRecord AguaLArenaUniverseListRelation.
Import X64Words AguaL AguaLArenaHandle AguaLArenaHandleFields AguaLArenaHandleWords
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaNameGraphExtension
 AguaLArenaUniverseListGraph AguaLArenaUniverseListRecord AguaLArenaUniverseListRelation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaUniverseListGraphFacts.
Local Opaque U W decode.
Theorem universe_list_view_narrow graph t i:U t<2->U i<67108864->
 ((U t=?0)||universeListsOpen graph)=true->
 universeListView graph(narrowWord(W 0)t i)=nth_error(nodes(universeListRowsAt graph(U t)))(Z.to_nat(U i)).
Proof.
 intros T I Open;unfold universeListView.
 rewrite(proj2(Z.ltb_lt _ _)(narrow_word_fit(W 0)t i eq_refl T I)).
 destruct(decoded_narrow_fields LevelsKind(W 0)t i eq_refl T I)as[Wide[Tag[Tier Index]]].
 rewrite Wide,Tag,Tier,Index,Open;reflexivity.
Qed.
Theorem universe_list_graph_extends graph persistent scratch:
 NodesExtend(list word)(handle LevelsKind)word(persistentUniverseLists graph)persistent->
 NodesExtend(list word)(handle LevelsKind)word(scratchUniverseLists graph)scratch->
 UniverseListViewsExtend graph(UniverseListGraph persistent scratch(universeListsOpen graph)).
Proof.
 intros P S h key;unfold universeListView.
 destruct(U h<?hmodulus);[|discriminate].
 cbn[universeListsOpen];destruct((tier(@decode LevelsKind h)=?0)||universeListsOpen graph);[|discriminate].
 destruct(isWide(@decode LevelsKind h));[discriminate|].
 destruct(tag(@decode LevelsKind h)=?0);[|discriminate].
 unfold universeListRowsAt;cbn[persistentUniverseLists scratchUniverseLists].
 destruct(tier(@decode LevelsKind h)=?0);[apply P|apply S].
Qed.
Theorem universe_list_key_view graph m t key value:U t<2->U value<hmodulus->
 UniverseListTier m t(universeListRowsAt graph(U t))->
 find universeListEq(universeListRowsAt graph(U t))key=Some(decode value)->
 ((U t=?0)||universeListsOpen graph)=true->universeListView graph value=Some key.
Proof.
 intros T Fit[Count[Capacity[_[_[Forward[Back _]]]]]]Found Open.
 pose proof(Back key _ Found)as Row;pose proof(handle_index_bound LevelsKind(decode value))as Raw.
 assert(IW:U(W(index(@decode LevelsKind value)))=index(@decode LevelsKind value)).
 { rewrite U_W;apply Z.mod_small;destruct(isWide(@decode LevelsKind value))in Raw;unfold wordModulus;lia. }
 assert(Inside:(Z.to_nat(index(@decode LevelsKind value))<List.length(nodes(universeListRowsAt graph(U t))))%nat).
 { apply nth_error_Some;rewrite Row;discriminate. }
 assert(Bound:U(W(index(@decode LevelsKind value)))<67108864).
 { rewrite IW;change(Z.of_nat(List.length(nodes(universeListRowsAt graph(U t))))<=67108864)in Capacity.
   destruct(isWide(@decode LevelsKind value))in Raw;lia. }
 assert(At:nth_error(nodes(universeListRowsAt graph(U t)))(Z.to_nat(U(W(index(@decode LevelsKind value)))))=Some key)by(now rewrite IW).
 pose proof(Forward(W(index(@decode LevelsKind value)))key At)as Canonical;rewrite Found in Canonical.
 assert(Same:@decode LevelsKind value=decode(makeHandle(constructorSchema CLevels)t(W(index(@decode LevelsKind value))))).
 { exact(f_equal(fun x:option(handle LevelsKind)=>match x with Some h=>h|None=>decode value end)Canonical). }
 assert(NewFit:U(makeHandle(constructorSchema CLevels)t(W(index(@decode LevelsKind value))))<hmodulus).
 { apply narrow_word_fit;[reflexivity|exact T|exact Bound]. }
 assert(Value:value=makeHandle(constructorSchema CLevels)t(W(index(@decode LevelsKind value)))).
 { apply(decode_injective LevelsKind);assumption. }
 rewrite Value;change(universeListView graph(narrowWord(W 0)t(W(index(@decode LevelsKind value))))=Some key).
 rewrite universe_list_view_narrow by assumption;exact At.
Qed.
End AguaLArenaUniverseListGraphFacts.
Print Assumptions AguaLArenaUniverseListGraphFacts.universe_list_key_view.
